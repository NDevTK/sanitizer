// fetch-headers-and-csp-completeness.test.js — Behavioral tests for Wave 8U-b:
// - Live Headers cells on Request / Response constructors (case-insensitive
//   lookup, taint isolation per header, copy isolation)
// - Live FileReader constructor & readAsDataURL / readAsText / abort methods
//   (data: strPattern -> img-src data:, file taint preservation, fallback when
//   .result is read without calling readAs*)
// - Iterative JSON.stringify strPattern folding for objects/arrays with dynamic
//   or tainted fields (sound handling of maybe-undefined properties)
// - Sound strPattern affix overlap trimming + small finite OneOf distribution
//   across string `+` (ws/wss WebSocket URLs -> exact urlPattern and CSP 'self')
// - NodeClientRequest (.write/.end/.setHeader) correlation into fetch-trace
//   and Node http/https options-object origins into csp-derive connect-src
// - fetch-trace extractBodyString / parseStringBodyFields for OneOf, strPattern,
//   and multi-variant disjuncts without silently dropping tainted siblings
// - csp-derive V.isSameOriginProven (U:same-origin from u.origin === location.origin),
//   literal external origin lock (u.origin === 'https://...'), and generic
//   HTMLElement.src routing to img-src + media-src without relaxing script-src

'use strict';

const api = require('../index.js');
const { assert, assertEqual } = require('./run.js');

const fetchTrace = api.security.fetchTrace;
const cspDerive = api.security.cspDerive;

const tests = [
  {
    name: 'Request and Response constructors materialize live case-insensitive Headers cells',
    fn: async () => {
      const code = [
        'const req = new Request("https://api.example/v1", {',
        '  headers: { "X-Token": location.hash, "Accept": "application/json" },',
        '});',
        'req.headers.set("X-Static", "safe-val");',
        'document.getElementById("a").innerHTML = req.headers.get("x-token");',
        'document.getElementById("b").innerHTML = req.headers.get("accept");',
        'document.getElementById("c").innerHTML = req.headers.get("x-static");',
        'const req2 = new Request(req);',
        'req.headers.set("Accept", location.search);',
        'document.getElementById("d").innerHTML = req2.headers.get("accept");',
        'const res = new Response("ok", { headers: { "X-User": location.search, "Content-Type": "text/plain" } });',
        'document.getElementById("e").innerHTML = res.headers.get("x-user");',
        'document.getElementById("f").innerHTML = res.headers.get("content-type");',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(t.warnings.length, 0, 'expected zero analysis warnings');
      assertEqual(t.taintFlows.length, 2, 'only req x-token and res x-user should taint innerHTML');
    },
  },
  {
    name: 'FileReader.readAsDataURL produces data: strPattern for CSP and preserves file taint',
    fn: async () => {
      const code = [
        'const fr = new FileReader();',
        'fr.onload = () => {',
        '  const img = document.createElement("img");',
        '  img.src = fr.result;',
        '  document.body.innerHTML = fr.result;',
        '};',
        'fr.readAsDataURL(document.querySelector("input").files[0]);',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(t.warnings.length, 0, 'expected zero warnings');
      assertEqual(t.taintFlows.length, 1, 'fr.result must taint innerHTML');
      const csp = cspDerive.fromTrace(t);
      assert(csp['img-src'].includes('data:'), 'img-src must include data:');
      assert(!csp['img-src'].includes('*'), 'img-src must not widen to * for readAsDataURL');

      // Direct read of fr.result without readAs* still falls through to TypeDB file taint.
      const tDirect = await api.analyze(
        'const fr2 = new FileReader(); fr2.onload = () => { document.body.innerHTML = fr2.result; };',
        { inputType: 'js', z3: false }
      );
      assertEqual(tDirect.taintFlows.length, 1, 'direct FileReader.result must remain file-tainted');
    },
  },
  {
    name: 'JSON.stringify attaches sound strPattern on dynamic objects and respects maybe-undefined fields',
    fn: async () => {
      const code = [
        'fetch("https://api.example/items", {',
        '  method: "POST",',
        '  headers: { "Content-Type": "application/json" },',
        '  body: JSON.stringify({ q: location.hash, limit: 10 }),',
        '});',
        'const opt = Math.random() > 0.5 ? "yes" : undefined;',
        'fetch("https://api.example/maybe", {',
        '  method: "POST",',
        '  headers: { "Content-Type": "application/json" },',
        '  body: JSON.stringify({ a: 1, b: opt, c: 2 }),',
        '});',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(t.warnings.length, 0, 'expected zero warnings');
      const reqs = fetchTrace.fromTrace(t);
      assertEqual(reqs.length, 2);
      assertEqual(reqs[0].body, '{"q":"<tainted:url>","limit":10}');
      assertEqual(reqs[0].bodyFields.q, '<tainted:url>');
      assertEqual(reqs[0].bodyFields.limit, '10');
      // For maybe-undefined `b`, must NOT claim `"b":` is always present;
      // concrete keys `"a":1` and `"c":2` stay sound when `b` is omitted.
      assert(typeof reqs[1].body === 'string' && reqs[1].body.startsWith('{"a":1'), 'prefix must keep definite a:1');
      assert(reqs[1].body.endsWith(',"c":2}'), 'suffix must keep definite ,"c":2}');
      assert(!reqs[1].body.includes('"b"'), 'maybe-undefined key b must not be claimed as always present');
    },
  },
  {
    name: 'WebSocket protocol OneOf distributes across string + with exact urlPattern and CSP self lock',
    fn: async () => {
      const code = [
        'const proto = location.protocol === "https:" ? "wss:" : "ws:";',
        'const ws = new WebSocket(proto + "//" + location.host + "/ws");',
        'ws.send(JSON.stringify({ msg: location.hash, ok: true }));',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(t.warnings.length, 0, 'expected zero warnings');
      const reqs = fetchTrace.fromTrace(t);
      assertEqual(reqs.length, 1);
      assertEqual(reqs[0].api, 'WebSocket');
      assertEqual(reqs[0].urlPattern, 'ws://<*>/ws | wss://<*>/ws');
      assertEqual(reqs[0].body, '{"msg":"<tainted:url>","ok":true}');
      assertEqual(reqs[0].bodyFields.msg, '<tainted:url>');
      assertEqual(reqs[0].bodyFields.ok, 'true');
      const csp = cspDerive.fromTrace(t);
      assert(!csp['connect-src'].includes('*'), 'same-host ws/wss must lock to self without *');
      assert(csp['connect-src'].includes("'self'"), 'connect-src must include self');

      // With explicit contextUrl, derives exact ws:// and wss:// origins.
      const cspCtx = cspDerive.fromTrace(t, { contextUrl: 'https://app.example/dashboard' });
      assert(cspCtx['connect-src'].includes('wss://app.example'), 'contextUrl must derive wss://app.example');
      assert(cspCtx['connect-src'].includes('ws://app.example'), 'contextUrl must derive ws://app.example');
      assert(!cspCtx['connect-src'].includes('*'), 'contextUrl must not widen connect-src to *');
    },
  },
  {
    name: 'sendBeacon disjunct body preserves tainted sibling and parses per-variant bodyFields',
    fn: async () => {
      const code = [
        'const q = new URLSearchParams(location.search).get("q");',
        'navigator.sendBeacon("/log", "u=" + (q || "anon"));',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', z3: false });
      const reqs = fetchTrace.fromTrace(t);
      assertEqual(reqs.length, 1);
      assert(reqs[0].body.includes('u=anon'), 'must retain concrete branch');
      assert(reqs[0].body.includes('u=<tainted:url>'), 'must not drop tainted sibling');
      assert(reqs[0].bodyFields && typeof reqs[0].bodyFields.u === 'string', 'must parse bodyFields.u');
      assert(reqs[0].bodyFields.u.includes('anon'), 'bodyFields.u must include anon');
      assert(reqs[0].bodyFields.u.includes('<tainted:url>'), 'bodyFields.u must include <tainted:url>');
      assert(!reqs[0].bodyFields.u.includes('u='), 'bodyFields.u must not leak key prefix across disjunct separator');
    },
  },
  {
    name: 'Node http/https.request correlates setHeader/write/end into fetch-trace and options origins into CSP',
    fn: async () => {
      const code = [
        'const https = require("https");',
        'const req = https.request({ hostname: "api.vendor.example", port: 8443, path: "/v2/hook", method: "POST" });',
        'req.setHeader("Authorization", "Bearer tok");',
        'req.write(JSON.stringify({ event: "ping", id: process.env.ID }));',
        'req.end();',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', platform: 'node', z3: false });
      assertEqual(t.warnings.length, 0, 'expected zero warnings');
      const reqs = fetchTrace.fromTrace(t);
      assertEqual(reqs.length, 1, 'setHeader/write/end must correlate rather than emit extra requests');
      assertEqual(reqs[0].api, 'https.request');
      assertEqual(reqs[0].url, 'https://api.vendor.example:8443/v2/hook');
      assertEqual(reqs[0].headers.Authorization, 'Bearer tok');
      assertEqual(reqs[0].body, '{"event":"ping","id":"<tainted:env>"}');
      assertEqual(reqs[0].bodyFields.event, 'ping');
      assertEqual(reqs[0].bodyFields.id, '<tainted:env>');
      const csp = cspDerive.fromTrace(t);
      assert(csp['connect-src'].includes('https://api.vendor.example:8443'), 'Node options origin must enter connect-src');
    },
  },
  {
    name: 'csp-derive honors U:same-origin, literal external origin checks, and generic HTMLElement.src',
    fn: async () => {
      // 1. Same-origin check: u.origin === location.origin -> 'self' (no *, no tainted warning)
      const tSame = await api.analyze([
        'const u = new URL(location.hash.slice(1), location.href);',
        'if (u.origin === location.origin) {',
        '  fetch(u.href);',
        '  const s = document.createElement("script");',
        '  s.src = u.href;',
        '}',
      ].join('\n'), { inputType: 'js', z3: false });
      const cspSame = cspDerive.fromTrace(tSame);
      assert(!cspSame['script-src'].includes('*'), 'same-origin checked script must not widen to *');
      assert(!cspSame['connect-src'].includes('*'), 'same-origin checked fetch must not widen to *');
      assertEqual(
        (cspSame.meta.warnings || []).filter(w => w.code === 'tainted-csp-directive').length,
        0,
        'same-origin checked script must not emit tainted-csp-directive warning'
      );

      // 2. Literal external origin check: u.origin === "https://cdn.example" -> exact external origin (not self, not *)
      const tExt = await api.analyze([
        'const u = new URL(location.hash.slice(1), location.href);',
        'if (u.origin === "https://cdn.example") {',
        '  const s = document.createElement("script");',
        '  s.src = u.href;',
        '}',
      ].join('\n'), { inputType: 'js', z3: false });
      const cspExt = cspDerive.fromTrace(tExt);
      assert(cspExt['script-src'].includes('https://cdn.example'), 'external origin check must derive exact origin');
      assert(!cspExt['script-src'].includes('*'), 'external origin check must not widen to *');

      // 3. Unchecked join must drop U:same-origin soundly and still widen to *
      const tMixed = await api.analyze([
        'const u = new URL(location.hash.slice(1), location.href);',
        'let target = location.search;',
        'if (u.origin === location.origin) target = u.href;',
        'const s = document.createElement("script");',
        's.src = target;',
      ].join('\n'), { inputType: 'js', z3: false });
      const cspMixed = cspDerive.fromTrace(tMixed);
      assert(cspMixed['script-src'].includes('*'), 'joined checked + unchecked URL must still widen to *');

      // 4. Generic HTMLElement.src -> img-src and media-src, never script-src
      const tGen = await api.analyze(
        'document.getElementById("hero").src = "https://cdn.media.example/banner.png";',
        { inputType: 'js', z3: false }
      );
      const cspGen = cspDerive.fromTrace(tGen);
      assert(cspGen['img-src'].includes('https://cdn.media.example'), 'generic el.src must feed img-src');
      assert(cspGen['media-src'].includes('https://cdn.media.example'), 'generic el.src must feed media-src');
      assert(!cspGen['script-src'].includes('https://cdn.media.example'), 'generic el.src must not relax script-src');
    },
  },
  {
    name: 'summary cache preserves side outputs across recursion rollback and transitive callers',
    fn: async () => {
      const code = [
        'function forEachObj(obj, fn) {',
        '  var keys = Object.keys(obj);',
        '  for (var i = 0; i < keys.length; i++) fn(obj[keys[i]], keys[i]);',
        '}',
        'function applyHeaders(xhr, hdrs) {',
        '  forEachObj(hdrs, function(v, k) { xhr.setRequestHeader(k, v); });',
        '}',
        'function sendRec(n, xhr) {',
        '  applyHeaders(xhr, { "X-Client": "app-1", "Accept": "application/json" });',
        '  if (n > 0) return sendRec(n - 1, xhr);',
        '  xhr.send("ok");',
        '  return 1;',
        '}',
        'var x = new XMLHttpRequest();',
        'x.open("POST", "https://api.rollback.test/v1");',
        'sendRec(location.hash.length, x);',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', z3: false });
      const reqs = fetchTrace.fromTrace(t);
      assertEqual(reqs.length, 1, 'expected 1 XHR request');
      assert(reqs[0].headers, 'headers must survive recursion rollback');
      assertEqual(reqs[0].headers['X-Client'], 'app-1');
      assertEqual(reqs[0].headers['Accept'], 'application/json');
    },
  },
  {
    name: 'summary cache does not drop side outputs across distinct host or config instances',
    fn: async () => {
      const code = [
        'function addHdr(xhr, k, v) { xhr.setRequestHeader(k, v); }',
        'var x1 = new XMLHttpRequest();',
        'x1.open("GET", "https://one.example/a");',
        'addHdr(x1, "X-Tag", "same");',
        'x1.send();',
        'var x2 = new XMLHttpRequest();',
        'x2.open("GET", "https://two.example/b");',
        'addHdr(x2, "X-Tag", "same");',
        'x2.send();',
        'function doFetch(cfg) { fetch(cfg.url); }',
        'doFetch({ url: "https://alpha.example/1" });',
        'doFetch({ url: "https://beta.example/2" });',
      ].join('\n');
      const t = await api.analyze(code, { inputType: 'js', z3: false });
      const reqs = fetchTrace.fromTrace(t);
      const byUrl = new Map(reqs.filter(r => r.url).map(r => [r.url, r]));
      assert(byUrl.has('https://one.example/a') && byUrl.get('https://one.example/a').headers['X-Tag'] === 'same', 'first XHR must keep header');
      assert(byUrl.has('https://two.example/b') && byUrl.get('https://two.example/b').headers['X-Tag'] === 'same', 'second XHR must keep header');
      const fetchReq = reqs.find(r => r.api === 'fetch');
      assert(fetchReq, 'fetch request must be recorded');
      const urls = api.query.value.concreteStrings(fetchReq.urlValue).values;
      assert(urls.includes('https://alpha.example/1'), 'first fetch URL must be recorded');
      assert(urls.includes('https://beta.example/2'), 'second fetch URL must be recorded');
      const csp = cspDerive.fromTrace(t);
      assert(csp['connect-src'].includes('https://alpha.example'), 'CSP must include first fetch origin');
      assert(csp['connect-src'].includes('https://beta.example'), 'CSP must include second fetch origin');
    },
  },
  {
    name: 'in-operator resolves TypeDB prototype members on constructed host objects and respects prototype mutations',
    fn: async () => {
      const tTrue = await api.analyze([
        'var x = new XMLHttpRequest();',
        'if ("setRequestHeader" in x && "getAllResponseHeaders" in x) {',
        '  x.open("POST", "https://ok.example/api");',
        '  x.setRequestHeader("X-Ok", "1");',
        '  x.send();',
        '} else {',
        '  eval(location.hash);',
        '}',
      ].join('\n'), { inputType: 'js', z3: false });
      assertEqual(tTrue.taintFlows.length, 0, 'unreachable else branch must be pruned');
      const reqs = fetchTrace.fromTrace(tTrue);
      assertEqual(reqs.length, 1);
      assertEqual(reqs[0].headers['X-Ok'], '1');

      const tNullProto = await api.analyze([
        'var x = new XMLHttpRequest();',
        'Object.setPrototypeOf(x, null);',
        'if (!("setRequestHeader" in x)) {',
        '  eval(location.hash);',
        '}',
      ].join('\n'), { inputType: 'js', z3: false });
      assert(tNullProto.taintFlows.length >= 1, 'null-prototype XHR must not prune else branch');

      const tDelProto = await api.analyze([
        'delete XMLHttpRequest.prototype.setRequestHeader;',
        'var x = new XMLHttpRequest();',
        'if (!("setRequestHeader" in x)) {',
        '  eval(location.hash);',
        '}',
      ].join('\n'), { inputType: 'js', z3: false });
      assert(tDelProto.taintFlows.length >= 1, 'deleted prototype method must not assume true');
    },
  },
];

module.exports = { tests };
