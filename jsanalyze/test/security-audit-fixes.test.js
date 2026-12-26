// security-audit-fixes.test.js — comprehensive regression suite covering
// all security, soundness, termination, rewriter, SMT/regex, IR, HTML,
// external loader, and analyzer UI fixes from the full project review.

'use strict';

const fs = require('fs');
const path = require('path');
const vm = require('vm');
const { assert, assertEqual } = require('./run.js');
const api = require('../src/index.js');
const { analyze, parse, query, smt: SMT, z3: Z3, html: HTML } = api;
const RX = require('../src/regex.js');
const external = require('../src/external.js');
const domConvert = require('../consumers/dom-convert.js');
const csp = require('../consumers/csp-derive.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const taintReport = require('../consumers/taint-report.js');
const pocOracle = require('../consumers/poc-oracle.js');

const REPO_ROOT = path.resolve(__dirname, '..', '..');

const tests = [
  // =========================================================================
  // 1. DOM Rewriter & Sanitizer (dom-convert.js & html-templates.js)
  // =========================================================================
  {
    name: 'Audit 1.1: __jsaHtml uses prototype getters & inert document (immune to HTMLFormElement clobbering)',
    async fn() {
      const conv = await domConvert.convertProject({
        'a.js': 'function r(h) { document.getElementById("x").innerHTML = "<plaintext>" + h; }',
      });
      const out = conv['a.js'];
      assert(typeof out === 'string' && out.includes('function __jsaHtml('), '__jsaHtml emitted');
      assert(out.includes('createHTMLDocument'), '__jsaHtml parses into inert HTML document');
      assert(out.includes('getOwnPropertyDescriptor') || out.includes('Node.prototype'),
        '__jsaHtml uses prototype getters to prevent DOM clobbering');
      assert(!out.includes('text\\/html/i.test'), '__jsaHtml does not use old incomplete data:text/html-only regex');
    },
  },
  {
    name: 'Audit 1.2: script.innerHTML = untrusted is blocked (never rewritten to executable createTextNode)',
    async fn() {
      const conv = await domConvert.convertProject({
        'a.js': 'const s = document.createElement("script"); s.innerHTML = location.hash.slice(1); document.body.appendChild(s);',
      });
      const out = conv['a.js'];
      assert(typeof out === 'string', 'script.innerHTML must be rewritten');
      assert(!out.includes('createTextNode'), 'script.innerHTML must NOT emit createTextNode');
      assert(!out.includes('.innerHTML'), 'script.innerHTML assignment must be removed/blocked');
    },
  },
  {
    name: 'Audit 1.3: overlap pruner and helper twins preserve eval/setTimeout/location.href security rewrites',
    async fn() {
      // (a) eval inside innerHTML expression
      const c1 = await domConvert.convertProject({
        'a.js': 'const el = document.getElementById("x"); el.innerHTML = "<b>" + eval(location.hash.slice(1)) + "</b>";',
      });
      assert(c1['a.js'] && !/\beval\s*\(/.test(c1['a.js']), 'eval inside innerHTML must be blocked');

      // (b) location.href + setTimeout inside accumulator loop
      const c2 = await domConvert.convertProject({
        'a.js': [
          'const el = document.getElementById("x");',
          'const u = location.hash.slice(1);',
          'let h = "<ul>";',
          'for (const x of items) { location.href = u; setTimeout("a()", 0); h += "<li>" + x + "</li>"; }',
          'h += "</ul>";',
          'el.innerHTML = h;',
        ].join('\n'),
      });
      assert(c2['a.js'] && c2['a.js'].includes('__safeNav'), 'location.href inside loop must be guarded');
      assert(!/setTimeout\s*\(\s*"a\(\)"/.test(c2['a.js']), 'string setTimeout inside loop must be blocked');

      // (c) helper twin __frag_*
      const c3 = await domConvert.convertProject({
        'a.js': [
          'function render(x) { setTimeout("a()", 0); location.href = x; return "<li>" + x + "</li>"; }',
          'const el = document.getElementById("x");',
          'el.innerHTML = "<ul>" + render(location.hash.slice(1)) + "</ul>";',
        ].join('\n'),
      });
      assert(c3['a.js'] && !/setTimeout\s*\(\s*"a\(\)"/.test(c3['a.js']), 'string setTimeout in helper twin must be blocked');
      assert(!/location\.href\s*=\s*x\b/.test(c3['a.js']), 'unguarded location.href in helper twin must be guarded');
    },
  },
  {
    name: 'Audit 1.4: strict data: allowlist blocks data:image/svg+xml and data:text/javascript while allowing PNG',
    async fn() {
      const c1 = await domConvert.convertProject({
        'a.js': [
          'const el = document.getElementById("x");',
          'el.innerHTML = \'<iframe src="data:image/svg+xml,<svg/>"></iframe><img src="data:image/png;base64,iVBORw==">\';',
        ].join('\n'),
      });
      const out = c1['a.js'];
      assert(typeof out === 'string', 'converted output expected');
      assert(!out.includes('data:image/svg+xml'), 'data:image/svg+xml must be blocked');
      assert(out.includes('data:image/png;base64,iVBORw=='), 'safe raster data:image/png should remain allowed');
    },
  },
  {
    name: 'Audit 1.5 & 1.6: escapedStringExpr fails closed on ternary & staticValue never overrides taint',
    async fn() {
      // 1.5: ternary with failed consequent arm must not skip position check on alternate arm
      const c1 = await domConvert.convertProject({
        'a.js': 'const u = location.hash.slice(1); const el = document.getElementById("x"); el.innerHTML = cond ? "<plaintext>x" : "<" + u + ">";',
      });
      assert(!c1['a.js'] || !c1['a.js'].includes('__jsaEsc(u)'),
        'tag-name slot in alternate ternary arm must not be rewritten with __jsaEsc');

      // 1.6a: URLSearchParams.forEach 2nd param is a string key, NOT numeric index
      const c2 = await domConvert.convertProject({
        'a.js': 'const el = document.getElementById("x"); new URLSearchParams(location.search).forEach((val, key) => { el.innerHTML = "<plaintext>" + key; });',
      });
      assert(!c2['a.js'] || !c2['a.js'].includes('"<plaintext>" + (key)'),
        'URLSearchParams.forEach key must not be emitted unescaped into __jsaHtml');

      // 1.6b: encodeURI(tainted) must still use __safeNav on iframe src and block untrusted style
      const c3 = await domConvert.convertProject({
        'a.js': 'const el = document.getElementById("x"); const u = encodeURI(location.hash.slice(1)); el.innerHTML = `<div style="${u}"><iframe src="${u}"></iframe></div>`;',
      });
      assert(c3['a.js'] && c3['a.js'].includes('__safeNav'), 'encodeURI(tainted) iframe src must use __safeNav');
      assert(!c3['a.js'].includes('__jsaStyle('), 'encodeURI(tainted) style must not be applied via __jsaStyle');

      // 1.6c: JSON.parse(tainted).length is not guaranteed numeric
      const c4 = await domConvert.convertProject({
        'a.js': 'const el = document.getElementById("x"); const d = JSON.parse(location.hash.slice(1)); el.innerHTML = "<plaintext>" + d.length;',
      });
      assert(!c4['a.js'] || !c4['a.js'].includes('"<plaintext>" + (d.length)'),
        'untrusted JSON .length must not skip escaping');
    },
  },
  {
    name: 'Audit 1.7: null-initialized DOM variables with ??= or callback-before-init are still converted',
    async fn() {
      const c1 = await domConvert.convertProject({
        'a.js': 'let el = null; el ??= document.getElementById("box"); el.innerHTML = location.hash.slice(1);',
      });
      assert(typeof c1['a.js'] === 'string' && !c1['a.js'].includes('.innerHTML'),
        'el initialized to null then assigned via ??= must be converted');

      const c2 = await domConvert.convertProject({
        'a.js': 'let el = null; window.addEventListener("click", () => { if (el) el.innerHTML = location.hash.slice(1); }); el = document.getElementById("box");',
      });
      assert(typeof c2['a.js'] === 'string' && !c2['a.js'].includes('.innerHTML'),
        'el initialized to null and assigned after callback must be converted');
    },
  },
  {
    name: 'Audit 1.8 & 1.9: __safeOrigin on script.src/base.href, setAttributeNS localName, tainted style, HTML attrs',
    async fn() {
      const c1 = await domConvert.convertProject({
        'a.js': 'const s = document.createElement("script"); s.src = location.hash.slice(1); document.body.appendChild(s);',
      });
      assert(c1['a.js'] && c1['a.js'].includes('__safeOrigin'), 'script.src must use same-origin guard __safeOrigin');
      assert(c1['a.js'].includes('u.origin===location.origin'), '__safeOrigin checks same origin');

      const c2 = await domConvert.convertProject({
        'a.js': 'const a = document.createElementNS("http://www.w3.org/2000/svg", "a"); a.setAttributeNS("http://www.w3.org/1999/xlink", "x:href", location.hash.slice(1));',
      });
      assert(c2['a.js'] && c2['a.js'].includes('__safeNav'), 'prefixed setAttributeNS x:href must be guarded');

      const c3 = await domConvert.convertProject({
        'a.js': 'document.body.setAttribute("style", location.hash.slice(1));',
      });
      assert(c3['a.js'] && !c3['a.js'].includes('.cssText='), 'tainted setAttribute("style") must be blocked, not written to cssText');

      const c4 = await domConvert.convertProject({
        'index.html': '<svg><a xlink:href="javascript:alert(1)">x</a></svg><iframe srcdoc="<script>alert(1)</script>"></iframe>',
      });
      assert(c4['index.html'] && !c4['index.html'].includes('javascript:alert(1)'), 'xlink:href javascript: stripped');
      assert(!c4['index.html'].includes('srcdoc='), 'srcdoc stripped from static HTML');
    },
  },
  {
    name: 'Audit 1.10-1.16: __jsaWrite, SequenceExpression, disjunct timers, non-overwriting files, guardIife, outerHTML',
    async fn() {
      // 1.10: __jsaWrite must not pass unsanitized raw HTML with blocked attrs
      const c1 = await domConvert.convertProject({
        'a.js': 'document.write(\'<iframe srcdoc="<b>x</b>"></iframe><a href="javascript:bar()">go</a>\');',
      });
      assert(c1['a.js'] && !c1['a.js'].includes('srcdoc='), '__jsaWrite must omit raw unsanitized HTML fallback');

      // 1.11: SequenceExpression parenthesized in __safeNav & innerHTML
      const c2 = await domConvert.convertProject({
        'a.js': 'location.href = (foo(), location.hash.slice(1)); const el = document.getElementById("x"); el.innerHTML = (foo(), location.hash.slice(1));',
      });
      assert(c2['a.js'], 'SequenceExpression converted');
      parse(c2['a.js']); // must parse cleanly without SyntaxError
      assert(c2['a.js'].includes('__safeNav((foo(), location.hash.slice(1)))'), 'SequenceExpression parenthesized inside __safeNav');

      // 1.12: disjunct setTimeout blocked/guarded
      const c3 = await domConvert.convertProject({
        'a.js': 'function fn() {} setTimeout(cond ? fn : "evil()", 0);',
      });
      assert(c3['a.js'] && !/^function fn\(\) \{\} setTimeout\(cond \? fn : "evil\(\)", 0\);$/.test(c3['a.js'].trim()),
        'disjunct setTimeout with string branch must be rewritten');

      // 1.13: convertProject must not overwrite existing index.js
      const c4 = await domConvert.convertProject({
        'index.html': '<script src="index.js"></script><script>console.log(2)</script>',
        'index.js': 'console.log(1);',
      });
      assertEqual(c4['index.js'], undefined, 'existing clean index.js must not be overwritten by extracted inline script');
      assert(Object.keys(c4).some(k => k !== 'index.html' && k.endsWith('.js') && c4[k].includes('console.log(2)')),
        'extracted inline script allocated a distinct filename');

      // 1.14: window.open return value preserved
      const c5 = await domConvert.convertProject({
        'a.js': 'const w = window.open(location.hash.slice(1), "_blank"); w.postMessage("hi", "*");',
      });
      assert(c5['a.js'] && c5['a.js'].includes('return '), 'window.open return value preserved when used');
      parse(c5['a.js']);

      // 1.16: detached outerHTML guards parentNode
      const c6 = await domConvert.convertProject({
        'a.js': 'const el = document.createElement("div"); el.outerHTML = "<p>hi</p>";',
      });
      assert(c6['a.js'] && c6['a.js'].includes('parentNode'), 'outerHTML guards null parentNode');
    },
  },

  // =========================================================================
  // 2. CSP, PoC Oracle, Taint Report & Fetch Trace
  // =========================================================================
  {
    name: 'Audit 2.1-2.4: csp-derive blocks directive injection, handles top/strPattern, directives, and CSS @font-face',
    async fn() {
      const p1 = await csp.derive({
        'a.js': 'fetch("https://a \'unsafe-inline\'; script-src *"); trustedTypes.createPolicy("bad; script-src *", { createHTML: s => s });',
      });
      const h1 = csp.format(p1);
      assert(!h1.includes("'unsafe-inline'"), 'CSP injection via malformed URL blocked: ' + h1);
      assert(!h1.includes('script-src *'), 'CSP directive injection blocked: ' + h1);

      // Deterministic concrete loop resolves exact origin; unbounded widened loop must emit '*'
      const p2Exact = await csp.derive({
        'a.js': 'let u = "https://api"; for (let i = 0; i < 10; i++) u += ".evil.com"; fetch(u);',
      });
      assert(p2Exact['connect-src'].includes('https://api' + '.evil.com'.repeat(10)),
        'deterministic 10-iteration loop fetch URL resolves exact concrete origin');
      const p2 = await csp.derive({
        'a.js': 'let u = "https://api"; for (let i = 0; i < window.n; i++) u += ".evil.com"; fetch(u);',
      });
      assert(p2['connect-src'].includes('*'), 'widened fetch URL must include * in connect-src');

      // frame-ancestors, require-trusted-types-for, disjunct setTimeout
      const p3 = await csp.derive({
        'a.js': 'trustedTypes.createPolicy("app-html", { createHTML: s => s }); function fn(){} setTimeout(cond ? fn : "a()", 0);',
      });
      assert(Array.isArray(p3['frame-ancestors']) && p3['frame-ancestors'].includes("'self'"), 'frame-ancestors emitted');
      assert(Array.isArray(p3['require-trusted-types-for']) && p3['require-trusted-types-for'].includes("'script'"),
        'require-trusted-types-for emitted alongside trusted-types');
      assertEqual(p3['report-unsafe-eval'], true, 'disjunct setTimeout sets report-unsafe-eval');

      // @font-face extensionless font URL -> font-src (not img-src)
      const p4 = await csp.derive({
        'style.css': '@font-face { font-family: X; src: url("https://fonts.example/get?id=1"); }',
      });
      assert(p4['font-src'].includes('https://fonts.example'), 'extensionless @font-face URL routes to font-src');
    },
  },
  {
    name: 'Audit 3.1-3.4: poc-oracle & taint-report soundness (backslash strip, regex lexing, HTML/JS accuracy, repro comments)',
    async fn() {
      // 3.1a: backslash stripping after quote escaping is NOT inert
      const r1 = await taintReport.analyze(
        'const u = location.hash.slice(1); eval(\'var x = "\' + u.replace(/\\\\/g, \'\\\\\\\\\').replace(/"/g, \'\\\\"\').replace(/\\\\/g, \'\') + \'";\');',
        { poc: true }
      );
      assertEqual(r1.flows.length, 1);
      assert(r1.flows[0].poc.verdict !== 'unsolvable',
        'backslash-stripped quote escaper must NOT be proved inert: ' + JSON.stringify(r1.flows[0].poc));

      // 3.1b: regex literal containing quote does not turn code slot into quoted string
      const r2 = await taintReport.analyze(
        'const u = location.hash.slice(1); eval(\'/"/; \' + u.replace(/\\\\/g, \'\\\\\\\\\').replace(/"/g, \'\\\\"\') + \'; /"/\');',
        { poc: true }
      );
      assertEqual(r2.flows.length, 1);
      assert(r2.flows[0].poc.verdict !== 'unsolvable',
        'code slot after /"/ regex literal must NOT be misclassified as quoted string');

      // 3.3: htmlPocExecutes accuracy
      assertEqual(pocOracle.htmlPocExecutes('<template><img src=x onerror=alert(1)></template>', 'html-innerHTML'), false);
      assertEqual(pocOracle.htmlPocExecutes('<body onload=alert(1)>', 'html-innerHTML'), false);
      assertEqual(pocOracle.htmlPocExecutes('<select><img src=x onerror=alert(1)></select>', 'html-innerHTML'), false);
      assertEqual(pocOracle.htmlPocExecutes('<script type="application/json">alert(1)</script>', 'html-document-write'), false);
      assertEqual(pocOracle.htmlPocExecutes('<script>//alert(1)</script>', 'html-document-write'), false);
      assertEqual(pocOracle.htmlPocExecutes('<iframe src="javascript://alert(1)"></iframe>', 'html-innerHTML'), false);
      assertEqual(pocOracle.htmlPocExecutes('<iframe src="data:text/html,<script>alert(1)</script>"></iframe>', 'html-innerHTML'), true);
      assertEqual(pocOracle.jsCodePocExecutes('if (false) alert(1);'), false);
      assertEqual(pocOracle.jsCodePocExecutes('alert`1`'), true);
      assertEqual(pocOracle.jsCodePocExecutes('window["alert"](1)'), true);
    },
  },
  {
    name: 'Audit 4.1-4.4: fetch-trace middle query keys, disjunct opaque URLs, XHR epoch isolation & method merge',
    async fn() {
      // 4.1: middle query key preserved from formula.expr
      const f1 = await fetchTrace.trace('function go(x, y) { fetch("/api/search?q=" + x + "&limit=" + y + "&sort=asc"); } go(location.hash, location.search);');
      assertEqual(f1.length, 1);
      assert(f1[0].queryKeys.includes('limit'), 'middle query key limit preserved: ' + JSON.stringify(f1[0].queryKeys));

      // 4.2: disjunct hides nothing
      const f2 = await fetchTrace.trace('fetch(cond ? new Request(location.hash) : new Request("/safe"));');
      const fetchEntry = f2.find(r => r.api === 'fetch');
      assert(fetchEntry, 'fetch entry present');
      assert(fetchEntry.urlPattern && fetchEntry.urlPattern.includes('<*>'), 'disjunct opaque arm shown as <*>: ' + fetchEntry.urlPattern);
      assert(fetchEntry.urlLabels && fetchEntry.urlLabels.length > 0, 'disjunct variant taint labels preserved');

      // 4.3: reused XHR epoch isolation + duplicate headers
      const f3 = await fetchTrace.trace([
        'const x = new XMLHttpRequest();',
        'x.open("GET", "/first"); x.send();',
        'x.open("POST", "/second"); x.setRequestHeader("X-Tag", "one"); x.setRequestHeader("X-Tag", "two"); x.send("payload");',
      ].join('\n'));
      assertEqual(f3.length, 2);
      assert(!f3[0].headers || !f3[0].headers['X-Tag'], 'first XHR must not receive second XHR headers');
      assertEqual(f3[0].body, null, 'first XHR must not receive second XHR body');
      assertEqual(f3[1].headers['X-Tag'], 'one, two', 'duplicate XHR headers comma-joined');

      // 4.4: fetch(req, init) disjunct method merge
      const f4 = await fetchTrace.trace('const req = new Request("/api", { method: "POST" }); fetch(req, cond ? { method: "PUT" } : {});');
      const f4Fetch = f4.find(r => r.api === 'fetch');
      assert(f4Fetch && f4Fetch.method && f4Fetch.method.includes('POST') && f4Fetch.method.includes('PUT'),
        'disjunct init omitting method preserves req POST method: ' + (f4Fetch && f4Fetch.method));
    },
  },

  // =========================================================================
  // 3. Core Engine: Taint Facts, Domain, Worklist, Transfer, Builtins
  // =========================================================================
  {
    name: 'Audit 3.1: taint-facts URL space/entity/trim/repeat/toUpperCase & replace $/cookie/splice soundness',
    async fn() {
      const mustReport = [
        'const a = encodeURIComponent(location.hash.slice(1)); location.href = a + " " + window.name;',
        'const a = encodeURIComponent(location.hash.slice(1)); document.createElement("script").src = a + " " + window.name;',
        'const u = location.hash.slice(1); if (/^&[^"]*$/.test(u)) document.body.innerHTML = \'<a href="\' + u + \'">go</a>\';',
        'location.href = ("\\uFEFF" + window.name).trim();',
        'const n = window.innerWidth; location.href = ("https://example.com/" + location.hash.slice(1)).repeat(n) + window.name;',
        'location.href = ("java\\u017Fcript:" + location.hash.slice(1)).toUpperCase();',
        'const u = location.hash.slice(1); if (u.startsWith("https://")) { document.createElement("script").setAttribute("src", u); }',
        'const u = location.hash.slice(1); if (u.startsWith("https://")) { document.createElement("base").href = u; }',
        'const u = location.hash.slice(1); document.createElement("details").setAttribute("ontoggle", u);',
        'const u = location.hash.slice(1); document.createElement("a").setAttribute("style", u);',
        'const u = location.hash.slice(1); document.createElement("meta").setAttribute("content", u);',
        'const u = location.hash.slice(1); document.createElement("script").insertAdjacentText("beforeend", u);',
        'const esc = s => s.replace(/[<>&"\']/g, c => ({"<":"&lt;",">":"&gt;","&":"&amp;",\'"\':"&quot;","\'":"&#39;"}[c])); document.body.innerHTML = \'<div title="P"></div>\'.replace(/P/, "p_" + esc(location.hash.slice(1)));',
        'const m = document.cookie.match(/(^|; )user=([^;]+)/); if (m) document.body.innerHTML = m[2];',
        'const m = document.cookie.match(/session=([^;]+)/); if (!m) document.body.innerHTML = location.hash;',
        'const h = location.hash.slice(1).replace(/[>&"\']/g, ""); const parts = h.split("<"); parts.splice(0, 0, location.hash.slice(1)); document.body.innerHTML = parts.join("&lt;");',
        'document.createElement("script").src = "https://" + parseInt(location.hash.slice(1), 10) + "/pwn.js";',
        'const esc = s => s.replace(/[<>&"\']/g, c => ({"<":"&lt;",">":"&gt;","&":"&amp;",\'"\':"&quot;","\'":"&#39;"}[c])); document.body.innerHTML = "<" + Boolean(location.search) + " " + esc(location.hash.slice(1)) + ">";',
        'let n = 0; const map = {"<":"&lt;",">":"&gt;","&":"&amp;",\'"\':"&quot;","\'":"&#39;"}; document.body.innerHTML = location.hash.slice(1).replace(/[<>&"\']/g, c => (++n <= 5 ? map[c] : c));',
        'Object.assign(document.body, JSON.parse(location.hash.slice(1)));',
        'Reflect.set(document.body, location.search.slice(1), location.hash);',
        'const u = new URL("https://example.com/safe"); u.href = location.hash.slice(1); document.body.innerHTML = u.pathname;',
        'const rel = location.hash.slice(1); if (rel.startsWith("/")) { const u = new URL(rel, "https://example.com"); if (u.href.startsWith("https://example.com/")) document.body.innerHTML = rel; }',
        'const raw = location.hash.slice(1); const u = new URL(raw, location.href); u.protocol = window.name; if (u.protocol === "https:") location.href = raw;',
        'const b = new Blob([location.hash.slice(1)], { type: "font/woff2" }); document.createElement("script").src = URL.createObjectURL(b);',
        'const OK = Object.create({ "<img src=x onerror=alert(1)>": true }); const k = location.hash.slice(1); if (OK[k] === true) document.body.innerHTML = k;',
        'const q = new URLSearchParams(location.search).get("q"); if (typeof q !== "string") document.body.innerHTML = location.hash;',
        'const el = document.getElementById("missing"); if (!(el instanceof HTMLElement)) document.body.innerHTML = location.hash;',
      ];
      for (const code of mustReport) {
        const t = await analyze(code);
        assertEqual(t.partial, false, 'analysis should not be partial for: ' + code);
        assert(t.taintFlows.length >= 1, 'expected >= 1 flow for: ' + code);
      }

      // Raw-text <style> textContent -> innerHTML must NOT be certified unsolvable
      const rawStyleRep = await taintReport.analyze(
        'const s = document.createElement("style"); s.textContent = location.hash.slice(1); document.body.innerHTML = s.innerHTML;',
        { poc: true }
      );
      const innerFlow = rawStyleRep.flows.find(f => f.sink && f.sink.prop === 'innerHTML');
      assert(innerFlow && innerFlow.poc && innerFlow.poc.verdict !== 'unsolvable',
        '<style>.textContent -> innerHTML must remain exploitable');
    },
  },
  {
    name: 'Audit 3.2-3.5: Opaque subsumption, Set.add termination, Interval+NaN, OneOf bound, summary cache & reduce fixpoint',
    async fn() {
      // 2.1: lazy-init `||` and supertype subsumption
      const t1 = await analyze('const el = window.cachedEl || document.createElement("div"); el.innerHTML = location.hash;');
      assert(t1.taintFlows.length >= 1, 'window.cachedEl || createElement("div") must keep innerHTML sink');

      const t2 = await analyze('let el = document.body.firstElementChild; if (window.opaqueCond) el = document.createElement("script"); el.src = location.hash;');
      assert(t2.taintFlows.length >= 1, 'HTMLElement || HTMLScriptElement must keep script.src sink');

      // 2.2: Set.add in loop terminates quickly
      const t3 = await analyze('const s = new Set(); while (window.innerWidth > 10) { s.add(1); } document.body.innerHTML = location.hash;', { profile: true, budget: { worklistSteps: 100 } });
      assertEqual(t3.partial, false);
      assert(t3.stats.worklist.totalSteps < 50, 'Set.add loop must converge in O(1) steps, took ' + t3.stats.worklist.totalSteps);
      assert(t3.taintFlows.length >= 1);

      // 2.3: Interval + NaN must not crash worklist
      const t4 = await analyze('let i = 0; while (window.innerWidth > 10) { i = i + 1; } const x = i + NaN; document.body.innerHTML = location.hash;');
      assertEqual(t4.partial, false, 'Interval + NaN must not abort worklist');
      assert(t4.taintFlows.length >= 1);

      // 2.4: 20 chained ternaries hit ONEOF_PRODUCT_LIMIT cleanly without hanging
      const lines = [];
      for (let i = 0; i < 20; i++) lines.push('let x' + i + ' = window.innerWidth > ' + i + ' ? "a" : "b";');
      lines.push('let s = ' + Array.from({ length: 20 }, (_, i) => 'x' + i).join(' + ') + ';');
      lines.push('document.body.innerHTML = s + location.hash;');
      const t5 = await analyze(lines.join('\n'), { profile: true, budget: { worklistSteps: 500 } });
      assertEqual(t5.partial, false, '20 chained ternaries must complete within step budget');
      assert(t5.stats.worklist.totalSteps < 200, '20 chained ternaries must converge linearly, took ' + t5.stats.worklist.totalSteps + ' steps');
      assert(t5.assumptions.some(a => /ONEOF_PRODUCT_LIMIT/.test(a.details)), 'ONEOF_PRODUCT_LIMIT assumption raised');
      assert(t5.taintFlows.length >= 1);

      // 2.5 & 2.6: disjunct TOP positional summary & Promise.reject merge
      const t6 = await analyze('const esc = s => s.replace(/[<>&"\']/g, c => ({"<":"&lt;",">":"&gt;","&":"&amp;",\'"\':"&quot;","\'":"&#39;"}[c])); let pre; if (window.innerWidth > 10) pre = window.unknownUntaintedVar; else pre = "<script>"; document.body.innerHTML = pre + esc(location.hash.slice(1));');
      assert(t6.taintFlows.length >= 1, 'Top | "<script>" must preserve HTML_UNKNOWN');

      const t7 = await analyze('let p = null; let i = 0; while (i < 100) { if (i === 1) p = Promise.reject("safe"); if (i === 50) p = Promise.reject(location.hash); i = i + 1; } if (p) p.catch(err => { document.body.innerHTML = err; });');
      assert(t7.taintFlows.length >= 1, 'Promise.reject merge must preserve tainted rejection');

      // 3.1: summary cache transitive global, bare global, and method _liveSlots
      const t8 = await analyze('function rg(){return window.secret;} function w(k){return rg();} window.secret="safe"; w(1); window.secret=location.hash; document.body.innerHTML=w(1);');
      assert(t8.taintFlows.length >= 1, 'summary cache must not replay stale transitive global read');

      const t9 = await analyze('function rs(k){return myGlobalSecret;} window.myGlobalSecret="safe"; rs(1); window.myGlobalSecret=location.hash; document.body.innerHTML=rs(1);');
      assert(t9.taintFlows.length >= 1, 'summary cache must not replay stale bare global read');

      const t10 = await analyze('let secret = "safe"; String.prototype.peek = function(){ return secret; }; function wrap(s){ return s.peek(); } wrap("hi"); secret = location.hash; document.body.innerHTML = wrap("hi");');
      assert(t10.taintFlows.length >= 1, 'summary cache must not replay stale method _liveSlots read');

      // 3.2: Array.prototype.reduce in-place acc mutation
      const t11 = await analyze('const items = JSON.parse(location.hash.slice(1)); const out = items.reduce((acc, x) => { acc.b = acc.a; acc.a = x; return acc; }, { a: "", b: "" }); document.body.innerHTML = out.b;');
      assert(t11.taintFlows.length >= 1, 'reduce on opaque array with in-place acc mutation must propagate taint');

      // 1.16: emitTaintFlow multi-variant valueFormula merge
      const tr12 = await taintReport.analyze('const h = location.hash.slice(1); let x; if (window.innerWidth > 10) x = h.slice(0, 0); else x = h; document.body.innerHTML = x;', { poc: true });
      assertEqual(tr12.flows.length, 1);
      assert(tr12.flows[0].poc.verdict !== 'infeasible', 'multi-variant flow merge must not falsely report infeasible');
    },
  },

  // =========================================================================
  // 4. SMT, Z3, Regex, Generations & Query
  // =========================================================================
  {
    name: 'Audit 4.1-4.5: regex ReDoS gate, WHATWG URL axioms, NUL symbol, Z3 lock race, generations & query',
    async fn() {
      // ReDoS bypasses blocked
      assertEqual(RX.executionProfile(RX.parseRegex('^(é|É)+!$', 'i')).safe, false, '/^(é|É)+!$/i must be rejected as unsafe');
      assertEqual(RX.executionProfile(RX.parseRegex('^(s|[^\\W])+!$', 'iu')).safe, false, '/^(s|[^\\W])+!$/iu must be rejected as unsafe');

      // Non-ASCII /i & /iu not falsely refuted
      const r1 = await analyze('const s = location.hash.slice(1); if (/^[^é]*$/i.test(s)) {} else if (!s.includes("é")) document.body.innerHTML = s;');
      assert(r1.taintFlows.length >= 1, '/^[^é]*$/i else branch reachable for É');
      const r2 = await analyze('const s = location.hash.slice(1); if (/^s$/iu.test(s) && s.toLowerCase() === "\\u017f") document.body.innerHTML = location.search;');
      assert(r2.taintFlows.length >= 1, '/^s$/iu reachable for U+017F');

      // WHATWG URL data:// and tab/newline hostname not falsely refuted
      const u1 = await analyze('const u = location.hash.slice(1); if (u.startsWith("data:") && new URL(u).hostname === "evil.com") document.body.innerHTML = u;');
      assert(u1.taintFlows.length >= 1, 'data://evil.com/x hostname reachable');
      const u2 = await analyze('const u = location.hash.slice(1); if (u.startsWith("javascript:") && !u.startsWith("javascript://") && new URL(u).hostname === "evil.com") location.href = u;');
      assert(u2.taintFlows.length >= 1, 'javascript:/\\n/evil.com/x hostname reachable');

      // NUL byte in symbol name does not crash Z3
      const n1 = await analyze('window.addEventListener("message", e => { if (e.data["a\\x00b"] === "go") document.body.innerHTML = e.data.html; });');
      assertEqual(n1.partial, false, 'NUL byte symbol must not abort callback');
      assert(n1.taintFlows.length >= 1);

      // mkIndexOf empty needle OOB & String.prototype.at OOB
      const io1 = await analyze('const s = location.hash.slice(1); if (s.length < 5 && s.indexOf("", 5) !== -1) document.body.innerHTML = s;');
      assert(io1.taintFlows.length >= 1, 'indexOf("", 5) reachable');
      const at1 = await analyze('const s = location.hash.slice(1); if (s.length === 2 && !s.at(-5)) document.body.innerHTML = s;');
      assert(at1.taintFlows.length >= 1, 's.at(-5) OOB undefined reachable');
      const at2 = await analyze('const s = location.hash.slice(1); if (s.length === 2 && s.at(5) !== "") document.body.innerHTML = s;');
      assert(at2.taintFlows.length >= 1, 's.at(5) OOB undefined !== "" reachable');

      // generations: renameSymbols _indexOfZero, thrownStates leaveJob, markOpaqueMutated descendants
      const g1 = await analyze('let savedIdx = -1; window.addEventListener("hashchange", () => { const h = location.hash; if (savedIdx >= 0 && h.indexOf("admin") === -1) document.body.innerHTML = h; savedIdx = h.indexOf("admin"); });');
      assert(g1.taintFlows.length >= 1, 'cross-invocation savedIdx indexOf must not falsely refute');

      const g2 = await analyze('let prev = ""; window.addEventListener("message", e => { if (e.data !== prev && prev !== "") document.body.innerHTML = e.data; prev = e.data; throw new Error("boom"); });');
      assert(g2.taintFlows.length >= 1, 'thrownStates must run leaveJob');

      const g3 = await analyze('const d = JSON.parse(location.hash.slice(1)); const sub = d.a; const before = sub.b; window.externalMutator(d); if (sub.b !== before) document.body.innerHTML = sub.b;');
      assert(g3.taintFlows.length >= 1, 'markOpaqueMutated must invalidate descendant alias groups');

      // Z3 resetCache race-free & materializeNestedTree __proto__
      const fRace = SMT.mkAnd(SMT.mkContains(SMT.mkSym('r', 'String'), SMT.mkConst('abc')), SMT.mkContains(SMT.mkSym('r', 'String'), SMT.mkConst('def')));
      const pRace = Z3.getModelWithStatus(fRace, 2000);
      setImmediate(() => Z3.resetCache());
      const resRace = await pRace;
      assert(resRace && (resRace.status === 'sat' || resRace.status === 'unknown'), 'concurrent resetCache must not throw');

      const protoTree = require('../src/index.js').smt.materializeNestedTree([{ path: ['__proto__', 'x'], value: '1' }]);
      assert(Object.prototype.hasOwnProperty.call(protoTree, '__proto__'), 'materializeNestedTree preserves own __proto__ key');

      // query.js null-safety & reachability precedence
      assertEqual(query.assumptions({ assumptions: [{ reason: 'opaque-call', severity: 'soundness', location: null }] }, { file: 'a.js' }).length, 0);
      const rMap1 = new Map([[{ file: 'a.js', pos: 10 }, 'unknown'], [{ file: 'a.js', pos: 10 }, 'unreachable']]);
      assertEqual(query.reachability({ reachability: rMap1 }, 10), 'unknown', 'reachability lattice: unknown > unreachable');
    },
  },

  // =========================================================================
  // 5. Frontend: External Loader, HTML, Inline Code, Global Alias, Lex/Parse, IR
  // =========================================================================
  {
    name: 'Audit 5.1-5.3: external.js SSRF redirect + allowOrigins, html.js, inline-code, global-alias, lex/parse & IR',
    async fn() {
      // EXT-1: SSRF redirect bypass blocked
      const loader1 = external.createExternalLoader({
        fetchExternal: {
          baseUrl: 'https://app.example/',
          allowOrigins: 'same-origin',
          fetch: async () => ({
            ok: true, status: 200, url: 'http://169.254.169.254/latest/meta-data/',
            headers: { get: () => 'text/plain' }, text: async () => 'secret',
          }),
        },
      });
      const rSsrf = await loader1.resolveAndLoad('https://app.example/redir.js', { kind: 'html-script' });
      assert(rSsrf.status !== 'fetched' && rSsrf.source === null, 'disallowed redirect target must be blocked');

      // EXT-2: string allowOrigins fails closed instead of allowing all origins
      const loader2 = external.createExternalLoader({
        fetchExternal: {
          baseUrl: 'https://app.example/',
          allowOrigins: 'https://app.example',
          fetch: async () => ({ ok: true, status: 200, url: 'https://evil.example/a.js', headers: { get: () => 'text/javascript' }, text: async () => 'evil' }),
        },
      });
      const rStr = await loader2.resolveAndLoad('https://evil.example/a.js', { kind: 'html-script' });
      assert(rStr.status !== 'fetched', 'string allowOrigins must restrict to that origin');

      // HTML-1..3
      assertEqual(HTML.endState('<!--!>').kind, 'comment', '<!--!> is unterminated comment');
      assertEqual(HTML.endState('<!---!>').kind, 'comment', '<!---!> is unterminated comment');
      assertEqual(HTML.javascriptUrlBody('javascript:var x=1#invalid{{{'), 'var x=1', 'javascriptUrlBody strips #fragment');
      const dsdToks = HTML.tokenize('<template shadowrootmode="open"><script>var x=1;</script></template>', {
        context: 'div', allowDeclarativeShadowRoots: true,
      });
      const scriptTok = dsdToks.find(t => t.type === 'start' && t.tagName === 'script');
      assert(scriptTok && !scriptTok.inert, 'declarative shadow root direct child of fragment host must be live');

      // IR-1..16 + INL + GA
      const irCases = [
        'let x; [x = location.hash] = []; document.body.innerHTML = x;',
        'let x; ({ a: x = location.hash } = {}); document.body.innerHTML = x;',
        'function boom(){throw new Error();} try{throw 1;}catch(e){boom();return;}finally{document.body.innerHTML=location.hash;}',
        'function f(){ try { try { return 1; } finally { throw new Error("x"); } } finally { document.body.innerHTML = location.hash; } } f();',
        'var x = location.hash; function f(){ try { { let x = "safe"; return x; } } finally { document.body.innerHTML = x; } } f();',
        'function taintG(){ g = location.hash; } function f(){ g = "safe"; taintG(); document.body.innerHTML = g; } f();',
        'const a = null; delete a?.b; document.body.innerHTML = location.hash;',
        'class C { static a = location.hash; static b = this.a; } document.body.innerHTML = C.b;',
        'const x = location.hash; class D { f = x; constructor(x) {} } document.body.innerHTML = new D("safe").f;',
        'var x = location.hash; function f(a = () => x) { var x = "safe"; document.body.innerHTML = a(); } f();',
        'const res = { [Symbol.dispose]() { document.body.innerHTML = location.hash; } }; for (using r of [res]) {}',
        'let x = "safe", i = 0; while (i < 2) { if (i === 1) document.body.innerHTML = x; const { a = (x = location.hash) } = {}; i++; }',
        'let s = "1"; s++; if (s === 2) document.body.innerHTML = location.hash;',
        'function f(a){ var arguments; document.body.innerHTML = arguments[0]; } f(location.hash);',
        'const obj = { secret: location.hash, foo(){ document.body.innerHTML = this.secret; } }; with (obj) { foo(); }',
        'try { eval("{{{"); } catch (e) {} eval("document.body.innerHTML = location.hash");',
        'var r = eval("var g = location.hash; 1"); document.body.innerHTML = g;',
        'var x = "safe"; { let x = "block"; } window.x = location.hash; document.body.innerHTML = x;',
      ];
      for (const code of irCases) {
        const t = await analyze(code);
        assert(t.taintFlows.length >= 1, 'expected flow for IR/preprocess case: ' + code);
      }

      // Indirect window.eval with local shadowing must NOT mis-read local scope and must raise code-from-data
      const ievalNoFp = await analyze('var x = "safe"; function f(){ var x = location.hash; window.eval("document.body.innerHTML = x"); } f();');
      assertEqual(ievalNoFp.taintFlows.length, 0, 'indirect window.eval must not read shadowed local x');
      assert(ievalNoFp.assumptions.some(a => a.reason === 'code-from-data'), 'conflicted indirect window.eval raises code-from-data assumption');

      const ievalSound = await analyze('var x = location.hash; function f(){ var x = "safe"; window.eval("document.body.innerHTML = x"); } f();');
      assert(ievalSound.assumptions.some(a => a.reason === 'code-from-data'), 'conflicted indirect window.eval raises code-from-data instead of silently inlining wrong local');

      // IR false-positive guards
      const noFlowCases = [
        'function f(){ try { return 1; } catch (e) { document.body.innerHTML = e; } finally { throw location.hash; } } try { f(); } catch(e){}',
        'let x = "safe"; for (let x of ["a"]) { x = location.hash; } document.body.innerHTML = x;',
      ];
      for (const code of noFlowCases) {
        const t = await analyze(code);
        assertEqual(t.taintFlows.length, 0, 'expected 0 flows for: ' + code);
      }

      // ES module live bindings (top-level reassign, re-export, namespace import)
      const esm1 = await analyze({
        'a.js': 'let x = "safe"; export { x }; x = location.hash;',
        'b.js': 'import { x } from "./a.js"; document.body.innerHTML = x;',
      });
      assert(esm1.taintFlows.length >= 1, 'ESM top-level reassignment after export { x }');

      const esm2 = await analyze({
        'a.js': 'export let x = "safe"; export function setX(v){ x = v; }',
        'b.js': 'export { x, setX } from "./a.js";',
        'c.js': 'import { x, setX } from "./b.js"; setX(location.hash); document.body.innerHTML = x;',
      });
      assert(esm2.taintFlows.length >= 1, 'ESM boxed re-export live binding');

      const esm3 = await analyze({
        'a.js': 'export let x = "safe"; export function setX(v){ x = v; }',
        'b.js': 'import * as ns from "./a.js"; ns.setX(location.hash); document.body.innerHTML = ns.x;',
      });
      assert(esm3.taintFlows.length >= 1, 'ESM namespace live binding');

      // LEX-1: escaped contextual keyword works as identifier
      parse('var a=[1], \\u006cet=a; if (true) \\u006cet[0] = 1;');
    },
  },

  // =========================================================================
  // 6. Browser UI Hardening (analyzer/)
  // =========================================================================
  {
    name: 'Audit 6.1-6.3: analyzer Copy cURL method quoting, SRI hash, COI sessionStorage guard & CSP meta filtering',
    fn() {
      const monacoSrc = fs.readFileSync(path.join(REPO_ROOT, 'analyzer', 'monaco-init.js'), 'utf8');
      const indexHtml = fs.readFileSync(path.join(REPO_ROOT, 'analyzer', 'index.html'), 'utf8');
      const coiSrc = fs.readFileSync(path.join(REPO_ROOT, 'analyzer', 'coi-register.js'), 'utf8');

      // Copy cURL method injection must be shell-quoted
      const cStart = monacoSrc.indexOf('function shellSingleQuote(');
      const cEnd = monacoSrc.indexOf('\n    function renderFetch()', cStart);
      const buildCurl = vm.runInNewContext(monacoSrc.slice(cStart, cEnd) + '\nbuildCurlCommand;');
      const injected = buildCurl({
        api: 'fetch',
        method: "POST; $0 <<< $'\\151\\144'",
        url: 'https://example.com/',
      });
      assert(injected.includes("-X 'POST; $0 <<< $'\\''\\151\\144'\\'''"),
        'malicious HTTP method must be shell-single-quoted: ' + injected);

      // SRI pinned on loader.min.js
      assert(/loader\.min\.js"[^>]+integrity="sha512-/.test(indexHtml),
        'Monaco loader.min.js must include verified SHA-512 SRI integrity attribute');

      // Updated SARIF repo URI
      assert(monacoSrc.includes('https://github.com/NDevTK/sanitizer'), 'SARIF URI points to NDevTK/sanitizer');
      assert(!monacoSrc.includes('window._monacoOut'), 'legacy dead _monacoOut stub removed');

      // coi-register.js handles throwing sessionStorage without uncaught exception or reload loop
      let reloaded = false;
      const coiEnv = {
        navigator: { serviceWorker: { register: () => Promise.resolve(), ready: Promise.resolve(), controller: {} } },
        location: { protocol: 'https:', reload: () => { reloaded = true; } },
        console: { warn: () => {}, error: () => {} },
        crossOriginIsolated: false,
      };
      Object.defineProperty(coiEnv, 'sessionStorage', {
        get() { throw new Error('SecurityError'); },
      });
      coiEnv.window = coiEnv;
      vm.runInNewContext(coiSrc, coiEnv, { filename: 'coi-register.js' });
      assertEqual(reloaded, false, 'coi-register must not reload when sessionStorage is blocked');
    },
  },
  {
    name: 'HTML5 RCDATA/RAWTEXT !/ escaper: suppresses provably-inert textarea/xmp text while catching all boundary, empty-hole, script, and style breakouts',
    async fn() {
      const safe = await analyze(
        'var s = location.hash.replace(/\\//g, ""); document.body.innerHTML = "<textarea><textarea />" + s + "</textarea>";',
        { z3: false }
      );
      assertEqual(safe.taintFlows.length, 0, '!/ inside <textarea> closed by </textarea> is inert per HTML5 §13.2.5.12');

      const mustFlag = [
        ['boundary /textarea>', 'var s = location.hash.replace(/\\//g, ""); document.body.innerHTML = "<textarea>" + s + "/textarea><img src=x onerror=alert(1)>";'],
        ['empty-hole < + s + /textarea>', 'var s = location.hash.replace(/[\\/<]/g, ""); document.body.innerHTML = "<textarea><" + s + "/textarea><img src=x onerror=alert(1)>";'],
        ['partial </ + s + >', 'var s = location.hash.replace(/\\//g, ""); document.body.innerHTML = "<textarea></" + s + "><img src=x onerror=alert(1)>";'],
        ['<script> body', 'var s = location.hash.replace(/\\//g, ""); document.body.innerHTML = "<script>" + s + "</script>";'],
        ['<style> body', 'var s = location.hash.replace(/\\//g, ""); document.body.innerHTML = "<style>" + s + "</style>";'],
        ['!/ followed by !< hole', 'var s1 = location.hash.replace(/\\//g, ""); var s2 = location.search.replace(/</g, ""); document.body.innerHTML = "<textarea>" + s1 + s2 + "</textarea>";'],
        ['!/ followed by unknown trusted', 'var s = location.hash.replace(/\\//g, ""); document.body.innerHTML = "<textarea>" + s + document.title + "</textarea>";'],
      ];
      for (const [label, code] of mustFlag) {
        const tr = await analyze(code, { z3: false });
        assertEqual(tr.taintFlows.length, 1, 'must flag breakout case: ' + label);
      }
    },
  },
];

module.exports = { tests };
