// consumer-completeness-and-quality.test.js — behavioral tests for Wave 7D
// consumer completeness, CSP/fetch-trace fidelity, and dom-convert quality &
// multi-page scaling.

'use strict';

const vm = require('vm');
const JSA = require('../index.js');
const { cspDerive, fetchTrace, domConvert } = JSA.security;
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'csp-derive: static <link> multi-token rel, manifest, prefetch, and imagesrcset',
    fn: async () => {
      const html = [
        '<!doctype html><html><head>',
        '<link rel="preload stylesheet" as="style" href="https://css.example/a.css">',
        '<link rel="preload" as="manifest" href="https://man.example/app.webmanifest">',
        '<link rel="prefetch" href="https://pre.example/next.json">',
        '<link rel="preload" as="image" imagesrcset="https://img1.example/a.png 1x, https://img2.example/b.png 2x">',
        '</head><body></body></html>',
      ].join('\n');
      const policy = await cspDerive.derive(html, { contextUrl: 'https://app.example/' });
      assert(policy['style-src'].includes('https://css.example'), 'style-src: ' + JSON.stringify(policy['style-src']));
      assert(policy['manifest-src'].includes('https://man.example'), 'manifest-src: ' + JSON.stringify(policy['manifest-src']));
      assert(policy['connect-src'].includes('https://pre.example'), 'connect-src: ' + JSON.stringify(policy['connect-src']));
      assert(policy['img-src'].includes('https://img1.example'), 'img-src 1: ' + JSON.stringify(policy['img-src']));
      assert(policy['img-src'].includes('https://img2.example'), 'img-src 2: ' + JSON.stringify(policy['img-src']));
    },
  },
  {
    name: 'csp-derive: dynamic <link> manifest, icon, prefetch, preload-without-as, and imageSrcset',
    fn: async () => {
      const code = [
        'var l1 = document.createElement("link"); l1.rel = "preload"; l1.as = "manifest"; l1.href = "https://d-man.example/m.json";',
        'var l2 = document.createElement("link"); l2.rel = "shortcut icon"; l2.href = "https://d-ico.example/fav.ico";',
        'var l3 = document.createElement("link"); l3.rel = "prefetch"; l3.href = "https://d-pre.example/chunk.json";',
        'var l4 = document.createElement("link"); l4.rel = "preload"; l4.href = "https://d-any.example/data";',
        'var l5 = document.createElement("link"); l5.rel = "preload"; l5.as = "image"; l5.imageSrcset = "https://d-img.example/x.webp 2x";',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(policy['manifest-src'].includes('https://d-man.example'), 'manifest-src: ' + JSON.stringify(policy['manifest-src']));
      assert(policy['img-src'].includes('https://d-ico.example'), 'icon img-src: ' + JSON.stringify(policy['img-src']));
      assert(policy['img-src'].includes('https://d-img.example'), 'imageSrcset img-src: ' + JSON.stringify(policy['img-src']));
      assert(policy['connect-src'].includes('https://d-pre.example'), 'prefetch connect-src: ' + JSON.stringify(policy['connect-src']));
      assert(policy['connect-src'].includes('https://d-any.example'), 'preload-no-as connect-src: ' + JSON.stringify(policy['connect-src']));
    },
  },
  {
    name: 'csp-derive: style.innerHTML CSS origins, script.innerHTML inline flag, and Range.createContextualFragment',
    fn: async () => {
      const code = [
        'var st = document.createElement("style");',
        'st.innerHTML = "body { background: url(https://bg.example/hero.png); }";',
        'var sc = document.createElement("script");',
        'sc.innerHTML = "window.__boot = 1;";',
        'var r = document.createRange();',
        'r.createContextualFragment("<img src=\\"https://frag.example/pic.jpg\\">");',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(policy['img-src'].includes('https://bg.example'), 'style.innerHTML bg: ' + JSON.stringify(policy['img-src']));
      assert(policy['img-src'].includes('https://frag.example'), 'fragment img: ' + JSON.stringify(policy['img-src']));
      assertEqual(policy['report-unsafe-inline-style'], true);
      assertEqual(policy['report-unsafe-inline'], true);
    },
  },
  {
    name: 'csp-derive: dynamic HTML template leading slot widens img-src and preserves static <style> URLs',
    fn: async () => {
      const code = [
        'var el = document.getElementById("a");',
        'el.innerHTML = "<img src=\\"" + location.hash.slice(1) + "\\">";',
        'var el2 = document.getElementById("b");',
        'el2.innerHTML = "<style>body{background:url(https://s.example/a.png);color:" + location.hash.slice(1) + "}</style>";',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(policy['img-src'].includes('*'), 'dynamic leading img src widens img-src: ' + JSON.stringify(policy['img-src']));
      assert(policy['img-src'].includes('https://s.example'), 'static URL inside dynamic <style> preserved: ' + JSON.stringify(policy['img-src']));
      assertEqual(policy['report-unsafe-inline-style'], true);
    },
  },
  {
    name: 'csp-derive: HTMLCanvasElement.toDataURL() emits data: instead of wildcard *',
    fn: async () => {
      const code = [
        'var c = document.createElement("canvas");',
        'var img = document.createElement("img");',
        'img.src = c.toDataURL("image/png");',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(policy['img-src'].includes('data:'), 'data: in img-src: ' + JSON.stringify(policy['img-src']));
      assert(!policy['img-src'].includes('*'), 'no wildcard * in img-src: ' + JSON.stringify(policy['img-src']));
    },
  },
  {
    name: 'csp-derive: CSS Values 4 src(), -webkit-mask, custom property URLs without wildcarding opaque --vars',
    fn: async () => {
      const code = [
        'var el = document.getElementById("x");',
        'el.style.setProperty("background-image", "src(\\"https://v4.example/p.webp\\")");',
        'el.style.setProperty("-webkit-mask", "url(https://mask.example/m.svg)");',
        'el.style.setProperty("--bg-img", "url(https://var.example/v.png)");',
        'el.style.setProperty("--top-bg-light", location.hash.slice(1));',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(policy['img-src'].includes('https://v4.example'), 'CSS4 src(): ' + JSON.stringify(policy['img-src']));
      assert(policy['img-src'].includes('https://mask.example'), '-webkit-mask: ' + JSON.stringify(policy['img-src']));
      assert(policy['img-src'].includes('https://var.example'), '--bg-img: ' + JSON.stringify(policy['img-src']));
      assert(!policy['img-src'].includes('*'), 'opaque --var must not wildcard img-src: ' + JSON.stringify(policy['img-src']));
    },
  },
  {
    name: 'csp-derive: Cache.add / addAll, CSSStyleSheet.addRule, and same-origin <a ping> dedup',
    fn: async () => {
      const html = [
        '<!doctype html><html><body>',
        '<a href="/next" ping="https://app.example/ping https://analytics.example/ping">go</a>',
        '<script>',
        'caches.open("v1").then(function(c) {',
        '  c.add("https://c1.example/a");',
        '  c.addAll(["https://c2.example/b", "https://c3.example/c"]);',
        '});',
        'document.styleSheets[0].addRule(".hero", "background: url(https://rule.example/r.png)");',
        '</script></body></html>',
      ].join('\n');
      const policy = await cspDerive.derive(html, { contextUrl: 'https://app.example/' });
      assert(policy['connect-src'].includes('https://analytics.example'), 'ping cross-origin: ' + JSON.stringify(policy['connect-src']));
      assert(!policy['connect-src'].includes('https://app.example'), 'same-origin ping deduped to self: ' + JSON.stringify(policy['connect-src']));
      assert(policy['connect-src'].includes('https://c1.example'), 'Cache.add: ' + JSON.stringify(policy['connect-src']));
      assert(policy['connect-src'].includes('https://c2.example'), 'Cache.addAll[0]: ' + JSON.stringify(policy['connect-src']));
      assert(policy['connect-src'].includes('https://c3.example'), 'Cache.addAll[1]: ' + JSON.stringify(policy['connect-src']));
      assert(policy['img-src'].includes('https://rule.example'), 'CSSStyleSheet.addRule: ' + JSON.stringify(policy['img-src']));
    },
  },
  {
    name: 'fetch-trace: Node fetch(url, init) and http.request / http.get options objects',
    fn: async () => {
      const code = [
        'const http = require("http");',
        'fetch("https://api.example/v1", { method: "POST", headers: { "X-Key": "k1" }, body: "x=1" });',
        'http.request({ hostname: "svc.internal", port: 8080, path: "/items", method: "PUT", headers: { Accept: "application/json" } });',
        'http.get({ protocol: "https:", host: "cdn.example:443", path: "/data.json" });',
      ].join('\n');
      const sites = await fetchTrace.trace(code, { platform: 'node' });
      const fSite = sites.find(s => s.api === 'fetch');
      assert(fSite, 'Node fetch found: ' + JSON.stringify(sites));
      assertEqual(fSite.url, 'https://api.example/v1');
      assertEqual(fSite.method, 'POST');
      assertEqual(fSite.headers['X-Key'], 'k1');
      assertEqual(fSite.body, 'x=1');

      const reqSite = sites.find(s => s.api === 'http.request');
      assert(reqSite, 'http.request found: ' + JSON.stringify(sites));
      assertEqual(reqSite.url, 'http://svc.internal:8080/items');
      assertEqual(reqSite.method, 'PUT');
      assertEqual(reqSite.headers.Accept, 'application/json');

      const getSite = sites.find(s => s.api === 'http.get');
      assert(getSite, 'http.get found: ' + JSON.stringify(sites));
      assertEqual(getSite.url, 'https://cdn.example:443/data.json');
      assertEqual(getSite.method, 'GET');
    },
  },
  {
    name: 'fetch-trace: WebSocket.send correlation, Cache.add/addAll, nested Request(URL), multi-hole body, and OneOf XHR headers',
    fn: async () => {
      const code = [
        'var ws = new WebSocket("wss://rt.example/sock");',
        'ws.send(\'{"type":"ping","id":1}\');',
        'caches.open("v1").then(function(c) {',
        '  c.add("https://c1.example/x");',
        '  c.addAll(["https://c2.example/y", "https://c3.example/z"]);',
        '});',
        'fetch(new Request(new URL("/v2/items", "https://api.example")));',
        'fetch("/submit", { method: "POST", body: "a=1&b=" + location.hash.slice(1) + "&c=2" });',
        'var x = new XMLHttpRequest();',
        'x.open("POST", "/hdr");',
        'x.setRequestHeader(location.search ? "X-A" : "X-B", "1");',
        'x.send();',
      ].join('\n');
      const sites = await fetchTrace.trace(code);

      const wsSite = sites.find(s => s.api === 'WebSocket');
      assert(wsSite, 'WebSocket found');
      assertEqual(wsSite.url, 'wss://rt.example/sock');
      assertEqual(wsSite.body, '{"type":"ping","id":1}');
      assert(wsSite.bodyFields && Object.prototype.hasOwnProperty.call(wsSite.bodyFields, 'type') &&
        Object.prototype.hasOwnProperty.call(wsSite.bodyFields, 'id'),
        'WebSocket JSON bodyFields: ' + JSON.stringify(wsSite.bodyFields));

      const cacheUrls = sites.filter(s => s.api === 'Cache.add' || s.api === 'Cache.addAll').map(s => s.url).sort();
      assertEqual(cacheUrls.join(','), 'https://c1.example/x,https://c2.example/y,https://c3.example/z');

      const nestedReq = sites.find(s => s.api === 'fetch' && s.url === 'https://api.example/v2/items');
      assert(nestedReq, 'nested Request(URL) unwrapped: ' + JSON.stringify(sites.filter(s => s.api === 'fetch')));

      const submitSite = sites.find(s => s.api === 'fetch' && s.url === '/submit');
      assert(submitSite, 'submit fetch found');
      const fieldNames = Object.keys(submitSite.bodyFields || {});
      assert(fieldNames.includes('a') && fieldNames.includes('b') && fieldNames.includes('c'),
        'multi-hole form bodyFields captures fields past first hole: ' + JSON.stringify(submitSite.bodyFields));

      const xhrSite = sites.find(s => s.api === 'XMLHttpRequest');
      assert(xhrSite, 'XHR found');
      assertEqual(xhrSite.headers['X-A'], '1');
      assertEqual(xhrSite.headers['X-B'], '1');
    },
  },
  {
    name: 'dom-convert: extracted <style> preserves media, title, disabled, and blocking attributes onto <link>',
    fn: async () => {
      const html = '<!doctype html><html><head><style media="print" title="alt" disabled blocking="render">body{color:black}</style></head><body></body></html>';
      const out = await domConvert.convertProject({ 'index.html': html });
      const outHtml = out['index.html'] || '';
      assert(/<link\b[^>]*rel="stylesheet"/.test(outHtml), outHtml);
      assert(/media="print"/.test(outHtml), 'media preserved: ' + outHtml);
      assert(/title="alt"/.test(outHtml), 'title preserved: ' + outHtml);
      assert(/\bdisabled\b/.test(outHtml), 'disabled preserved: ' + outHtml);
      assert(/blocking="render"/.test(outHtml), 'blocking preserved: ' + outHtml);
    },
  },
  {
    name: 'dom-convert: generated handlers.js null-guards selectors so missing elements never break later handlers',
    fn: async () => {
      const html = '<!doctype html><html><body><div id="gone" style="color: red"></div><div id="kept" style="color: blue"></div></body></html>';
      const res = domConvert.convertHtmlMarkup(html, 'page.html');
      const js = res.handlers && res.handlers.content;
      assert(js && js.includes('if (!el) return;'), 'null guard emitted: ' + js);
      const applied = [];
      const keptEl = {
        style: { setProperty: (p, v) => applied.push(p + ':' + v) },
      };
      const sandbox = {
        document: {
          getElementById: (id) => (id === 'kept' ? keptEl : null),
          querySelector: () => null,
        },
      };
      vm.createContext(sandbox);
      vm.runInContext(js, sandbox);
      assertEqual(applied.join(','), 'color:blue');
    },
  },
  {
    name: 'dom-convert: Stage B skips CSSStyleSheet.replaceSync when <style> contains @import, converts normal/commented <style>',
    fn: async () => {
      const codeWithImport = [
        'var s = document.createElement("style");',
        's.textContent = "@import url(\\"https://fonts.example/a.css\\"); body { color: red; }";',
        'document.head.appendChild(s);',
      ].join('\n');
      const res1 = await domConvert.convertProjectDetailed({ 'a.js': codeWithImport });
      assert(!/new CSSStyleSheet\(\)/.test(res1.files['a.js']), 'must not convert @import style: ' + res1.files['a.js']);
      assert(res1.diagnostics.some(d => d.kind === 'unconverted' && d.code === 'style-element-import'),
        'must emit style-element-import diagnostic: ' + JSON.stringify(res1.diagnostics));

      const codeCommented = [
        'var s2 = document.createElement("style");',
        's2.textContent = "/* @import in comment */ body { color: blue; }";',
        'document.head.appendChild(s2);',
      ].join('\n');
      const res2 = await domConvert.convertProjectDetailed({ 'b.js': codeCommented });
      assert(/new CSSStyleSheet\(\)/.test(res2.files['b.js']), 'commented @import still converts: ' + res2.files['b.js']);
    },
  },
  {
    name: 'dom-convert: multi-page shared script reuses precomputed options.trace across pages without duplicate rewrites or diagnostics',
    fn: async () => {
      const files = {
        'a.html': '<!doctype html><html><body><div id="out"></div><script src="common.js"></script><script>document.getElementById("out").innerHTML = "<em>a</em>";</script></body></html>',
        'b.html': '<!doctype html><html><body><div id="out"></div><script src="common.js"></script><script>document.getElementById("out").innerHTML = "<em>b</em>";</script></body></html>',
        'c.html': '<!doctype html><html><body><div id="out"></div><script src="common.js"></script><script>document.getElementById("out").innerHTML = "<em>c</em>";</script></body></html>',
        'common.js': 'document.getElementById("out").innerHTML = "<b>shared</b>";',
      };
      const trace = await JSA.analyze(files, { z3: false });
      const res = await domConvert.convertProjectDetailed(files, { trace, z3: false });
      assert(!/\.innerHTML\s*=/.test(res.files['common.js']), 'common.js converted: ' + res.files['common.js']);
      assert(!/\.innerHTML\s*=/.test(res.files['a.js']), 'a.js converted: ' + res.files['a.js']);
      assert(!/\.innerHTML\s*=/.test(res.files['b.js']), 'b.js converted: ' + res.files['b.js']);
      assert(!/\.innerHTML\s*=/.test(res.files['c.js']), 'c.js converted: ' + res.files['c.js']);
      const commonHtmlDiags = res.diagnostics.filter(d => d.file === 'common.js' && d.code === 'html-sink');
      assertEqual(commonHtmlDiags.length, 1);
    },
  },
  {
    name: 'csp-derive: exact concatPattern + safe numeric holes suppress false * on calc/translate3d/static url()',
    fn: async () => {
      const code = [
        'var el = document.getElementById("box");',
        'var h = el.offsetHeight;',
        'var w = parseInt(location.hash.slice(1), 10);',
        'var s = document.createElement("style");',
        's.textContent = ".a { width: calc(100% - " + w + "px); transform: translate3d(0, " + h + "px, 0); background: url(https://cdn.example/bg.png); }";',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(policy['img-src'].includes('https://cdn.example'), 'static url extracted: ' + JSON.stringify(policy['img-src']));
      assert(!policy['img-src'].includes('*'), 'no false * in img-src: ' + JSON.stringify(policy['img-src']));
      assert(!policy['style-src'].includes('*'), 'no false * in style-src: ' + JSON.stringify(policy['style-src']));
      assert(!policy['font-src'].includes('*'), 'no false * in font-src: ' + JSON.stringify(policy['font-src']));
    },
  },
  {
    name: 'csp-derive soundness: non-atom numeric concat followed by attacker CSS still widens to *',
    fn: async () => {
      const code = [
        'var s = document.createElement("style");',
        's.textContent = ".a { background: url(https://cdn.example/bg.png); width: " + parseInt(location.hash.slice(1), 10) + "px; " + location.search + " }";',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(policy['style-src'].includes('*'), 'attacker CSS must emit style-src *: ' + JSON.stringify(policy['style-src']));
      assert(policy['img-src'].includes('*'), 'attacker CSS must emit img-src *: ' + JSON.stringify(policy['img-src']));
      assert(policy['font-src'].includes('*'), 'attacker CSS must emit font-src *: ' + JSON.stringify(policy['font-src']));
    },
  },
  {
    name: 'csp-derive: style.appendChild(document.createTextNode(...)) extracts exact CSS without false *',
    fn: async () => {
      const staticCode = [
        'var s = document.createElement("style");',
        's.appendChild(document.createTextNode("body { color: red; background: url(https://tn.example/p.png); }"));',
      ].join('\n');
      const p1 = await cspDerive.derive(staticCode, { contextUrl: 'https://app.example/' });
      assert(p1['img-src'].includes('https://tn.example'), 'static textNode url: ' + JSON.stringify(p1['img-src']));
      assert(!p1['style-src'].includes('*') && !p1['img-src'].includes('*') && !p1['font-src'].includes('*'),
        'static textNode must not wildcard: ' + JSON.stringify({ s: p1['style-src'], i: p1['img-src'], f: p1['font-src'] }));

      const taintedCode = [
        'var s = document.createElement("style");',
        's.appendChild(document.createTextNode(location.hash));',
      ].join('\n');
      const p2 = await cspDerive.derive(taintedCode, { contextUrl: 'https://app.example/' });
      assert(p2['style-src'].includes('*') && p2['img-src'].includes('*') && p2['font-src'].includes('*'),
        'tainted textNode must still wildcard: ' + JSON.stringify({ s: p2['style-src'], i: p2['img-src'], f: p2['font-src'] }));
    },
  },
  {
    name: 'csp-derive: dynamic HTML relative URLs & safe-hole <style> avoid false *, while tainted document.write warns',
    fn: async () => {
      const safeCode = [
        'var el = document.getElementById("a");',
        'var el2 = document.getElementById("b");',
        'var h = el.offsetHeight;',
        'var x = location.hash.slice(1);',
        'el.innerHTML = "<img src=\\"/assets/" + x + "\\"><svg><use href=\\"#icon-" + x + "\\"></use></svg>";',
        'el2.innerHTML = "<style>.a { top: " + h + "px; }</style>";',
      ].join('\n');
      const p1 = await cspDerive.derive(safeCode, { contextUrl: 'https://app.example/' });
      assert(!p1['img-src'].includes('*'), 'relative /assets/ and #icon- must not wildcard img-src: ' + JSON.stringify(p1['img-src']));
      assert(!p1['style-src'].includes('*'), 'safe-hole dynamic <style> must not wildcard style-src: ' + JSON.stringify(p1['style-src']));
      assert(!p1['font-src'].includes('*'), 'safe-hole dynamic <style> must not wildcard font-src: ' + JSON.stringify(p1['font-src']));

      const taintedWrite = 'document.write("<script src=\\"" + location.hash.slice(1) + "\\"></script>");';
      const p2 = await cspDerive.derive(taintedWrite, { contextUrl: 'https://app.example/' });
      assert(p2['script-src'].includes('*'), 'tainted script src widens script-src: ' + JSON.stringify(p2['script-src']));
      assert(p2.warnings.some(w => w.code === 'tainted-csp-directive' && w.directive === 'script-src'),
        'tainted dynamicWildcard must emit tainted-csp-directive warning: ' + JSON.stringify(p2.warnings));
    },
  },
  {
    name: 'csp-derive: <link> routing handles static HTML id, querySelector rel=canonical, and DISJUNCT targets',
    fn: async () => {
      const html = [
        '<!doctype html><html><head><link id="canon" rel="canonical" href="https://app.example/"></head><body><script>',
        'var x = location.hash.slice(1);',
        'document.getElementById("canon").href = "https://other.example/" + x;',
        'var q = document.querySelector("link[rel=\\"canonical\\"]");',
        'if (q) q.href = "https://other2.example/" + x;',
        'var c = document.querySelector("link[rel=\\"canonical\\"]") || document.createElement("link");',
        'c.rel = "canonical";',
        'c.href = location.href;',
        '</script></body></html>',
      ].join('\n');
      const policy = await cspDerive.derive(html, { contextUrl: 'https://app.example/' });
      assert(!policy['style-src'].includes('*') && !policy['style-src'].includes('https://other.example') &&
        !policy['style-src'].includes('https://other2.example'),
        'canonical link updates must not leak into style-src: ' + JSON.stringify(policy['style-src']));
    },
  },
  {
    name: 'csp-derive: new URL, location.origin, document.baseURI, location.protocol, and safe bare relative URLs lock origins soundly',
    fn: async () => {
      const safeCode = [
        'var x = location.hash.slice(1);',
        'var n = document.getElementById("b").offsetHeight;',
        'var s1 = document.createElement("script"); s1.src = new URL("/app.js", location.origin).href;',
        'var s2 = document.createElement("script"); s2.src = new URL("/js/" + x, location.href).href;',
        'var s3 = document.createElement("script"); s3.src = new URL("https://cdn1.example/" + x).href;',
        'var s4 = document.createElement("script"); s4.src = new URL("./chunk-" + x, "https://cdn2.example/app/main.js").href;',
        'var s5 = document.createElement("script"); s5.src = location.origin + "/local/" + x;',
        'var s6 = document.createElement("script"); s6.src = document.baseURI + "assets/" + x;',
        'var s7 = document.createElement("script"); s7.src = location.protocol + "//cdn3.example/" + x;',
        'var s8 = document.createElement("script"); s8.src = "chunk_" + x + ".js";',
        'var s9 = document.createElement("script"); s9.src = "chunk-" + n + ".js";',
      ].join('\n');
      const pSafe = await cspDerive.derive(safeCode, { contextUrl: 'https://app.example/' });
      assert(!pSafe['script-src'].includes('*'), 'locked URLs must not emit script-src *: ' + JSON.stringify(pSafe['script-src']));
      assert(pSafe['script-src'].includes('https://cdn1.example'), 'cdn1: ' + JSON.stringify(pSafe['script-src']));
      assert(pSafe['script-src'].includes('https://cdn2.example'), 'cdn2: ' + JSON.stringify(pSafe['script-src']));
      assert(pSafe['script-src'].includes('https://cdn3.example'), 'cdn3: ' + JSON.stringify(pSafe['script-src']));

      // Soundness: untrusted suffix right after location.origin (`.evil.com`) or full attacker URL to new URL() MUST wildcard.
      const pUnsafe1 = await cspDerive.derive(
        'var s = document.createElement("script"); s.src = location.origin + location.hash.slice(1);',
        { contextUrl: 'https://app.example/' });
      assert(pUnsafe1['script-src'].includes('*'), 'location.origin + untrusted must wildcard: ' + JSON.stringify(pUnsafe1['script-src']));

      const pUnsafe2 = await cspDerive.derive(
        'var s = document.createElement("script"); s.src = new URL(location.hash.slice(1), location.origin).href;',
        { contextUrl: 'https://app.example/' });
      assert(pUnsafe2['script-src'].includes('*'), 'new URL(untrusted, location.origin) must wildcard: ' + JSON.stringify(pUnsafe2['script-src']));
    },
  },
  {
    name: 'csp-derive: CSSStyleSheet.addRule uses declList (no spurious style-src/font-src *) and safe-hole srcset locks origins',
    fn: async () => {
      const code = [
        'document.styleSheets[0].addRule(".hero", location.hash.slice(1));',
        'var h = document.getElementById("b").offsetHeight;',
        'var img = document.createElement("img");',
        'img.srcset = "/img/" + h + ".png 1x, https://cdn.example/img/" + h + "@2x.png 2x";',
      ].join('\n');
      const policy = await cspDerive.derive(code, { contextUrl: 'https://app.example/' });
      assert(!policy['style-src'].includes('*'), 'addRule declList must not emit style-src *: ' + JSON.stringify(policy['style-src']));
      assert(!policy['font-src'].includes('*'), 'addRule declList must not emit font-src *: ' + JSON.stringify(policy['font-src']));
      assert(policy['img-src'].includes('https://cdn.example'), 'srcset cdn origin: ' + JSON.stringify(policy['img-src']));

      const srcsetOnly = await cspDerive.derive(
        'var h = document.getElementById("b").offsetHeight; var img = document.createElement("img"); img.srcset = "/img/" + h + ".png 1x, https://cdn.example/img/" + h + "@2x.png 2x";',
        { contextUrl: 'https://app.example/' });
      assert(!srcsetOnly['img-src'].includes('*'), 'safe-hole srcset must not emit img-src *: ' + JSON.stringify(srcsetOnly['img-src']));
      assert(srcsetOnly['img-src'].includes('https://cdn.example'), 'safe-hole srcset extracts cdn origin: ' + JSON.stringify(srcsetOnly['img-src']));
    },
  },
];

module.exports = { tests };
