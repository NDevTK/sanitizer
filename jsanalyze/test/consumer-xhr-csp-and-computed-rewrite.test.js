'use strict';

// Behavioral regressions for Wave 8W-a:
//   1. Per-instance XMLHttpRequest call-site isolation across shared helpers
//      (so two XHR instances calling the same `xhr.open`/`setRequestHeader`/`send`
//      never merge URLs, methods, queryKeys, headers, or connect-src origins).
//   2. `setAttributeNS` DOM mutation deduplication keyed on `(namespace, attrName)`
//      rather than `namespace` alone.
//   3. CSP completeness:
//      - dynamic `html-inline-style` inside `innerHTML` emits `img-src: *` with taint labels,
//      - untyped/opaque receiver `setAttribute` / `setAttributeNS` (`dom-attr-write`)
//        emits origins, `unsafe-inline` script/style directives,
//      - JS DOM writes of `javascript:` URLs set `unsafe-inline` script reporting,
//      - local `.css` files (`css-file`) ignore document `<base href>`.
//   4. `dom-convert` safety & multi-file ESM:
//      - dynamic computed property assignments (`el[prop] = val`) guard only observed
//        sink property names and preserve benign property writes (`checked`, `value`, Symbol),
//      - local relative ES module imports (`main.js -> ./ui.js`) remain linked into
//        their importing HTML page's project instead of being orphaned.

const vm = require('vm');
const { assert, assertEqual } = require('./run.js');
const { analyze } = require('../src/index.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const cspDerive = require('../consumers/csp-derive.js');
const domConvert = require('../consumers/dom-convert.js');

const tests = [
  {
    name: 'shared XHR helper preserves concrete/strPattern URL, queryKeys, methods, and locked connect-src origin alongside an opaque dynamic URL',
    async fn() {
      const code = `
        function sendRequest(xhr, method, url, hdrVal) {
          xhr.open(method, url);
          if (hdrVal) xhr.setRequestHeader('X-Mode', hdrVal);
          xhr.send();
        }
        var q = location.search.slice(1);
        var x1 = new XMLHttpRequest();
        sendRequest(x1, 'GET', 'https://api.example.com/search?q=' + encodeURIComponent(q), 'search');
        var x2 = new XMLHttpRequest();
        sendRequest(x2, 'POST', location.hash.slice(1), 'dynamic');
      `;
      const trace = await analyze(code, { z3: false });
      const reqs = fetchTrace.fromTrace(trace);
      assertEqual(reqs.length, 1, 'shared xhr.open site produces 1 merged FetchCallSite');
      const req = reqs[0];
      assertEqual(req.method, 'GET | POST', 'shared xhr.open preserves both HTTP methods');
      assert(req.urlPattern && req.urlPattern.includes('https://api.example.com/search?q=<*>'),
        'shared xhr.open preserves locked urlPattern despite opaque second call: ' + req.urlPattern);
      assert(Array.isArray(req.queryKeys) && req.queryKeys.includes('q'),
        'shared xhr.open preserves queryKeys: ' + JSON.stringify(req.queryKeys));
      const modeHdr = req.headers && req.headers['X-Mode'];
      assert(modeHdr && modeHdr.includes('search') && modeHdr.includes('dynamic'),
        'shared xhr.setRequestHeader preserves both header values: ' + modeHdr);
      const csp = cspDerive.fromTrace(trace, { contextUrl: 'https://app.example.com/' });
      const connectSrc = csp['connect-src'] || [];
      assert(connectSrc.includes('https://api.example.com'),
        'connect-src retains locked https://api.example.com origin alongside dynamic *: ' + JSON.stringify(connectSrc));
      assert(connectSrc.includes('*'),
        'connect-src also includes * for opaque dynamic URL: ' + JSON.stringify(connectSrc));
    },
  },
  {
    name: 'setAttributeNS deduplicates by attribute name and namespace so shared helper keeps distinct attributes separate',
    async fn() {
      const code = `
        function applyAttr(el, ns, name, val) {
          el.setAttributeNS(ns, name, val);
        }
        var svgImg = document.createElementNS('http://www.w3.org/2000/svg', 'image');
        applyAttr(svgImg, null, 'class', 'hero');
        applyAttr(svgImg, 'http://www.w3.org/1999/xlink', 'xlink:href', 'https://cdn.example.com/pic.png');
        applyAttr(svgImg, null, 'style', 'background:url(https://img.example.com/bg.png)');
      `;
      const trace = await analyze(code, { z3: false });
      const csp = cspDerive.fromTrace(trace, { contextUrl: 'https://app.example.com/' });
      const imgSrc = csp['img-src'] || [];
      assert(imgSrc.includes('https://cdn.example.com'),
        'setAttributeNS xlink:href origin preserved: ' + JSON.stringify(imgSrc));
      assert(imgSrc.includes('https://img.example.com'),
        'setAttributeNS style url() origin preserved: ' + JSON.stringify(imgSrc));
    },
  },
  {
    name: 'CSP captures dynamic html-inline-style wildcards, untyped dom-attr-write calls, JS javascript: URLs, and base-href-free local css-file',
    async fn() {
      // 1. Dynamic inline style inside innerHTML
      const dynStyleTrace = await analyze(`
        var u = location.hash.slice(1);
        document.getElementById('out').innerHTML = '<div style="background:url(' + u + ')">hi</div>';
      `, { z3: false });
      const dynStyleCsp = cspDerive.fromTrace(dynStyleTrace, { contextUrl: 'https://app.example.com/' });
      assert((dynStyleCsp['img-src'] || []).includes('*'),
        'dynamic html-inline-style must emit img-src *: ' + JSON.stringify(dynStyleCsp['img-src']));
      const dynEntry = (dynStyleCsp.meta.sources['img-src'] || []).find(s => s.source === 'html-inline-style.dynamic');
      assert(dynEntry && Array.isArray(dynEntry.labels) && dynEntry.labels.length > 0,
        'dynamic html-inline-style preserves taint labels: ' + JSON.stringify(dynEntry));

      // 2. Untyped opaque receiver setAttribute (postMessage e.data)
      const untypedTrace = await analyze(`
        window.addEventListener('message', function(e) {
          e.data.setAttribute('src', 'https://media.example.com/x.png');
          e.data.setAttribute('onclick', 'doThing()');
          e.data.setAttribute('style', 'background:url(https://bg.example.com/a.jpg)');
        });
      `, { z3: false });
      const untypedCsp = cspDerive.fromTrace(untypedTrace, { contextUrl: 'https://app.example.com/' });
      assert((untypedCsp['img-src'] || []).includes('https://media.example.com'),
        'untyped setAttribute src emits img-src origin: ' + JSON.stringify(untypedCsp['img-src']));
      assert((untypedCsp['img-src'] || []).includes('https://bg.example.com'),
        'untyped setAttribute style emits img-src origin: ' + JSON.stringify(untypedCsp['img-src']));
      assertEqual(untypedCsp['report-unsafe-inline-script'], true,
        'untyped setAttribute onclick requires unsafe-inline script');
      assertEqual(untypedCsp['report-unsafe-inline-style'], true,
        'untyped setAttribute style requires unsafe-inline style');

      // 3. JS DOM write of javascript: URL requires unsafe-inline script
      const jsUrlTrace = await analyze(`
        var a = document.createElement('a');
        a.href = 'javascript:alert(1)';
      `, { z3: false });
      const jsUrlCsp = cspDerive.fromTrace(jsUrlTrace, { contextUrl: 'https://app.example.com/' });
      assertEqual(jsUrlCsp['report-unsafe-inline-script'], true,
        'JS assignment a.href = "javascript:..." requires report-unsafe-inline-script');

      // 4. Local css-file ignores document <base href>
      const cssBaseTrace = await analyze({
        'index.html': '<!doctype html><head><base href="https://base.example.com/"><link rel="stylesheet" href="local.css"></head><body></body>',
        'local.css': 'body { background: url("bg.png"); }',
      }, { z3: false });
      const cssBaseCsp = cspDerive.fromTrace(cssBaseTrace, { contextUrl: 'https://app.example.com/' });
      const imgList = cssBaseCsp['img-src'] || [];
      assert(!imgList.includes('https://base.example.com'),
        'local css-file relative url() must NOT inherit document <base href>: ' + JSON.stringify(imgList));
    },
  },
  {
    name: 'dom-convert computed property assignment guard blocks unsafe sink writes while preserving benign props and Symbol keys',
    async fn() {
      const src = `
        function setProp(el, k, v) {
          return (el[k] = v);
        }
        var u = location.hash.slice(1);
        var s = document.createElement('script');
        setProp(s, 'src', u);
        var inp = document.createElement('input');
        setProp(inp, 'checked', true);
      `;
      const trace = await analyze({ 'app.js': src }, { z3: false });
      const { code } = domConvert.convertJsFileDetailed(src, trace, 'app.js');
      assert(code.includes('__safeOrigin'), 'expected __safeOrigin guard for script.src flow: ' + code);

      // Execute rewritten setProp in VM to verify runtime semantics:
      //  - unsafe cross-origin src is blocked
      //  - safe same-origin src succeeds
      //  - benign checked=true succeeds and returns true
      //  - Symbol key succeeds without TypeError
      const sandbox = {
        location: { origin: 'https://app.example.com', href: 'https://app.example.com/', hash: '#https://evil.example/x.js' },
        URL,
        document: {
          createElement(tag) { return { tagName: tag.toUpperCase() }; },
        },
      };
      vm.runInNewContext(code + '\nthis.__setProp = setProp;', sandbox);
      const setProp = sandbox.__setProp;

      const scriptEl = { tagName: 'SCRIPT' };
      setProp(scriptEl, 'src', 'https://evil.example/pwn.js');
      assertEqual(scriptEl.src, undefined, 'cross-origin script.src must be blocked');
      setProp(scriptEl, 'src', '/static/ok.js');
      assertEqual(scriptEl.src, '/static/ok.js', 'same-origin script.src must be allowed');

      const inputEl = { tagName: 'INPUT' };
      const retBool = setProp(inputEl, 'checked', true);
      assertEqual(inputEl.checked, true, 'benign boolean property checked must NOT be corrupted by URL sanitizer');
      assertEqual(retBool, true, 'assignment expression return value must be preserved');

      const sym = Symbol('priv');
      setProp(inputEl, sym, 42);
      assertEqual(inputEl[sym], 42, 'Symbol property key must pass through without TypeError');
    },
  },
  {
    name: 'dom-convert links local relative ES module dependencies into their importing HTML page project',
    async fn() {
      const files = {
        'index.html': '<!doctype html><html><body><div id="out"></div><script type="module" src="main.js"></script></body></html>',
        'main.js': "import { render } from './ui.js';\nrender(location.hash.slice(1));\n",
        'ui.js': "export function render(msg) {\n  document.getElementById('out').innerHTML = '<b>' + msg + '</b>';\n}\n",
      };
      const res = await domConvert.convertProjectDetailed(files, { z3: false });
      const uiOut = res.files['ui.js'];
      assert(typeof uiOut === 'string', 'ui.js should be converted');
      assert(uiOut.includes('createTextNode'),
        'linked local ESM ui.js should convert tainted interpolation to createTextNode rather than falling back to __jsaHtml: ' + uiOut);
      assert(!uiOut.includes('__jsaHtml'),
        'linked local ESM ui.js should not need runtime __jsaHtml fallback: ' + uiOut);
    },
  },
];

module.exports = { tests };
