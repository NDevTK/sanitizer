// dom-convert-security-hardening.test.js — Behavioral tests for Wave 8U-a:
// - Dedicated __safeProtocol allowlist for .protocol setters (closing the
//   scheme-less "javascript" relative-URL bypass in __safeNav)
// - __safeOrigin guards for active-code call/new/import sinks (Worker,
//   SharedWorker, serviceWorker.register, import(), importScripts, Worklet.addModule)
// - Blocking tainted HTMLMetaElement.content and execCommand("insertHTML", ...)
// - Explicit unconverted diagnostics for DOMParser.parseFromString,
//   Document.parseHTMLUnsafe, and Object.assign(el, { innerHTML })
// - CSS sinks on URL-bearing CSSStyleDeclaration properties guarded by __safeCssVal
// - WHATWG HTML §4.8.4.2.1 srcset parsing in __jsaHtml/__applySafeAttrs/__jsaSetAttr
//   (preserving data:image/png;base64,... and comma-containing CDN URLs while
//   blocking javascript: and non-raster data: candidates)
// - TrustedHTML preservation in __jsaHtml and inert-document Range CSP precision

'use strict';

const vm = require('vm');
const api = require('../index.js');
const { assert, assertEqual } = require('./run.js');

const dc = api.security.domConvert;
const cspDerive = api.security.cspDerive;

const tests = [
  {
    name: 'protocol setters use __safeProtocol allowlist and reject scheme-less "javascript"',
    fn: async () => {
      const code = [
        'location.protocol = location.hash;',
        'const a = document.createElement("a");',
        'a.protocol = location.search;',
      ].join('\n');
      const t0 = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(t0.taintFlows.length, 2);

      const conv = dc.convertJsFileDetailed(code, t0, '<input>.js');
      assert(conv.code.includes('__safeProtocol'), 'must inject __safeProtocol helper');
      assert(!conv.code.includes('__safeNav'), 'must not use __safeNav for .protocol');
      assertEqual(
        conv.diagnostics.filter(d => d.kind === 'url-guarded' && d.code === 'untrusted-protocol').length,
        2
      );

      // Re-analysis must report zero remaining flows, and re-conversion must be idempotent.
      const t1 = await api.analyze(conv.code, { inputType: 'js', z3: false });
      assertEqual(t1.taintFlows.length, 0);
      const conv2 = dc.convertJsFileDetailed(conv.code, t1, '<input>.js');
      assertEqual(conv2.code, conv.code);

      // Execute __safeProtocol directly in VM to verify runtime allowlist semantics.
      const helperSrc = dc.RUNTIME_HELPERS.protocol.code.replace(/%NAME%/g, '__safeProtocol');
      const sandbox = { console: { warn() {} } };
      vm.runInNewContext(helperSrc, sandbox);
      const safeProto = sandbox.__safeProtocol;
      assertEqual(safeProto('https:'), 'https:');
      assertEqual(safeProto('http:'), 'http:');
      assertEqual(safeProto('https'), 'https');
      assertEqual(safeProto('HTTP'), 'HTTP');
      assertEqual(safeProto('  https:  '), 'https:');
      // Scheme-less "javascript" previously bypassed new URL("javascript", location.href)!
      assertEqual(safeProto('javascript'), undefined);
      assertEqual(safeProto('javascript:'), undefined);
      assertEqual(safeProto('data'), undefined);
      assertEqual(safeProto('data:'), undefined);
      assertEqual(safeProto('vbscript:'), undefined);
      assertEqual(safeProto('blob:'), undefined);
      assertEqual(safeProto('https://evil.example'), undefined);
    },
  },
  {
    name: 'active-code call, constructor, and dynamic import sinks are guarded with __safeOrigin',
    fn: async () => {
      const snippets = [
        ['Worker', 'const w = new Worker(location.hash);'],
        ['SharedWorker', 'const sw = new SharedWorker(location.hash);'],
        ['serviceWorker.register', 'navigator.serviceWorker.register(location.hash);'],
        ['import()', 'const p = import(location.hash);'],
        ['importScripts', 'importScripts("safe.js", location.hash);'],
        ['Worklet.addModule', 'CSS.paintWorklet.addModule(location.hash);'],
      ];
      for (const [label, code] of snippets) {
        const t0 = await api.analyze(code, { inputType: 'js', z3: false });
        assert(t0.taintFlows.length >= 1, label + ' must report initial flow');
        const conv = dc.convertJsFileDetailed(code, t0, '<input>.js');
        assert(conv.code.includes('__safeOrigin'), label + ' must inject __safeOrigin');
        assert(
          conv.diagnostics.some(d => d.kind === 'url-guarded' && d.code === 'untrusted-active-url'),
          label + ' must emit untrusted-active-url diagnostic'
        );
        const t1 = await api.analyze(conv.code, { inputType: 'js', z3: false });
        assertEqual(t1.taintFlows.length, 0);
      }
    },
  },
  {
    name: 'tainted meta.content and execCommand(insertHTML) are blocked; unhandled HTML sinks emit unconverted diagnostics',
    fn: async () => {
      const blockedCases = [
        ['meta.content', 'const m = document.createElement("meta"); m.content = location.hash;', 'untrusted-meta-content'],
        ['execCommand', 'document.execCommand("insertHTML", false, location.hash);', 'untrusted-exec-command'],
      ];
      for (const [label, code, expectedCode] of blockedCases) {
        const t0 = await api.analyze(code, { inputType: 'js', z3: false });
        assertEqual(t0.taintFlows.length, 1);
        const conv = dc.convertJsFileDetailed(code, t0, '<input>.js');
        assert(
          conv.diagnostics.some(d => d.kind === 'blocked' && d.code === expectedCode),
          label + ' must emit blocked:' + expectedCode
        );
        const t1 = await api.analyze(conv.code, { inputType: 'js', z3: false });
        assertEqual(t1.taintFlows.length, 0);
      }

      const unhandledCases = [
        ['DOMParser', 'new DOMParser().parseFromString(location.hash, "text/html");'],
        ['parseHTMLUnsafe', 'Document.parseHTMLUnsafe(location.hash);'],
        ['Object.assign', 'Object.assign(document.body, { innerHTML: location.hash });'],
      ];
      for (const [label, code] of unhandledCases) {
        const t0 = await api.analyze(code, { inputType: 'js', z3: false });
        assertEqual(t0.taintFlows.length, 1);
        const conv = dc.convertJsFileDetailed(code, t0, '<input>.js');
        assert(
          conv.diagnostics.some(d => d.kind === 'unconverted' && d.code === 'unsupported-sink-syntax'),
          label + ' must emit explicit unconverted diagnostic instead of silently skipping'
        );
      }
    },
  },
  {
    name: 'URL-bearing CSSStyleDeclaration properties are flagged and guarded with __safeCssVal without FP on width/color',
    fn: async () => {
      const vuln = [
        'document.body.style.backgroundImage = "url(" + location.hash + ")";',
        'document.body.style.cursor = "url(" + location.search + "), auto";',
        'document.body.style.width = location.hash;',
      ].join('\n');
      const t0 = await api.analyze(vuln, { inputType: 'js', z3: false });
      assertEqual(t0.taintFlows.length, 2);
      assert(t0.taintFlows.every(f => f.sink.kind === 'css' && f.sink.targetType === 'CSSStyleDeclaration'));

      const conv = dc.convertJsFileDetailed(vuln, t0, '<input>.js');
      assert(conv.code.includes('__safeCssVal'), 'must inject __safeCssVal');
      assertEqual(
        conv.diagnostics.filter(d => d.kind === 'css-guarded' && d.code === 'untrusted-css-value').length,
        2
      );
      const t1 = await api.analyze(conv.code, { inputType: 'js', z3: false });
      assertEqual(t1.taintFlows.length, 0);
    },
  },
  {
    name: 'WHATWG srcset parsing in __applySafeAttrs and __jsaSetAttr preserves data:image base64 and comma CDN URLs while blocking unsafe candidates',
    fn: async () => {
      const applySrc = dc.RUNTIME_HELPERS.attrs.code.replace(/%NAME%/g, '__applySafeAttrs');
      const setAttrSrc = dc.RUNTIME_HELPERS.setAttr.code.replace(/%NAME%/g, '__jsaSetAttr');
      const urlSrc = dc.RUNTIME_HELPERS.url.code.replace(/%NAME%/g, '__safeUrl');
      const sandbox = { URL, location: { href: 'https://app.example/', origin: 'https://app.example' }, console: { warn() {} } };
      vm.runInNewContext(applySrc + '\n' + setAttrSrc + '\n' + urlSrc, sandbox);

      const makeImg = () => {
        const attrs = new Map();
        return {
          localName: 'img',
          tagName: 'IMG',
          namespaceURI: 'http://www.w3.org/1999/xhtml',
          hasAttribute: (k) => attrs.has(k),
          setAttribute: (k, v) => attrs.set(k, v),
          getAttribute: (k) => attrs.get(k),
        };
      };

      const validDataSrcset = 'data:image/png;base64,iVBORw0KGgo= 1x, https://cdn.example/w_400,q_80/pic.png 2x';
      const img1 = makeImg();
      sandbox.__applySafeAttrs(img1, 'srcset="' + validDataSrcset + '"');
      assertEqual(img1.getAttribute('srcset'), validDataSrcset);

      const img2 = makeImg();
      sandbox.__jsaSetAttr(img2, null, 'srcset', validDataSrcset, 0, sandbox.__safeUrl, 0);
      assertEqual(img2.getAttribute('srcset'), validDataSrcset);

      // Unsafe second candidate must still be rejected.
      const badSrcset = 'https://cdn.example/pic.png 1x, javascript:alert(1) 2x';
      const img3 = makeImg();
      sandbox.__applySafeAttrs(img3, 'srcset="' + badSrcset + '"');
      assertEqual(img3.getAttribute('srcset'), undefined);

      const img4 = makeImg();
      sandbox.__jsaSetAttr(img4, null, 'srcset', badSrcset, 0, sandbox.__safeUrl, 0);
      assertEqual(img4.getAttribute('srcset'), undefined);

      // Non-raster data: URI in srcset must still be rejected.
      const badSvgSrcset = 'data:image/svg+xml;base64,PHN2Zz4= 1x';
      const img5 = makeImg();
      sandbox.__applySafeAttrs(img5, 'srcset="' + badSvgSrcset + '"');
      assertEqual(img5.getAttribute('srcset'), undefined);
    },
  },
  {
    name: '__jsaHtml preserves TrustedHTML inputs and does not falsely force CSP unsafe-inline via inert createHTMLDocument',
    fn: async () => {
      // 1. TrustedHTML preservation at runtime (must not stringify before createContextualFragment).
      const htmlSrc = dc.RUNTIME_HELPERS.html.code.replace(/%NAME%/g, '__jsaHtml');
      let seenInput = null;
      const trustedObj = { __brand: 'TrustedHTML', toString() { throw new Error('must not stringify TrustedHTML'); } };
      const fakeFrag = { nodeType: 11, lastChild: null, previousSibling: null };
      const fakeDoc = {
        createElement: () => ({ nodeType: 1, localName: 'div', namespaceURI: 'http://www.w3.org/1999/xhtml', attributes: [] }),
        createRange: () => ({
          selectNodeContents() {},
          createContextualFragment(inp) { seenInput = inp; return fakeFrag; },
        }),
        adoptNode(n) { return n; },
      };
      const sandbox = {
        trustedTypes: { isHTML: (x) => x === trustedObj },
        document: Object.assign({}, fakeDoc, { implementation: { createHTMLDocument: () => fakeDoc } }),
      };
      vm.runInNewContext(htmlSrc, sandbox);
      sandbox.__jsaHtml(null, trustedObj);
      assert(seenInput === trustedObj, '__jsaHtml must pass TrustedHTML directly to createContextualFragment');

      // 2. Inert createHTMLDocument Range inside __jsaHtml must not force CSP unsafe-inline.
      const dynSrc = 'document.body.innerHTML = window.dynamicHtml;';
      const t0 = await api.analyze(dynSrc, { inputType: 'js', z3: false });
      const conv = dc.convertJsFileDetailed(dynSrc, t0, '<input>.js');
      assert(conv.code.includes('__jsaHtml'), 'dynamic untainted HTML should use __jsaHtml');
      const t1 = await api.analyze(conv.code, { inputType: 'js', z3: false });
      const csp = await cspDerive.derive(conv.code, { trace: t1, z3: false });
      assertEqual(csp['report-unsafe-inline'], false);
      assertEqual(csp['report-unsafe-inline-script'], false);
      assertEqual(csp['report-unsafe-inline-style'], false);

      // 3. Control: live document.createRange().createContextualFragment("<script>...") MUST still flag unsafe-inline-script.
      const liveSrc = 'const r = document.createRange(); r.createContextualFragment("<script>window.x=1</script>");';
      const cspLive = await cspDerive.derive(liveSrc, { z3: false });
      assertEqual(cspLive['report-unsafe-inline-script'], true);
    },
  },
];

module.exports = { tests };
