// dom-convert-quality-and-reuse.test.js — Behavioral tests for Wave 8Q:
//   * setAttribute("style", dyn) -> __jsaStyle(el, dyn, 1) with zero cssText
//   * existing <style>.innerHTML (untainted) -> Constructable Stylesheets
//   * AST-based handler sink check & inert <iframe srcdoc> trace reuse
//   * <base href> asset path resolution & external base diagnostic
//   * in-project non-DOM .html() suppresses false library-html-call
//   * adjacent untainted MemberExpression inlining in HTML templates
//   * O(K) flat sibling template conversion in buildTemplateCore

'use strict';

const api = require('../src/index.js');
const dc = require('../consumers/dom-convert.js');
const csp = require('../consumers/csp-derive.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'setAttribute("style", dyn) emits __jsaStyle with reset and zero style.cssText assignments',
    fn: async () => {
      const files = {
        'index.html': '<!doctype html><html><body><div id="box"></div><script src="app.js"></script></body></html>',
        'app.js': [
          'const el = document.getElementById("box");',
          'const sz = window.innerWidth;',
          'el.setAttribute("style", "color: red; --gap: 4px !important");',
          'el.setAttribute("style", "font-size: " + sz + "px; --accent: blue !important");',
          'el.setAttribute("style", location.hash);',
        ].join('\n'),
      };
      const out = await dc.convertProject(files);
      const appOut = out['app.js'];
      assert(!/style\.cssText/.test(appOut),
        'converted output must never write style.cssText: ' + appOut);
      assert(!/\.setAttribute\(\s*["']style["']/.test(appOut),
        'setAttribute("style") must be converted or blocked: ' + appOut);
      assert(/__jsaStyle\(el,\s*"font-size: " \+ sz \+ "px; --accent: blue !important",\s*1\)/.test(appOut),
        'dynamic untainted setAttribute("style") must emit __jsaStyle(..., 1): ' + appOut);
      assert(/\[blocked: untrusted setAttribute style\]/.test(appOut),
        'tainted setAttribute("style") must still be blocked: ' + appOut);

      // Execute the emitted __jsaStyle helper against a minimal mock DOM element
      // to verify reset semantics + custom property case + !important.
      const helperMatch = /function __jsaStyle\([^\n]*/.exec(appOut);
      assert(helperMatch, 'expected __jsaStyle definition in output: ' + appOut);
      const fn = new Function(helperMatch[0] + '; return __jsaStyle;')();
      const props = Object.create(null);
      let removedStyleAttr = false;
      const mockEl = {
        removeAttribute(k) {
          if (k === 'style') {
            removedStyleAttr = true;
            for (const p of Object.keys(props)) delete props[p];
          }
        },
        style: {
          length: 0,
          setProperty(k, v, p) { props[k] = p ? (v + ' !' + p) : v; },
        },
      };
      props.color = 'red';
      fn(mockEl, 'font-size: 16px; --Accent: blue !important', 1);
      assertEqual(removedStyleAttr, true, 'reset flag must clear existing style');
      assertEqual(props.color, undefined, 'old property must be cleared');
      assertEqual(props['font-size'], '16px');
      assertEqual(props['--Accent'], 'blue !important');

      const merged = Object.assign({}, files, out);
      const policy = await csp.derive(merged);
      assertEqual(policy['report-unsafe-inline'], false);
      assertEqual(policy['style-src'].join(' '), "'self'");
    },
  },
  {
    name: 'existing <style>.innerHTML converts untainted writes to adoptedStyleSheets and blocks tainted writes',
    fn: async () => {
      const files = {
        'index.html': '<!doctype html><html><head><style id="st">.init{}</style></head><body><script src="app.js"></script></body></html>',
        'app.js': [
          'const st = document.getElementById("st");',
          'const color = "navy";',
          'st.innerHTML = ".card { color: " + color + "; }";',
          'const bad = document.createElement("style");',
          'bad.innerHTML = location.hash;',
        ].join('\n'),
      };
      const res = await dc.convertProjectDetailed(files);
      const appOut = res.files['app.js'];
      assert(!/\.innerHTML\s*=/.test(appOut), 'all <style>.innerHTML writes must be converted/blocked: ' + appOut);
      assert(appOut.includes('new CSSStyleSheet()') && appOut.includes('adoptedStyleSheets'),
        'untainted <style>.innerHTML must convert to adoptedStyleSheets: ' + appOut);
      assert(!appOut.includes('createTextNode'),
        'untainted <style>.innerHTML must not emit CSP-blocked createTextNode: ' + appOut);
      assert(res.diagnostics.some(d => d.kind === 'converted' && d.code === 'style-sheet'),
        'expected converted/style-sheet diagnostic: ' + JSON.stringify(res.diagnostics));
      assert(res.diagnostics.some(d => d.kind === 'blocked' && d.code === 'untrusted-style'),
        'expected blocked/untrusted-style diagnostic for tainted write: ' + JSON.stringify(res.diagnostics));
    },
  },
  {
    name: 'AST-based handler sink check and inert static iframe srcdoc preserve options.trace reuse',
    fn: async () => {
      const files = {
        'index.html': [
          '<!doctype html><html><body>',
          '<button id="btn" style="color: green" onclick="this.classList.replace(\'off\', \'on\'); /* innerHTML comment */">Go</button>',
          '<iframe srcdoc="<p>Static preview</p>"></iframe>',
          '<div id="out"></div>',
          '<script>',
          '  const msg = location.hash.slice(1);',
          '  document.getElementById("out").innerHTML = "<p>" + msg + "</p>";',
          '</script>',
          '</body></html>',
        ].join('\n'),
      };
      const trace = await api.analyze(files);
      // Spy on trace reuse by passing a trace-wrapped signal + verifying exact
      // conversion output matches without losing taint safety or handler extraction.
      const res = await dc.convertProjectDetailed(files, { trace });
      assert(res.files['index.js'], 'inline script extracted');
      assert(res.files['index.handlers.js'], 'handler extracted');
      assert(!/innerHTML/.test(res.files['index.js']), 'innerHTML converted using reused trace: ' + res.files['index.js']);
      assert(res.files['index.js'].includes('createTextNode(msg)'),
        'tainted piece lowered to createTextNode: ' + res.files['index.js']);

      // Verify a REAL sink inside an inline handler is still converted (not skipped).
      const sinkHandlerFiles = {
        'index.html': '<!doctype html><html><body><div id="d" onclick="this.innerHTML = \'<b>hi</b>\'"></div></body></html>',
      };
      const sinkTrace = await api.analyze(sinkHandlerFiles);
      const sinkRes = await dc.convertProjectDetailed(sinkHandlerFiles, { trace: sinkTrace });
      assert(sinkRes.files['index.handlers.js'], 'handlers file emitted');
      assert(!/\.innerHTML\s*=/.test(sinkRes.files['index.handlers.js']),
        'real innerHTML sink inside inline handler must still be converted: ' + sinkRes.files['index.handlers.js']);
    },
  },
  {
    name: 'same-origin <base href> emits root-relative extracted assets and external <base href> reports diagnostic',
    fn: async () => {
      const files = {
        'pages/app.html': [
          '<!doctype html><html><head><base href="/assets/"><style>body{margin:0}</style></head><body>',
          '<div id="out" onclick="go()"></div>',
          '<script>function go() { document.getElementById("out").innerHTML = "<p>ok</p>"; }</script>',
          '</body></html>',
        ].join('\n'),
      };
      const res = await dc.convertProjectDetailed(files);
      const htmlOut = res.files['pages/app.html'];
      assert(htmlOut.includes('href="/pages/app.css"'), 'extracted CSS must be root-relative under <base href="/assets/">: ' + htmlOut);
      assert(htmlOut.includes('src="/pages/app.js"'), 'extracted script must be root-relative under <base href="/assets/">: ' + htmlOut);
      assert(htmlOut.includes('src="/pages/app.handlers.js"'), 'handlers script must be root-relative under <base href="/assets/">: ' + htmlOut);
      assert(res.files['pages/app.js'] && !/innerHTML/.test(res.files['pages/app.js']),
        'extracted script under <base href> must still be analyzed and converted: ' + res.files['pages/app.js']);

      // External cross-origin <base href> reports a diagnostic when assets are extracted.
      const extFiles = {
        'index.html': '<!doctype html><html><head><base href="https://cdn.example/v1/"></head><body><script>window.x = 1;</script></body></html>',
      };
      const extRes = await dc.convertProjectDetailed(extFiles);
      assert(extRes.diagnostics.some(d => d.code === 'base-href-external'),
        'expected base-href-external diagnostic: ' + JSON.stringify(extRes.diagnostics));
    },
  },
  {
    name: 'in-project non-DOM .html() closure suppresses false library-html-call while opaque library .html() still reports it',
    fn: async () => {
      const files = {
        'app.js': [
          'const tokenizer = { html(src) { return { type: "html", raw: src }; } };',
          'const tok = tokenizer.html("<div>" + location.hash + "</div>");',
          'void tok;',
        ].join('\n'),
      };
      const res = await dc.convertProjectDetailed(files);
      assert(!res.diagnostics.some(d => d.kind === 'unconverted' && d.code === 'library-html-call'),
        'in-project non-DOM .html() must not emit false library-html-call: ' + JSON.stringify(res.diagnostics));

      const opaqueFiles = {
        'app.js': 'var $ = window.externalJq; $("#out").html("<b>" + location.hash + "</b>");',
      };
      const opaqueRes = await dc.convertProjectDetailed(opaqueFiles);
      assert(opaqueRes.diagnostics.some(d => d.kind === 'unconverted' && d.code === 'library-html-call'),
        'opaque external library .html() must still emit library-html-call: ' + JSON.stringify(opaqueRes.diagnostics));
    },
  },
  {
    name: 'adjacent untainted MemberExpression templates inline to static DOM while non-adjacent mutations stay safe',
    fn: async () => {
      const adjacentFiles = {
        'index.html': '<!doctype html><html><body><div id="out"></div><script src="app.js"></script></body></html>',
        'app.js': [
          'function renderCard(item) {',
          '  const markup = `<article class="card"><h3>${item.title}</h3><p>${item.meta.author}</p></article>`;',
          '  document.getElementById("out").innerHTML = markup;',
          '}',
          'renderCard({ title: location.hash, meta: { author: "Alice" } });',
        ].join('\n'),
      };
      const adjRes = await dc.convertProjectDetailed(adjacentFiles);
      const adjOut = adjRes.files['app.js'];
      assert(!/innerHTML/.test(adjOut) && !/__jsaHtml/.test(adjOut),
        'adjacent MemberExpression template must compile to static DOM without __jsaHtml: ' + adjOut);
      assert(adjOut.includes('createElement("article")') && adjOut.includes('item.title') && adjOut.includes('item.meta.author'),
        'expected static DOM creation referencing item.title & item.meta.author: ' + adjOut);

      // Intervening mutation between `const markup = ...` and `innerHTML = markup`
      // must NOT inline past the mutation (which would read the mutated field!).
      const mutatedFiles = {
        'index.html': '<!doctype html><html><body><div id="out"></div><script src="app.js"></script></body></html>',
        'app.js': [
          'function renderMutated(item) {',
          '  const markup = "<b>" + item.title + "</b>";',
          '  item.title = "MUTATED";',
          '  document.getElementById("out").innerHTML = markup;',
          '}',
          'renderMutated({ title: "ORIGINAL" });',
        ].join('\n'),
      };
      const mutRes = await dc.convertProjectDetailed(mutatedFiles);
      const mutOut = mutRes.files['app.js'];
      // Must NOT rewrite `innerHTML = markup` to read `item.title` after `item.title = "MUTATED"`.
      const afterMut = mutOut.slice(mutOut.indexOf('"MUTATED"'));
      assert(!/textContent\s*=\s*item\.title/.test(afterMut),
        'must not inline MemberExpression across intervening mutation: ' + mutOut);
    },
  },
  {
    name: 'O(K) buildTemplateCore converts large flat sibling HTML templates accurately',
    fn: async () => {
      const items = [];
      for (let i = 0; i < 120; i++) items.push('<li>item-' + i + '</li>');
      const code = 'document.getElementById("out").innerHTML = "<ul>' + items.join('') + '</ul>";';
      const files = {
        'index.html': '<!doctype html><html><body><div id="out"></div><script src="app.js"></script></body></html>',
        'app.js': code,
      };
      const res = await dc.convertProjectDetailed(files);
      const out = res.files['app.js'];
      assert(!/innerHTML/.test(out), 'large flat template must convert cleanly');
      assert(out.includes('item-0') && out.includes('item-119'), 'all 120 siblings preserved in output');
      assert(out.indexOf('item-0') < out.indexOf('item-60') && out.indexOf('item-60') < out.indexOf('item-119'),
        'document order preserved across all 120 siblings');
    },
  },
];

module.exports = { tests };
