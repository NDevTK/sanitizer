// script-reflection-and-csp3.test.js — focused behavioral tests for Wave 7B:
//   * HTML §3.1.4 / §4.12.1.1 `document.currentScript` reflection across
//     classic inline/external scripts, ES modules (`null`), async callbacks
//     (`null`), multi-script summary-cache isolation, and mutation soundness
//   * HTML §2.6.1 static reflected IDL attributes (`.src`, `.href`, `.id`,
//     `.className`, `<base href>`, relative resolution, `hasAttribute`, and
//     non-shadowing of live taint-source properties like `HTMLInputElement.value`)
//   * CSP3 `object-src` same-origin `<object>` / `<embed>` fix
//   * CSP3 `<script type="importmap">` / `<script type="speculationrules">`
//     inline-script reporting without breaking `dom-convert` preservation
//   * CSP3 CSS-resource-safe dynamic `<style>` / `cssText` / `style.prop`
//     precision, multi-segment literal scanning, and taint-label provenance

'use strict';

const api = require('../src/index.js');
const cspDerive = require('../consumers/csp-derive.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const domConvert = require('../consumers/dom-convert.js');
const { assert, assertEqual, assertDeepEqual } = require('./run.js');

const tests = [
  {
    name: 'document.currentScript reflects classic script src, data-* attributes, dataset, hasAttribute, and attributes',
    async fn() {
      const html = '<!doctype html><html><head>' +
        '<script src="https://cdn.example/widget.js" data-site="SITE123" data-mode="auto" defer></script>' +
        '</head><body></body></html>';
      const widgetSrc = `
        (function() {
          var s = document.currentScript;
          var sid = s.getAttribute('data-site');
          var mode = s.dataset.mode;
          var hasSite = s.hasAttribute('data-site');
          var hasMissing = s.hasAttribute('data-missing');
          var host = new URL(s.src).origin;
          if (hasSite && !hasMissing && mode === 'auto') {
            fetch(host + '/collect?sid=' + sid);
          } else {
            fetch('https://unreachable.invalid/dead');
          }
        })();
      `;
      const tr = await api.analyze(html, {
        inputType: 'html',
        contextUrl: 'https://app.example/',
        loadExternal: (spec) => spec.includes('widget.js') ? widgetSrc : null,
        z3: false,
      });
      const ft = fetchTrace.fromTrace(tr);
      assertEqual(ft.length, 1, 'only the live branch fetch must be reached: ' + JSON.stringify(ft));
      assertEqual(ft[0].url, 'https://cdn.example/collect?sid=SITE123',
        'fetch URL must resolve concretely from currentScript.src and data-site');
      const csp = cspDerive.fromTrace(tr, { contextUrl: 'https://app.example/' });
      assert(csp['connect-src'].includes('https://cdn.example'),
        'connect-src must include resolved script origin: ' + JSON.stringify(csp['connect-src']));
      assert(!csp['connect-src'].includes('*'),
        'connect-src must not widen to wildcard when currentScript.src is concrete: ' + JSON.stringify(csp['connect-src']));
    },
  },
  {
    name: 'document.currentScript is null in ES modules and async callbacks, isolates multi-script helpers, and invalidates on mutation',
    async fn() {
      // 1. ES module: document.currentScript === null per HTML §4.12.1.1.
      const modHtml = '<!doctype html><html><body>' +
        '<script type="module">' +
        'if (document.currentScript !== null) eval(location.hash.slice(1));' +
        '</script></body></html>';
      const trMod = await api.analyze(modHtml, { inputType: 'html', z3: false });
      assertEqual(trMod.taintFlows.length, 0, 'ES module must fold document.currentScript to null');

      // 2. Async callback: document.currentScript === null per HTML §3.1.4.
      const cbHtml = '<!doctype html><html><body>' +
        '<script data-k="ok">' +
        'document.addEventListener("click", function() {' +
        '  if (document.currentScript !== null) eval(location.hash.slice(1));' +
        '});' +
        '</script></body></html>';
      const trCb = await api.analyze(cbHtml, { inputType: 'html', z3: false });
      assertEqual(trCb.taintFlows.length, 0, 'event callback must fold document.currentScript to null');

      // 3. Multi-script helper calling document.currentScript must NOT reuse stale summary across scripts.
      const multiHtml = '<!doctype html><html><body>' +
        '<script data-tag="first">' +
        'function readTag() { return document.currentScript.getAttribute("data-tag"); }' +
        'if (readTag() !== "first") eval(location.hash.slice(1));' +
        '</script>' +
        '<script data-tag="second">' +
        'if (readTag() === "second") document.body.innerHTML = location.hash.slice(1);' +
        '</script>' +
        '</body></html>';
      const trMulti = await api.analyze(multiHtml, { inputType: 'html', z3: false });
      assertEqual(trMulti.taintFlows.length, 1,
        'second script calling helper must observe its own data-tag="second" without stale summary');
      assertEqual(trMulti.taintFlows[0].sink.prop, 'innerHTML',
        'only the second script innerHTML flow must fire (first script guard must hold)');

      // 4. Mutation soundness: setAttribute on currentScript must invalidate static reflection.
      const mutHtml = '<!doctype html><html><body>' +
        '<script data-site="safe">' +
        'document.currentScript.setAttribute("data-site", location.hash.slice(1));' +
        'document.body.innerHTML = document.currentScript.getAttribute("data-site");' +
        '</script></body></html>';
      const trMut = await api.analyze(mutHtml, { inputType: 'html', z3: false });
      assert(trMut.taintFlows.length >= 1,
        'mutating currentScript attribute must propagate taint instead of returning stale static HTML attr');
    },
  },
  {
    name: 'HTML §2.6.1 static reflected IDL attributes resolve URLs with contextUrl/baseHref without shadowing live taint sources',
    async fn() {
      // 1. `<script id="loader" src="https://cdn.example/ad.js?serve=Z42&placement=docs">`
      const html1 = '<!doctype html><html><body>' +
        '<script id="loader" src="https://cdn.example/ad.js?serve=Z42&amp;placement=docs"></script>' +
        '<script>' +
        'var u = new URL(document.getElementById("loader").src);' +
        'fetch("https://srv.example/ads/" + u.searchParams.get("serve") + ".json?p=" + u.searchParams.get("placement"));' +
        '</script></body></html>';
      const tr1 = await api.analyze(html1, {
        inputType: 'html',
        contextUrl: 'https://app.example/',
        loadExternal: (spec) => spec.includes('ad.js') ? '' : null,
        z3: false,
      });
      const ft1 = fetchTrace.fromTrace(tr1);
      assertEqual(ft1.length, 1, 'must discover reflected-src fetch');
      assertEqual(ft1[0].url, 'https://srv.example/ads/Z42.json?p=docs',
        'reflected HTMLScriptElement.src must preserve query params through URL parsing');
      const csp1 = cspDerive.fromTrace(tr1, { contextUrl: 'https://app.example/' });
      assert(csp1['connect-src'].includes('https://srv.example') && !csp1['connect-src'].includes('*'),
        'connect-src must resolve exact origin without wildcard: ' + JSON.stringify(csp1['connect-src']));

      // 1b. Soundness: when an external script is NOT loaded, static reflection stays conservative.
      const tr1Unloaded = await api.analyze(html1, {
        inputType: 'html',
        contextUrl: 'https://app.example/',
        z3: false,
      });
      const ft1Unloaded = fetchTrace.fromTrace(tr1Unloaded);
      assertEqual(ft1Unloaded.length, 1, 'unloaded script test must still record fetch call');
      assertEqual(ft1Unloaded[0].url, null,
        'unloaded external script must conservatively avoid folding static reflected src');

      // 2. Relative URL resolved against `<base href>` and `contextUrl`.
      const html2 = '<!doctype html><html><head><base href="https://static.example/v2/"></head><body>' +
        '<a id="lnk" href="api/data.json">go</a>' +
        '<script>fetch(document.getElementById("lnk").href);</script></body></html>';
      const tr2 = await api.analyze(html2, { inputType: 'html', contextUrl: 'https://app.example/index.html', z3: false });
      const ft2 = fetchTrace.fromTrace(tr2);
      assertEqual(ft2.length, 1, 'must discover reflected-href fetch');
      assertEqual(ft2[0].url, 'https://static.example/v2/api/data.json',
        'relative reflected href must resolve against <base href>');

      // 3. Soundness: `<input id="q" value="safe">` MUST NOT fold live `.value` to static attribute `"safe"`.
      const html3 = '<!doctype html><html><body>' +
        '<input id="q" value="safe">' +
        '<script>if (document.getElementById("q").value !== "safe") document.body.innerHTML = location.hash.slice(1);</script></body></html>';
      const tr3 = await api.analyze(html3, { inputType: 'html', z3: false });
      assert(tr3.taintFlows.length >= 1,
        'static HTML value attribute must NEVER fold live user-mutable HTMLInputElement.value to a constant');
    },
  },
  {
    name: 'CSP3 object-src emits self for same-origin <object>/<embed> and reports unsafe-inline for importmap/speculationrules',
    async fn() {
      const objHtml = '<!doctype html><html><body><object data="/report.pdf"></object></body></html>';
      const cspObj = await cspDerive.derive(objHtml, { contextUrl: 'https://app.example/' });
      assertDeepEqual(cspObj['object-src'], ["'self'"],
        'same-origin <object data="/report.pdf"> must yield object-src self, not none');

      const embHtml = '<!doctype html><html><body><embed src="https://app.example/widget.pdf"></body></html>';
      const cspEmb = await cspDerive.derive(embHtml, { contextUrl: 'https://app.example/' });
      assertDeepEqual(cspEmb['object-src'], ["'self'"],
        'same-origin absolute <embed src> must yield object-src self, not none');

      const cleanHtml = '<!doctype html><html><body><p>hi</p></body></html>';
      const cspClean = await cspDerive.derive(cleanHtml, { contextUrl: 'https://app.example/' });
      assertDeepEqual(cspClean['object-src'], ["'none'"],
        'page without <object>/<embed> must still default object-src to none');

      // Inline <script type="speculationrules"> uses the dedicated CSP3
      // `'inline-speculation-rules'` keyword rather than forcing `'unsafe-inline'`.
      const specHtml = '<!doctype html><html><head>' +
        '<script type="speculationrules">{"prerender":[{"where":{"href_matches":"/*"}}]}</script>' +
        '</head><body></body></html>';
      const cspSpec = await cspDerive.derive(specHtml, { contextUrl: 'https://app.example/' });
      assertEqual(cspSpec['report-unsafe-inline-script'], false,
        'inline <script type="speculationrules"> must NOT force report-unsafe-inline-script');
      assert(cspSpec['script-src'].includes("'inline-speculation-rules'"),
        'inline <script type="speculationrules"> must emit inline-speculation-rules in script-src: ' +
        JSON.stringify(cspSpec['script-src']));
      const dcSpec = domConvert.convertHtmlMarkup(specHtml, 'index.html');
      assertEqual(dcSpec.extractedScripts.length, 0,
        'dom-convert must keep speculationrules JSON verbatim without extracting it as JS');

      const impHtml = '<!doctype html><html><head>' +
        '<script type="importmap">{"imports":{"a":"/a.js"}}</script>' +
        '</head><body></body></html>';
      const cspImp = await cspDerive.derive(impHtml, { contextUrl: 'https://app.example/' });
      assertEqual(cspImp['report-unsafe-inline-script'], true,
        'non-empty inline <script type="importmap"> must report unsafe-inline-script');

      // Inert JSON data block does NOT require unsafe-inline-script.
      const jsonHtml = '<!doctype html><html><head>' +
        '<script type="application/json">{"ok":true}</script>' +
        '</head><body></body></html>';
      const cspJson = await cspDerive.derive(jsonHtml, { contextUrl: 'https://app.example/' });
      assertEqual(cspJson['report-unsafe-inline-script'], false,
        'inert <script type="application/json"> must NOT report unsafe-inline-script');
    },
  },
  {
    name: 'CSP3 dynamic <style> suppresses false wildcards for provably numeric/CSS-safe interpolations while soundly flagging untrusted/unknown CSS',
    async fn() {
      // 1. Numeric DOM measurement + middle static url(...) -> exact img-src origin, NO wildcards.
      const safeNumJs = `
        var s = document.createElement('style');
        var h = document.body.offsetHeight;
        var w = parseInt(location.hash.slice(1), 10);
        s.textContent = '.a { top: ' + h + 'px; background: url(https://cdn.example/bg.png); width: ' + w + 'px; }';
      `;
      const cspSafe = await cspDerive.derive(safeNumJs, { contextUrl: 'https://app.example/', z3: false });
      assert(!cspSafe['style-src'].includes('*'),
        'numeric-only dynamic <style> must not add * to style-src: ' + JSON.stringify(cspSafe['style-src']));
      assert(!cspSafe['font-src'].includes('*'),
        'numeric-only dynamic <style> must not add * to font-src: ' + JSON.stringify(cspSafe['font-src']));
      assert(!cspSafe['img-src'].includes('*'),
        'numeric-only dynamic <style> must not add * to img-src: ' + JSON.stringify(cspSafe['img-src']));
      assert(cspSafe['img-src'].includes('https://cdn.example'),
        'middle static url(...) inside multi-hole dynamic <style> must still populate img-src: ' + JSON.stringify(cspSafe['img-src']));

      // 2. Soundness: numeric hole INSIDE dynamic host of url(...) MUST still widen to *.
      const dynHostJs = `
        var s = document.createElement('style');
        var shard = document.body.offsetHeight;
        s.textContent = '.a { background: url(https://cdn' + shard + '.example/bg.png); }';
      `;
      const cspDynHost = await cspDerive.derive(dynHostJs, { contextUrl: 'https://app.example/', z3: false });
      assert(cspDynHost['img-src'].includes('*'),
        'dynamic host inside url(...) must still widen img-src to *: ' + JSON.stringify(cspDynHost['img-src']));

      // 3. Soundness: untrusted string interpolation MUST still widen style-src/img-src/font-src to * AND carry taint labels.
      const taintedJs = `
        var s = document.createElement('style');
        s.textContent = '.a { top: ' + location.hash.slice(1) + 'px; }';
      `;
      const cspTainted = await cspDerive.derive(taintedJs, { contextUrl: 'https://app.example/', z3: false });
      assert(cspTainted['style-src'].includes('*') && cspTainted['img-src'].includes('*') && cspTainted['font-src'].includes('*'),
        'untrusted string in <style> must soundly widen style-src, img-src, and font-src to *');
      const styleStar = cspTainted.meta.sources['style-src'].find(e => e.origin === '*');
      assert(styleStar && Array.isArray(styleStar.labels) && styleStar.labels.includes('url'),
        'tainted dynamic <style> wildcard must preserve taint labels in meta.sources: ' + JSON.stringify(styleStar));

      // 4. Soundness: untainted unknown string MUST still widen to * (could contain url/@import).
      const unknownJs = `
        var s = document.createElement('style');
        s.textContent = '.a { ' + window.unknownThemeCss + ' }';
      `;
      const cspUnknown = await cspDerive.derive(unknownJs, { contextUrl: 'https://app.example/', z3: false });
      assert(cspUnknown['style-src'].includes('*') && cspUnknown['img-src'].includes('*'),
        'unknown untainted string in <style> must soundly widen to *');
    },
  },
];

module.exports = { tests };
