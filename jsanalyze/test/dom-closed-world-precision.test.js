// dom-closed-world-precision.test.js — behavioral & soundness tests for:
//   * Closed-world `domTokens` class-token domain & RegExp token-set refutation
//     (including `/i`, `\s` + `\u00a0` NBSP, `cloneNode`, and `docClass:*` soundness)
//   * Closed-world static HTML `attrValuesByName`, Selectors Level 4 `attrPreds`
//     (`=`, `~=`, `|=`, `^=`, `$=`, `*=`, `i`/`s`), and `getAttribute('class')`
//     reflection of `refinedProps.className` (plus `<svg>` & proto-override soundness)
//   * `DOMTokenList` `.classList` attribute-dirtiness precision (and non-classList
//     custom TypeDB soundness)
//   * WHATWG HTML §3.1.3 `Document` named-property tag check (`embed`/`form`/
//     `iframe`/`img`/`object`) and closed-world non-IDL `Document` property resolution
//   * Closed-world `Node.className`, read-only DOM query methods & `.type` on
//     `Node`/`Element`/`HTMLElement`, `Document.getElementsByName` `innerType`
//     refinement, and WebIDL §3.7.4 `Element` brand check `TypeError`
//   * Live detached `cel:` `childNodes`/`children`, `cloneNode` on `V.DISJUNCT`,
//     and `isGuaranteedNoThrowTypeDbCall` try/catch precision & soundness
//   * Depth-2 nested exact-loop `ai:` key composition + `forInKeyUsed` soundness,
//     widened-array prototype non-smearing, `KEY_LIST` widening (`dynTailKeys` +
//     `variantKey`), and monotonic `dom:__attrsDirty` summary elision soundness

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'domTokens closed-world class token refutation and /i, NBSP, cloneNode, docClass:* soundness',
    async fn() {
      // 1. Static HTML with known class tokens: non-present class regexes are refuted.
      const cleanHtml = `<!doctype html><html><body>
        <div id="box" class="btn primary"></div>
        <span class="badge"></span>
        <div id="out"></div>
        <script>
          var el = document.getElementById('box');
          var anyEl = document.querySelectorAll('div')[0];
          var raw = location.hash.slice(1);
          var norm = (' ' + anyEl.className + ' ').replace(/[\\t\\r\\n\\f]/g, ' ');
          if (/ modal /.test(norm)) {
            document.getElementById('out').innerHTML = raw;
          }
          var toks = (anyEl.className.match(/[^\\x20\\t\\r\\n\\f]+/g) || []).join(' ');
          if (/(^|\\s)dropdown(\\s|$)/.test(toks)) {
            document.getElementById('out').innerHTML = raw;
          }
          // cloneNode preserves closed-world domTokens: non-present class stays refuted.
          var cloned = el.cloneNode(true);
          if (/(^|\\s)modal(\\s|$)/.test(cloned.className)) {
            document.getElementById('out').innerHTML = raw;
          }
        </script>
      </body></html>`;
      const cleanTrace = await api.analyze(cleanHtml, { z3: false });
      assertEqual(cleanTrace.partial, false, 'domTokens clean case must finish FULL');
      assertEqual(cleanTrace.taintFlows.length, 0,
        'absent class tokens must be refuted across replace/match/join/cloneNode; got ' +
        cleanTrace.taintFlows.length);

      // 1b. Soundness: /\\bmodal\\b/ matches hyphenated token "btn-modal" even though
      //     "modal" is not an HTML class token; must NOT be refuted.
      const wordBoundHtml = `<!doctype html><html><body>
        <div class="btn-modal"></div>
        <div id="out"></div>
        <script>
          var anyEl = document.querySelectorAll('div')[0];
          if (/\\bmodal\\b/.test(anyEl.className)) {
            document.getElementById('out').innerHTML = location.hash.slice(1);
          }
        </script>
      </body></html>`;
      const wbTrace = await api.analyze(wordBoundHtml, { z3: false });
      assertEqual(wbTrace.partial, false, 'domTokens \\\\b soundness case must finish FULL');
      assert(wbTrace.taintFlows.length >= 1,
        'word-boundary /\\\\bmodal\\\\b/ matching hyphenated class "btn-modal" MUST NOT be refuted');

      // 2. Soundness: case-insensitive /i flag matches "btn" against /\\bBTN\\b/i.
      const ciHtml = `<!doctype html><html><body>
        <div id="box" class="btn primary"></div>
        <div id="out"></div>
        <script>
          var el = document.getElementById('box');
          if (/\\bBTN\\b/i.test(el.className)) {
            document.getElementById('out').innerHTML = location.hash.slice(1);
          }
        </script>
      </body></html>`;
      const ciTrace = await api.analyze(ciHtml, { z3: false });
      assertEqual(ciTrace.partial, false, 'domTokens /i case must finish FULL');
      assert(ciTrace.taintFlows.length >= 1,
        'case-insensitive /i regex matching static class token MUST NOT be refuted');

      // 3. Soundness: NBSP (\\u00a0) is NOT ASCII whitespace, so "btn\\u00a0modal" is a
      //    single HTML class token, yet JS RegExp \\s DOES match \\u00a0!
      const nbspHtml = `<!doctype html><html><body>
        <div id="box" class="btn\u00a0modal"></div>
        <div id="out"></div>
        <script>
          var el = document.getElementById('box');
          if (/(^|\\s)modal(\\s|$)/.test(el.className)) {
            document.getElementById('out').innerHTML = location.hash.slice(1);
          }
        </script>
      </body></html>`;
      const nbspTrace = await api.analyze(nbspHtml, { z3: false });
      assertEqual(nbspTrace.partial, false, 'domTokens NBSP case must finish FULL');
      assert(nbspTrace.taintFlows.length >= 1,
        'JS RegExp \\\\s matching NBSP inside a class token MUST NOT be refuted');

      // 4. Soundness: dynamic className write poisons docClass:* so unknown elements
      //    can now hold "modal".
      const dirtyHtml = `<!doctype html><html><body>
        <div id="box" class="btn"></div>
        <div id="other"></div>
        <div id="out"></div>
        <script>
          document.getElementById('other').className = location.search.slice(1);
          var anyEl = document.querySelectorAll('div')[0];
          if (/\\bmodal\\b/.test(anyEl.className)) {
            document.getElementById('out').innerHTML = location.hash.slice(1);
          }
        </script>
      </body></html>`;
      const dirtyTrace = await api.analyze(dirtyHtml, { z3: false });
      assertEqual(dirtyTrace.partial, false, 'domTokens dirty docClass:* case must finish FULL');
      assert(dirtyTrace.taintFlows.length >= 1,
        'dynamic className write must dirty docClass:* so later regex test stays sound');
    },
  },
  {
    name: 'Closed-world attrValuesByName, Selectors Level 4 attrPreds, and getAttribute(class) reflection',
    async fn() {
      // 1. Non-matching attribute value predicates refute static querySelectorAll.
      const refuteHtml = `<!doctype html><html><body>
        <button id="b" data-toggle="tooltip" data-role="nav-item" lang="en-US" class="alpha beta"></button>
        <div id="out"></div>
        <script>
          var raw = location.hash.slice(1);
          var bad = [
            document.querySelectorAll('[data-toggle="modal"]'),
            document.querySelectorAll('[data-toggle^="drop"]'),
            document.querySelectorAll('[data-toggle$="bar"]'),
            document.querySelectorAll('[data-toggle*="carou"]'),
            document.querySelectorAll('[data-role~="tab"]'),
            document.querySelectorAll('[lang|="fr"]'),
            document.querySelectorAll('[data-toggle="TOOLTIP" s]'),
          ];
          for (var i = 0; i < bad.length; i++) {
            if (bad[i].length > 0) {
              document.getElementById('out').innerHTML = raw;
            }
          }
          // getAttribute('class') reflects refinedProps.className on HTML elements.
          var d = document.createElement('div');
          d.className = 'active';
          if (d.getAttribute('class') === 'missing') {
            document.getElementById('out').innerHTML = raw;
          }
        </script>
      </body></html>`;
      const refuteTrace = await api.analyze(refuteHtml, { z3: false });
      assertEqual(refuteTrace.partial, false, 'attrPreds refutation case must finish FULL');
      assertEqual(refuteTrace.taintFlows.length, 0,
        'non-matching Selectors L4 attrPreds and className reflection must suppress dead sinks; got ' +
        refuteTrace.taintFlows.length);

      // 2. Soundness: matching attrPreds (including `i` flag and `|=` hyphen match) MUST fire.
      const matchHtml = `<!doctype html><html><body>
        <button data-toggle="tooltip" lang="en-US"></button>
        <div id="out1"></div><div id="out2"></div>
        <script>
          var raw = location.hash.slice(1);
          if (document.querySelectorAll('[data-toggle="TOOLTIP" i]').length > 0) {
            document.getElementById('out1').innerHTML = raw;
          }
          if (document.querySelectorAll('[lang|="en"]').length > 0) {
            document.getElementById('out2').innerHTML = raw;
          }
        </script>
      </body></html>`;
      const matchTrace = await api.analyze(matchHtml, { z3: false });
      assertEqual(matchTrace.partial, false, 'attrPreds matching case must finish FULL');
      assertEqual(matchTrace.taintFlows.length, 2,
        'matching Selectors L4 attrPreds (i flag and |=) must both reach their sinks; got ' +
        matchTrace.taintFlows.length);

      // 3. Soundness: mutating the attribute via setAttribute or dataset invalidates static refutation.
      const mutHtml = `<!doctype html><html><body>
        <button id="b" data-toggle="tooltip"></button>
        <div id="out"></div>
        <script>
          document.getElementById('b').dataset.toggle = 'modal';
          if (document.querySelectorAll('[data-toggle="modal"]').length > 0) {
            document.getElementById('out').innerHTML = location.hash.slice(1);
          }
        </script>
      </body></html>`;
      const mutTrace = await api.analyze(mutHtml, { z3: false });
      assertEqual(mutTrace.partial, false, 'attrPreds mutation soundness case must finish FULL');
      assert(mutTrace.taintFlows.length >= 1,
        'dataset write must dirty docAttr:data-toggle so [data-toggle="modal"] is no longer refuted');
    },
  },
  {
    name: 'DOMTokenList .classList dirties only docAttr:class without poisoning unrelated attributes',
    async fn() {
      const html = `<!doctype html><html><body>
        <div id="box" data-toggle="tooltip"></div>
        <div id="out1"></div>
        <div id="out2"></div>
        <script>
          var raw = location.hash.slice(1);
          var anyEl = document.querySelector('div');
          anyEl.classList.add('modal');
          // Unrelated attribute [data-toggle="modal"] must remain provably empty.
          if (document.querySelectorAll('[data-toggle="modal"]').length > 0) {
            document.getElementById('out1').innerHTML = raw;
          }
          // Class .modal WAS added via classList, so .modal must NOT be refuted.
          if (document.querySelectorAll('.modal').length > 0) {
            document.getElementById('out2').innerHTML = raw;
          }
        </script>
      </body></html>`;
      const trace = await api.analyze(html, { z3: false });
      assertEqual(trace.partial, false, 'DOMTokenList classList precision case must finish FULL');
      assertEqual(trace.taintFlows.length, 1,
        'classList.add("modal") must flag .modal (out2) while keeping [data-toggle="modal"] (out1) empty; got ' +
        trace.taintFlows.length);
    },
  },
  {
    name: 'WHATWG HTML Document named-property tag check and closed-world non-IDL Document properties',
    async fn() {
      // 1. Clean HTML without embed/form/iframe/img/object: document.uniqueID is undefined
      //    and dynamic document[key] does not resolve to Window.
      const cleanHtml = `<!doctype html><html><body>
        <div id="app"></div>
        <div id="out"></div>
        <script>
          var raw = location.hash.slice(1);
          if (document.uniqueID) {
            document.getElementById('out').innerHTML = raw;
          }
          var expando = 'sizzle' + (1 * new Date());
          var probe = document[expando];
          if (probe === window) {
            document.getElementById('out').innerHTML = raw;
          }
        </script>
      </body></html>`;
      const cleanTrace = await api.analyze(cleanHtml, { z3: false });
      assertEqual(cleanTrace.partial, false, 'Document non-IDL clean case must finish FULL');
      assertEqual(cleanTrace.taintFlows.length, 0,
        'document.uniqueID and document[expando] === window must be dead without named HTML tags; got ' +
        cleanTrace.taintFlows.length);

      // 2. Soundness: with <img name="uniqueID">, document.uniqueID resolves to HTMLImageElement.
      const clobberHtml = `<!doctype html><html><body>
        <img name="uniqueID" src="x.png">
        <div id="out"></div>
        <script>
          if (document.uniqueID) {
            document.getElementById('out').innerHTML = location.hash.slice(1);
          }
        </script>
      </body></html>`;
      const clobberTrace = await api.analyze(clobberHtml, { z3: false });
      assertEqual(clobberTrace.partial, false, 'Document named <img> clobber case must finish FULL');
      assert(clobberTrace.taintFlows.length >= 1,
        'document.uniqueID MUST remain reachable when <img name="uniqueID"> exists');
    },
  },
  {
    name: 'Node/Element read-only IDL props, SVG className soundness, getElementsByName narrowing, and WebIDL brand check',
    async fn() {
      // 1. HTML without <svg>/<form>: Node.className is string, getElementsByName narrows
      //    <iframe name="frm"> to HTMLIFrameElement, and Element.prototype.matches.call(document) throws TypeError.
      const html = `<!doctype html><html><body>
        <iframe name="frm"></iframe>
        <div id="box" class="card"></div>
        <div id="out"></div>
        <script>
          var raw = location.hash.slice(1);
          var frms = document.getElementsByName('frm');
          frms[0].srcdoc = raw;

          var n = document.getElementById('box');
          var t = n.type;
          if (typeof n.className === 'object') {
            document.getElementById('out').innerHTML = raw;
          }

          var caughtBrandError = false;
          try {
            Element.prototype.matches.call(document, 'div');
            document.getElementById('out').innerHTML = raw;
          } catch (e) {
            if (e instanceof TypeError) caughtBrandError = true;
          }
          if (caughtBrandError) {
            document.getElementById('out').innerHTML = raw;
          }
        </script>
      </body></html>`;
      const trace = await api.analyze(html, { z3: false });
      assertEqual(trace.partial, false, 'WebIDL Node/Element case must finish FULL');
      const srcdocFlows = trace.taintFlows.filter(f => f.sink && f.sink.prop === 'srcdoc');
      const innerHtmlFlows = trace.taintFlows.filter(f => f.sink && f.sink.prop === 'innerHTML');
      assert(srcdocFlows.length >= 1,
        'getElementsByName("frm")[0] must narrow to HTMLIFrameElement and flag srcdoc');
      assertEqual(innerHtmlFlows.length, 1,
        'only the catch-guarded innerHTML sink (not typeof className===object or post-throw line) must fire; got ' +
        innerHtmlFlows.length);

      // 2. Soundness: with <svg>, element.className may be SVGAnimatedString (typeof === 'object').
      const svgHtml = `<!doctype html><html><body>
        <svg class="icon"></svg>
        <div id="out"></div>
        <script>
          var el = document.querySelector('svg');
          if (typeof el.className === 'object') {
            document.getElementById('out').innerHTML = location.hash.slice(1);
          }
        </script>
      </body></html>`;
      const svgTrace = await api.analyze(svgHtml, { z3: false });
      assertEqual(svgTrace.partial, false, 'SVG className soundness case must finish FULL');
      assert(svgTrace.taintFlows.length >= 1,
        'SVGElement.className MUST allow typeof === "object" (SVGAnimatedString)');
    },
  },
  {
    name: 'Detached cel: children, disjunct cloneNode, and isGuaranteedNoThrowTypeDbCall try/catch precision',
    async fn() {
      const html = `<!doctype html><html><body>
        <div id="out"></div>
        <div id="out2"></div>
        <div id="out3"></div>
        <script>
          var raw = location.hash.slice(1);

          // 1. Detached cel: childNodes/children reflect appended child.
          var host = document.createElement('div');
          var kid = document.createElement('span');
          kid.className = 'leaf';
          host.appendChild(kid);
          if (host.children.length === 0) {
            document.getElementById('out').innerHTML = raw;
          }

          // 2. cloneNode on V.DISJUNCT preserves both branches' properties soundly.
          var a = document.createElement('div');
          a.className = 'alpha';
          var b = document.createElement('div');
          b.className = 'beta';
          var picked = window.flag ? a : b;
          var copy = picked.cloneNode(true);
          if (copy.className === 'beta') {
            document.getElementById('out2').innerHTML = raw;
          }

          // 3. Guaranteed no-throw TypeDB call does NOT spuriously enter catch.
          try {
            var got = document.getElementById('out');
            var attr = host.getAttribute('id');
          } catch (e) {
            document.getElementById('out').innerHTML = raw;
          }

          // 4. Potentially throwing TypeDB call (invalid selector) DOES enter catch.
          try {
            document.querySelector(raw);
          } catch (e) {
            document.getElementById('out3').innerHTML = raw;
          }
        </script>
      </body></html>`;
      const trace = await api.analyze(html, { z3: false });
      assertEqual(trace.partial, false, 'detached cel / cloneNode / no-throw case must finish FULL');
      const sinks = trace.taintFlows.map(f => f.sink && f.sink.loc && f.sink.loc.line).sort((x, y) => x - y);
      assertEqual(trace.taintFlows.length, 2,
        'only disjunct cloneNode (out2) and throwing querySelector catch (out3) must fire; got lines ' +
        JSON.stringify(sinks));
    },
  },
  {
    name: 'Depth-2 nested exact-loop ai: keys, widened-array proto non-smearing, KEY_LIST dynTailKeys, and dom:__attrsDirty summary soundness',
    async fn() {
      // 1. Nested exact loops allocating per-iteration closures must not collide across outer iterations.
      const nestedCode = `
        function makeChecks(items) {
          var out = [];
          for (var i = 0; i < items.length; i++) {
            var parts = items[i];
            var fns = [];
            var j = parts.length;
            while (j--) {
              (function (val) {
                fns.push(function (x) { return x === val; });
              })(parts[j]);
            }
            out.push(fns);
          }
          return out;
        }
        var checks = makeChecks([['a', 'b'], ['c', 'd']]);
        var raw = location.hash.slice(1);
        if (checks[0][0]('c')) {
          document.getElementById('safe').innerHTML = raw;
        }
        if (checks[1][0]('d')) {
          document.getElementById('hit').innerHTML = raw;
        }
      `;
      const nestedTrace = await api.analyze({ 'nested.js': nestedCode }, { z3: false });
      assertEqual(nestedTrace.partial, false, 'nested exact-loop ai: test must finish FULL');
      assertEqual(nestedTrace.taintFlows.length, 1,
        'outer iteration 0 closures must not collide with outer iteration 1 closures; got ' +
        nestedTrace.taintFlows.length);

      // 2. Widened array prototype method access + KEY_LIST widening (dynTailKeys + variantKey).
      const wideCode = `
        var arr = ['first'];
        var obj = { a: 1, b: 2 };
        var raw = location.hash.slice(1);
        for (var i = 0; i < window.n; i++) {
          arr.push(raw);
          obj['k' + i] = i;
        }
        var copy = arr.slice(0, 1);
        var keys = Object.keys(obj);
        if (typeof arr.slice !== 'function') {
          document.getElementById('dead').innerHTML = raw;
        }
        if (keys.length >= 2) {
          document.getElementById('live').innerHTML = arr[1];
        }
      `;
      const wideTrace = await api.analyze({ 'wide.js': wideCode }, { z3: false });
      assertEqual(wideTrace.partial, false, 'widened array + KEY_LIST test must finish FULL');
      assertEqual(wideTrace.taintFlows.length, 1,
        'widened array.slice stays a function (no element smearing) and KEY_LIST widening succeeds cleanly; got ' +
        wideTrace.taintFlows.length);

      // 3. Monotonic dom:__attrsDirty summary elision soundness:
      //    `markBox(el)` runs FIRST when `docClass:box` is ALREADY dirty (so preVal === postVal === true),
      //    and SECOND on a clean branch where `docClass:box` was absent. Replaying the cached summary
      //    on the clean branch MUST still dirty `docClass:box` so `querySelectorAll('.box')` is NOT refuted.
      const dirtySummaryHtml = `<!doctype html><html><body>
        <div id="host"></div>
        <div id="out"></div>
        <script>
          function markBox(el) {
            el.className = 'box';
          }
          var host = document.getElementById('host');
          if (window.branchA) {
            host.className = 'box';
            markBox(host);
          } else {
            markBox(host);
            if (document.querySelectorAll('.box').length > 0) {
              document.getElementById('out').innerHTML = location.hash.slice(1);
            }
          }
        </script>
      </body></html>`;
      const dirtySummaryTrace = await api.analyze(dirtySummaryHtml, { z3: false });
      assertEqual(dirtySummaryTrace.partial, false, 'dom:__attrsDirty summary soundness test must finish FULL');
      assert(dirtySummaryTrace.taintFlows.length >= 1,
        'cached markBox summary recorded when docClass:box was already true MUST still dirty docClass:box on a clean branch');
    },
  },
];

module.exports = { tests };
