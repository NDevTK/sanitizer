// Behavioral and soundness tests for DOM observation gating:
// - Pure read-only DOM/CSSOM queries and non-DOM EventTarget global writes are
//   excluded from trace.domMutations (preventing spurious sideOutput cache disables).
// - Real DOM mutations, EventTarget listener registrations, and window.on*
//   handlers remain soundly tracked across repeated summary-cached calls.

'use strict';

const { analyze } = require('../src/index.js');
const cspDerive = require('../consumers/csp-derive.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Read-only DOM/CSSOM queries and window globals do not pollute trace.domMutations while real mutations and CSP stay sound',
    async fn() {
      const tr = await analyze({
        'index.html': `<!doctype html><html><body><div id="box"></div><script>
          window.myGlobal = 42;
          var el = document.getElementById("box");
          function measure(node) {
            var r = node.getBoundingClientRect();
            var cs = window.getComputedStyle(node);
            var ok = document.contains(node) && node.matches("div") && !node.hasAttribute("data-x");
            return ok ? r.width + cs.getPropertyValue("display").length : 0;
          }
          var a = measure(el);
          var b = measure(el);
          el.textContent = "hello " + (a + b);
          window.addEventListener("message", function(e) {
            if (e.data === "go") document.getElementById("box").innerHTML = location.hash;
          });
        </script></body></html>`,
      }, { closedWorld: true, z3: false });

      const kinds = new Set(tr.domMutations.map(m => m.kind));
      for (const ro of ['getBoundingClientRect', 'getComputedStyle', 'getPropertyValue', 'contains', 'matches', 'hasAttribute', 'getElementById', 'myGlobal']) {
        assert(!kinds.has(ro), 'read-only/window op `' + ro + '` must not appear in trace.domMutations');
      }
      assert(kinds.has('textContent'), 'real textContent mutation must remain in trace.domMutations');
      assert(kinds.has('addEventListener'), 'window.addEventListener must remain in trace.domMutations');
      assert(tr.taintFlows.length >= 1, 'window.addEventListener callback must still run soundly');

      // Soundness: window.onload handler still executes and repeated script.src helper preserves ALL CSP origins.
      const cspCode = `
        function loadScript(u) {
          var s = document.createElement('script');
          s.src = u;
          document.head.appendChild(s);
        }
        loadScript('https://cdn1.example/a.js');
        loadScript('https://cdn2.example/b.js');
        window.onload = function() {
          document.body.innerHTML = location.hash;
        };
      `;
      const policy = await cspDerive.derive(cspCode);
      assert(policy['script-src'].includes('https://cdn1.example') &&
        policy['script-src'].includes('https://cdn2.example'),
        'repeated script.src helper must preserve both CSP origins: ' + JSON.stringify(policy['script-src']));
      const trOnload = await analyze(cspCode, { z3: false });
      assert(trOnload.taintFlows.some(f => f.sink && f.sink.prop === 'innerHTML'),
        'window.onload event handler registration must remain sound');
    },
  },
];

module.exports = { tests };
