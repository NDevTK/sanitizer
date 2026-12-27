// multi-unit-sjf-and-perf.test.js — focused behavioral tests for Wave 7A:
//   * Multi-unit SJF budget rollover (smaller units run first and roll unused
//     budget into larger units while merging into trace in deterministic
//     original unit order with sequential flow ids)
//   * Direct single-pass static parameter reachability (`computeStaticUsedParams`
//     for guarded unused params, hoisted closure captures, PHI-carried params,
//     and >30-parameter functions)
//   * Bijective `valId` canonicalization & identity-map fast path preserving
//     must-equality and WeakMap/Map identity across nested calls
//   * HTML O(log L) line indexing and single-pass cached module syntax scanning

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'multi-unit SJF budget rollover merges flows in deterministic original unit order and rolls unused budget to larger unit',
    async fn() {
      // Unit 0 (`a_big.js`) is much larger in bytes than Unit 1 (`b_small.js`)
      // and needs >60% of a tight step budget, while Unit 1 finishes in a few
      // steps. With SJF rollover, Unit 1 runs first and rolls nearly the entire
      // step budget into Unit 0, AND merged `taintFlows` preserve original
      // declaration order (`a_big.js` flow id 1, `b_small.js` flow id 2).
      const padding = '// ' + 'x'.repeat(2400) + '\n';
      const bigBody = padding + `
        let s = location.hash;
        for (let i = 0; i < 6; i++) {
          s = s + '';
        }
        document.body.innerHTML = s;
      `;
      const smallBody = `
        document.getElementById('out').innerHTML = location.search;
      `;
      const input = {
        'a_big.js': bigBody,
        'b_small.js': smallBody,
      };
      const trUnbudgeted = await api.analyze(input, { z3: false, budget: null });
      const trBudgeted = await api.analyze(input, { z3: false, budget: { worklistSteps: 2000 } });
      assertEqual(trBudgeted.partial, false, 'SJF rollover must finish both units without partial');
      assertEqual(trBudgeted.taintFlows.length, 2, 'must detect both flows across both units');
      assertEqual(trBudgeted.taintFlows[0].id, 1, 'first merged flow id must be 1');
      assertEqual(trBudgeted.taintFlows[1].id, 2, 'second merged flow id must be 2');
      assertEqual(
        trBudgeted.taintFlows[0].sink.location.file,
        trUnbudgeted.taintFlows[0].sink.location.file,
        'SJF-scheduled merge must preserve original unit order for flow 0'
      );
      assertEqual(
        trBudgeted.taintFlows[1].sink.location.file,
        trUnbudgeted.taintFlows[1].sink.location.file,
        'SJF-scheduled merge must preserve original unit order for flow 1'
      );
      assertEqual(trBudgeted.taintFlows[0].sink.location.file, 'a_big.js', 'unit 0 flow must come first');
      assertEqual(trBudgeted.taintFlows[1].sink.location.file, 'b_small.js', 'unit 1 flow must come second');
    },
  },
  {
    name: 'direct static parameter reachability handles guarded params, hoisted captures, PHIs, and >30 params soundly',
    async fn() {
      const code = `
        // 1. Guarded unused param when flag is false, used when flag is true.
        function maybeSink(flag, payload) {
          if (flag) {
            document.body.innerHTML = payload;
          }
          return 1;
        }
        maybeSink(false, location.hash);

        // 2. Hoisted inner closure capturing a formal parameter.
        function withHoistedCap(x) {
          return readCap();
          function readCap() { return x; }
        }
        const fromCap = withHoistedCap(location.search);

        // 3. Parameter flowing solely through a PHI.
        function phiParam(c, a, b) {
          const v = c ? a : b;
          return v;
        }
        const fromPhi = phiParam(Math.random() > 0.5, fromCap, 'safe');

        // 4. Function with >30 parameters (non-bitmask fallback path).
        function manyParams(
          p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,
          p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,
          p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,
          p30,p31,p32
        ) {
          if (p0) return p32;
          return 'ok';
        }
        const fromManySafe = manyParams(
          false,0,0,0,0,0,0,0,0,0,
          0,0,0,0,0,0,0,0,0,0,
          0,0,0,0,0,0,0,0,0,0,
          0,0,fromPhi
        );
        document.getElementById('safe').innerHTML = fromManySafe;
        const fromManyVuln = manyParams(
          true,0,0,0,0,0,0,0,0,0,
          0,0,0,0,0,0,0,0,0,0,
          0,0,0,0,0,0,0,0,0,0,
          0,0,fromPhi
        );
        document.getElementById('vuln').innerHTML = fromManyVuln;
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'analysis must complete without partial');
      assertEqual(tr.taintFlows.length, 1, 'only the true-guarded >30-param sink should report a flow: ' + JSON.stringify(tr.taintFlows.map(f => f.sink)));
    },
  },
  {
    name: 'bijective valId remapping and identity-map skip preserve WeakMap identity across nested calls',
    async fn() {
      const code = `
        const store = new WeakMap();
        function innerCheck(el, other) {
          if (el === other) {
            return store.get(el);
          }
          return 'safe';
        }
        function midPass(el) {
          return innerCheck(el, el);
        }
        function outer(el) {
          store.set(el, location.hash);
          return midPass(el);
        }
        const node = document.querySelector(Math.random() > 0.5 ? 'a' : 'div');
        document.body.innerHTML = outer(node);
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'analysis must complete without partial');
      assert(tr.taintFlows.length >= 1, 'WeakMap lookup with disjunct DOM valId across nested calls must preserve flow');
    },
  },
  {
    name: 'HTML O(log L) line indexing and single-pass module scan preserve exact inline script line numbers and ESM graph',
    async fn() {
      const fillers = Array.from({ length: 40 }, (_, i) => '<div id="d' + i + '">row ' + i + '</div>').join('\n');
      const html = '<!doctype html>\n<html>\n<body>\n' +
        fillers + '\n' +
        '<script type="module">\n' +
        'import { render } from "./render.js";\n' +
        'render(location.hash);\n' +
        '</script>\n' +
        '</body>\n</html>\n';
      const files = {
        'index.html': html,
        'render.js': 'import { sink } from "./sink.js";\nexport function render(v) { sink(v); }\n',
        'sink.js': 'export function sink(x) { document.body.innerHTML = x; }\n',
      };
      const tr = await api.analyze(files, { z3: false });
      assertEqual(tr.partial, false, 'multi-file HTML + ESM must finish without partial');
      assertEqual(tr.taintFlows.length, 1, 'must link index.html -> render.js -> sink.js');
      const srcLoc = tr.taintFlows[0].source[0].location;
      assertEqual(srcLoc.file, 'index.html', 'inline source must remap to index.html');
      // Line 1: doctype, 2: html, 3: body, 4..43: 40 divs, 44: <script>, 45: import, 46: render(location.hash)
      assertEqual(srcLoc.line, 46, 'O(log L) HTML line index must preserve exact inline script line number');
    },
  },
  {
    name: 'per-block lastUse liveness preserves live recency slots and drops shadowed liveBindings cleanly',
    async fn() {
      // Exercises `getBlockLiveAfterIndex` with chained reassignments creating
      // nested `liveBindings` prototypes in a single basic block:
      // - `first` stays live across the second allocation so fresh copy slots
      //   stay distinct (no cross-contamination between `safeCopy` and `taintCopy`).
      // - `shadowed` is overwritten before any later read/closure capture so
      //   shadowed ancestor `liveBindings` never bleed taint into the final value.
      const code = `
        function makeCopy(v) { return { val: v }; }
        let x = location.hash;
        x = 'safe-1';
        x = 'safe-2';
        x = 'safe-3';
        const readShadowed = () => x;
        const a = makeCopy('clean');
        const b = makeCopy(location.search);
        const keepA = () => a.val;
        document.getElementById('safe1').innerHTML = readShadowed();
        document.getElementById('safe2').innerHTML = keepA();
        document.getElementById('vuln').innerHTML = b.val;
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'analysis must complete without partial');
      assertEqual(tr.taintFlows.length, 1, 'only b.val must flow to innerHTML: ' + JSON.stringify(tr.taintFlows.map(f => f.sink)));
    },
  },
  {
    name: 'dead-cell GC and env-escape diff preserve fresh cells attached to large pre-existing objects (1-hop and >16-hop diffs)',
    async fn() {
      // Builds a large pre-existing object (30 fields) and mutates it in two callees:
      // 1) `attachSingle` writes 1 field (hits the O(1) `getCellFieldParent` 1-hop path)
      //    with a freshly allocated `{ payload }` cell plus an escaping closure.
      // 2) `attachMany` writes 20 fields (exceeds the 16-hop chain fast path and exercises
      //    the full compartment diff fallback) attaching another freshly allocated cell.
      // Both freshly allocated cells must survive dead-cell GC and carry taint back.
      const initFields = Array.from({ length: 30 }, (_, i) => 'f' + i + ': "init' + i + '"').join(', ');
      const manyWrites = Array.from({ length: 20 }, (_, i) => 'host.m' + i + ' = ' + i + ';').join('\n          ');
      const code = `
        const host = { ${initFields} };
        function attachSingle(h, v) {
          const deadTmp = { unused: v };
          const liveBox = { payload: v };
          const secret = v;
          h.singleBox = liveBox;
          h.getter = () => secret;
          return deadTmp.unused ? 'ok' : 'ok';
        }
        function attachMany(h, v) {
          const liveBox2 = { payload: v };
          ${manyWrites}
          h.manyBox = liveBox2;
          return 'ok';
        }
        attachSingle(host, location.hash);
        attachMany(host, location.search);
        document.getElementById('s1').innerHTML = host.singleBox.payload;
        document.getElementById('s2').innerHTML = host.getter();
        document.getElementById('s3').innerHTML = host.manyBox.payload;
        document.getElementById('clean').innerHTML = host.f0;
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'analysis must complete without partial');
      assertEqual(tr.taintFlows.length, 3, 'all 3 attached fresh cells/closures must survive GC while host.f0 stays clean');
    },
  },
  {
    name: 'trace reachability, functions, and taintSites are deeply frozen and remap inline HTML scripts cleanly',
    async fn() {
      const html = '<!doctype html><html><body><script>\n' +
        'function emit(v) { document.body.innerHTML = v; }\n' +
        'emit(location.hash);\n' +
        '</script></body></html>';
      const tr = await api.analyze({ 'page.html': html }, { z3: false });
      assertEqual(tr.partial, false, 'HTML analysis must complete without partial');
      assert(tr.reachability.size > 0, 'trace.reachability must be populated');
      for (const [loc, status] of tr.reachability) {
        assert(Object.isFrozen(loc), 'every reachability location key must be frozen');
        assertEqual(loc.file, 'page.html', 'inline reachability location must remap to page.html');
        assert(status === 'reachable' || status === 'unreachable', 'valid reachability status');
      }
      const fnIds = Object.keys(tr.functions);
      assert(fnIds.length > 0, 'trace.functions must be populated');
      for (const id of fnIds) {
        const entry = tr.functions[id];
        assert(Object.isFrozen(entry), 'every trace.functions entry must be frozen');
        if (entry.location) assert(Object.isFrozen(entry.location), 'function location must be frozen');
      }
      assert(tr.taintSites.length > 0, 'trace.taintSites must be populated');
      for (const site of tr.taintSites) {
        assert(Object.isFrozen(site), 'every taintSite entry must be frozen');
        assert(Object.isFrozen(site.labels), 'every taintSite.labels array must be frozen');
        assert(Object.isFrozen(site.location), 'every taintSite.location must be frozen');
      }
    },
  },
];

module.exports = { tests };
