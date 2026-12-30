// array-exact-compare-sort.test.js — ECMA-262 §23.1.3.30 / §23.1.3.34 exact
// stable merge sort for Array.prototype.sort(comparefn) & toSorted(comparefn),
// plus soundness controls for impure, non-concrete, and throwing comparators.

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Array.prototype.sort(cmp) preserves exact element order and stability on object arrays',
    async fn() {
      const code = `
        var h = location.hash.slice(1);
        var items = [
          { name: 'second-a', order: 200, val: 'safe-a' },
          { name: 'first',    order: 100, val: h },
          { name: 'second-b', order: 200, val: 'safe-b' },
          { name: 'third',    order: 300, val: 'safe-c' },
        ];
        items.sort(function (a, b) { return a.order - b.order; });
        // Stability: second-a stays before second-b; only index 0 holds tainted h.
        document.getElementById('s1').innerHTML = items[1].val;
        document.getElementById('s2').innerHTML = items[2].val;
        document.getElementById('s3').innerHTML = items[3].val;
        if (items[1].name !== 'second-a' || items[2].name !== 'second-b') {
          document.getElementById('bad').innerHTML = h;
        }
        var idx = items.findIndex(function (m) { return m.name === 'second-b'; });
        if (idx !== 2) {
          document.getElementById('bad2').innerHTML = h;
        }
        // Index 0 genuinely holds h -> exactly 1 flow.
        document.getElementById('vuln').innerHTML = items[0].val;
      `;
      const trace = await api.analyze({ 'sort.js': code }, { z3: false });
      assertEqual(trace.partial, false, 'exact sort must finish FULL');
      assertEqual(trace.taintFlows.length, 1,
        'exact stable sort must isolate taint strictly at index 0 and prove stability/findIndex; got ' +
        trace.taintFlows.length);
    },
  },
  {
    name: 'Array.prototype.toSorted(cmp) leaves original intact and sorts undefined/holes to the end',
    async fn() {
      const code = `
        var h = location.hash.slice(1);
        var orig = [undefined, { o: 2, v: 'safe' }, , { o: 1, v: h }];
        var sorted = orig.toSorted(function (a, b) { return a.o - b.o; });
        // Original index 1 is still 'safe'; sorted[1] is 'safe'; sorted[2] & sorted[3] are undefined.
        document.getElementById('a').innerHTML = orig[1].v;
        document.getElementById('b').innerHTML = sorted[1].v;
        if (sorted[2] !== undefined || sorted[3] !== undefined || !(2 in sorted) || !(3 in sorted)) {
          document.getElementById('bad').innerHTML = h;
        }
        // sorted[0].v is tainted h -> 1 flow.
        document.getElementById('vuln').innerHTML = sorted[0].v;
      `;
      const trace = await api.analyze({ 'tosorted.js': code }, { z3: false });
      assertEqual(trace.partial, false, 'toSorted must finish FULL');
      assertEqual(trace.taintFlows.length, 1,
        'toSorted must preserve original array, convert holes to undefined at end, and isolate taint at index 0; got ' +
        trace.taintFlows.length);
    },
  },
  {
    name: 'Soundness controls: impure, non-concrete, and throwing comparators fall back cleanly',
    async fn() {
      // 1. Impure comparator mutating closure state -> must preserve side effect & taint!
      const impureCode = `
        var h = location.hash.slice(1);
        var leaked = '';
        var arr = [{ o: 2, v: 'ok' }, { o: 1, v: h }];
        arr.sort(function (a, b) { leaked = a.v; return a.o - b.o; });
        document.getElementById('out').innerHTML = leaked;
      `;
      const tImp = await api.analyze({ 'impure.js': impureCode }, { z3: false });
      assert(tImp.taintFlows.length >= 1, 'impure comparator side-effect taint must be preserved');

      // 2. Non-concrete comparator -> must fall back soundly so arr[0] may be either element!
      const dynCode = `
        var h = location.hash.slice(1);
        var arr = [{ o: 1, v: 'ok' }, { o: 2, v: h }];
        arr.sort(function (a, b) { return window.rev ? (b.o - a.o) : (a.o - b.o); });
        document.getElementById('out').innerHTML = arr[0].v;
      `;
      const tDyn = await api.analyze({ 'dyn.js': dynCode }, { z3: false });
      assert(tDyn.taintFlows.length >= 1, 'non-concrete comparator must fall back soundly and report taint at arr[0]');

      // 3. Throwing comparator -> catch handler must remain reachable!
      const throwCode = `
        var h = location.hash.slice(1);
        var arr = [{ o: 2 }, { o: 1 }];
        try {
          arr.sort(function (a, b) { if (a.o > 1) throw new Error('boom'); return a.o - b.o; });
        } catch (e) {
          document.getElementById('out').innerHTML = h;
        }
      `;
      const tThrow = await api.analyze({ 'throw.js': throwCode }, { z3: false });
      assert(tThrow.taintFlows.length >= 1, 'throwing comparator must keep catch block reachable');
    },
  },
];

module.exports = { tests };
