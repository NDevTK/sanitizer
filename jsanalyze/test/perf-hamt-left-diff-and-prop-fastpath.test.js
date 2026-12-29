// Behavioral tests for Wave 8W-d:
//   - asymmetric HAMT `trieForEachLeftDiff` equivalence & O(1) right-subtree skipping
//   - `liveStateSubsumes`, `widenStates`, `joinHeaps`, `stateLeq`, and `mergeDeadRegs`
//   - `propLookupForVariant` O(1) definite own-field fast path edge cases
//   - `recordCallSite` `BOUND_METHOD` metadata cache soundness (including dynamic return types)
'use strict';

const api = require('../src/index.js');
const D = require('../src/domain.js');
const HAMT = require('../src/domain/hamt.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'trieForEachLeftDiff matches filtered trieForEachDiff across branches, leaves, subsets, and early stop',
    fn() {
      let ovA = HAMT.overlayEmpty();
      let ovB = HAMT.overlayEmpty();
      for (let i = 0; i < 60; i++) {
        const k = 'shared_' + i;
        const v = D.concrete(i, 'number');
        ovA = HAMT.overlaySet(ovA, k, v);
        ovB = HAMT.overlaySet(ovB, k, i % 7 === 0 ? D.concrete(i + 1000, 'number') : v);
      }
      for (let i = 0; i < 25; i++) {
        ovA = HAMT.overlaySet(ovA, 'onlyA_' + i, D.concrete('a' + i, 'string'));
      }
      for (let i = 0; i < 120; i++) {
        ovB = HAMT.overlaySet(ovB, 'onlyB_' + i, D.concrete('b' + i, 'string'));
      }
      const tA = HAMT.overlayToTrie(ovA);
      const tB = HAMT.overlayToTrie(ovB);

      const expected = new Map();
      HAMT.trieForEachDiff(tA, tB, (k, va, vb) => {
        if (va !== undefined && va !== vb) expected.set(k, [va, vb]);
        return true;
      });
      const actual = new Map();
      const finished = HAMT.trieForEachLeftDiff(tA, tB, (k, va, vb) => {
        assert(va !== undefined, 'trieForEachLeftDiff must never visit keys absent from rootA: ' + k);
        assert(!k.startsWith('onlyB_'), 'trieForEachLeftDiff must never visit rootB-only key: ' + k);
        actual.set(k, [va, vb]);
        return true;
      });
      assert(finished === true, 'full traversal must return true');
      assertEqual(actual.size, expected.size, 'left-diff key count must match filtered full-diff');
      for (const [k, [eva, evb]] of expected) {
        assert(actual.has(k), 'missing left-diff key: ' + k);
        const [ava, avb] = actual.get(k);
        assert(ava === eva && avb === evb, 'value mismatch for key: ' + k);
      }

      // Single-leaf rootA vs large branch rootB (both hit and miss).
      const leafHit = HAMT.overlayToTrie(HAMT.overlaySet(HAMT.overlayEmpty(), 'shared_0', D.concrete(0, 'number')));
      const hitSeen = [];
      HAMT.trieForEachLeftDiff(leafHit, tB, (k, va, vb) => { hitSeen.push([k, va.value, vb && vb.value]); return true; });
      assertEqual(hitSeen.length, 1, 'single-leaf vs branch must find differing entry');
      assertEqual(hitSeen[0][0], 'shared_0');
      assertEqual(hitSeen[0][2], 1000);

      const leafSame = HAMT.overlayToTrie(HAMT.overlaySet(HAMT.overlayEmpty(), 'shared_1', HAMT.trieGet(tB, 'shared_1')));
      const sameSeen = [];
      HAMT.trieForEachLeftDiff(leafSame, tB, (k) => { sameSeen.push(k); return true; });
      assertEqual(sameSeen.length, 0, 'identical single-leaf vs branch must visit zero keys');

      // Large branch rootA vs single-leaf rootB.
      const revExpected = new Map();
      HAMT.trieForEachDiff(tA, leafHit, (k, va, vb) => {
        if (va !== undefined && va !== vb) revExpected.set(k, [va, vb]);
        return true;
      });
      const revActual = new Map();
      HAMT.trieForEachLeftDiff(tA, leafHit, (k, va, vb) => { revActual.set(k, [va, vb]); return true; });
      assertEqual(revActual.size, revExpected.size, 'branch vs single-leaf key count must match');

      // Early stop must return false immediately.
      let stopCount = 0;
      const stopped = HAMT.trieForEachLeftDiff(tA, tB, () => { stopCount++; return false; });
      assert(stopped === false && stopCount === 1, 'visitor returning false must stop immediately');
    },
  },
  {
    name: 'liveStateSubsumes, widenStates, stateLeq, and mergeDeadRegs stay exact with asymmetric heaps/regs',
    fn() {
      let sSmall = D.createState();
      let sBig = D.createState();
      const live = new Set();
      for (let i = 0; i < 20; i++) {
        const r = '%r' + i;
        live.add(r);
        sSmall = D.setReg(sSmall, r, D.concrete(i, 'number'));
        sBig = D.setReg(sBig, r, D.interval(0, 100, undefined, undefined, true));
      }
      for (let i = 20; i < 50; i++) {
        sBig = D.setReg(sBig, '%r' + i, D.concrete(i, 'number'));
      }
      assert(D.liveStateSubsumes(sBig, sSmall, live, null, false, true, true), 'sBig must subsume sSmall');
      assert(D.stateLeq(sSmall, sBig), 'stateLeq(sSmall, sBig) must hold');
      assert(!D.stateLeq(sBig, sSmall), 'stateLeq(sBig, sSmall) must be false');

      const widened = D.widenStates(sBig, sSmall, { liveRegs: live });
      assert(widened.regs === sBig.regs, 'widenStates(sBig, sSmall) must preserve sBig.regs by identity');

      // mergeDeadRegs merges incoming-only dead registers without touching live registers.
      let sInc = D.setReg(sSmall, '%deadNew', D.concrete('hello', 'string'));
      const dm = D.mergeDeadRegs(sBig, sInc, live, null);
      assert(dm.changed === true, 'mergeDeadRegs must report changed for new dead reg');
      assertEqual(D.overlayGet(dm.regs, '%deadNew').value, 'hello');
      const dmAgain = D.mergeDeadRegs(D.deriveState(sBig, { regs: dm.regs }), sInc, live, null);
      assert(dmAgain.changed === false, 'repeated mergeDeadRegs must be a no-op');
    },
  },
  {
    name: 'propLookupForVariant own-field fast path respects maybeAbsentFields, __proto__, class prototypes, and TypedArray buffers',
    async fn() {
      const code = `
        // 1. Definite plain own field shadows Object.prototype
        var o = { toString: location.hash, ok: 'safe' };
        document.getElementById('a').innerHTML = o.toString;
        document.getElementById('b').innerHTML = o.ok;

        // 2. maybeAbsentFields must still consult prototype fallback
        var proto = { fallback: location.hash };
        var child = Object.create(proto);
        if (Math.random() > 0.5) {
          child.fallback = 'safe';
        }
        document.getElementById('c').innerHTML = child.fallback;

        // 3. __proto__ without own property still resolves prototype
        var p2 = { x: location.hash };
        var c2 = Object.create(p2);
        document.getElementById('d').innerHTML = c2.__proto__.x;

        // 4. Class prototype method added after declaration
        class Box {}
        Box.prototype.render = function () { return location.hash; };
        var bx = new Box();
        document.getElementById('e').innerHTML = bx.render();
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB });
      const flows = trace.taintFlows || [];
      assertEqual(flows.length, 4, 'expected exactly 4 flows (o.toString, child.fallback, c2.__proto__.x, bx.render()), got ' + flows.length);
    },
  },
  {
    name: 'recordCallSite BOUND_METHOD cache preserves dynamic return types and repeated builtin calls',
    async fn() {
      const code = `
        var s = document.createElement('script');
        s.src = location.hash;
        var d = document.createElement('div');
        d.textContent = location.hash;
        var arr = ['a', 'b'];
        for (var i = 0; i < 3; i++) {
          arr.push('x');
          /a/.test('abc');
        }
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB });
      const flows = trace.taintFlows || [];
      assertEqual(flows.length, 1, 'script.src must flow while div.textContent must not');
      const createCalls = (trace.calls || []).filter(c => c.callee && c.callee.methodName === 'createElement');
      assert(createCalls.length >= 2, 'both createElement calls must be recorded');
      const rtSet = new Set(createCalls.map(c => c.resolved && c.resolved.returnType));
      assert(rtSet.has('HTMLScriptElement') && rtSet.has('HTMLElement'),
        'dynamic returnType for createElement must not be conflated by BOUND_METHOD cache: ' + JSON.stringify([...rtSet]));
    },
  },
];

module.exports = { tests };
