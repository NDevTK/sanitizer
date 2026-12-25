'use strict';

const { AssumptionTracker, REASONS, SEVERITIES } = require('../src/assumptions.js');
const { assert, assertEqual, assertThrows } = require('./run.js');

const tests = [
  {
    name: 'raise: assigns stable id and defaults severity',
    fn: () => {
      const t = new AssumptionTracker();
      const a = t.raise(REASONS.NETWORK, 'fetch call', { file: 'a.js', line: 1, col: 0, pos: 0 });
      assertEqual(a.id, 1);
      assertEqual(a.reason, 'network');
      assertEqual(a.severity, 'precision');
      const b = t.raise(REASONS.UNIMPLEMENTED, 'for-of', { file: 'a.js', line: 2, col: 0, pos: 10 });
      assertEqual(b.id, 2);
      assertEqual(b.severity, 'soundness');
    },
  },
  {
    name: 'raise: rejects unknown reason',
    fn: () => {
      const t = new AssumptionTracker();
      assertThrows(() => t.raise('made-up', 'x', { file: 'a.js', line: 1, col: 0, pos: 0 }));
    },
  },
  {
    name: 'raise: rejects empty details',
    fn: () => {
      const t = new AssumptionTracker();
      assertThrows(() => t.raise(REASONS.NETWORK, '', { file: 'a.js', line: 1, col: 0, pos: 0 }));
    },
  },
  {
    name: 'raise: requires location',
    fn: () => {
      const t = new AssumptionTracker();
      assertThrows(() => t.raise(REASONS.NETWORK, 'x', null));
    },
  },
  {
    name: 'raise: chain is preserved',
    fn: () => {
      const t = new AssumptionTracker();
      const a = t.raise(REASONS.NETWORK, 'first', { file: 'a.js', line: 1, col: 0, pos: 0 });
      const b = t.raise(REASONS.OPAQUE_CALL, 'second', { file: 'a.js', line: 2, col: 0, pos: 10 }, { chain: [a.id] });
      assertEqual(b.chain.length, 1);
      assertEqual(b.chain[0], a.id);
    },
  },
  {
    name: 'snapshot: returns frozen array',
    fn: () => {
      const t = new AssumptionTracker();
      t.raise(REASONS.NETWORK, 'x', { file: 'a.js', line: 1, col: 0, pos: 0 });
      const snap = t.snapshot();
      assertEqual(snap.length, 1);
      assert(Object.isFrozen(snap), 'snapshot should be frozen');
    },
  },
  {
    name: 'stats: counts by reason',
    fn: () => {
      const t = new AssumptionTracker();
      t.raise(REASONS.NETWORK, 'a', { file: 'a.js', line: 1, col: 0, pos: 0 });
      t.raise(REASONS.NETWORK, 'b', { file: 'a.js', line: 2, col: 0, pos: 1 });
      t.raise(REASONS.UNIMPLEMENTED, 'c', { file: 'a.js', line: 3, col: 0, pos: 2 });
      const stats = t.stats();
      assertEqual(stats['network'], 2);
      assertEqual(stats['unimplemented'], 1);
    },
  },
  {
    name: 'filter: custom predicate',
    fn: () => {
      const t = new AssumptionTracker();
      t.raise(REASONS.NETWORK, 'a', { file: 'a.js', line: 1, col: 0, pos: 0 });
      t.raise(REASONS.UNIMPLEMENTED, 'b', { file: 'b.js', line: 2, col: 0, pos: 1 });
      const net = t.filter(a => a.reason === 'network');
      assertEqual(net.length, 1);
      assertEqual(net[0].details, 'a');
    },
  },
  {
    name: 'REASONS frozen and covers all spec reasons',
    fn: () => {
      assert(Object.isFrozen(REASONS));
      const required = [
        // Theoretical floor
        'network',
        'attacker-input',
        'persistent-state',
        'dom-state',
        'ui-interaction',
        'environmental',
        'runtime-time',
        'pseudorandom',
        'cryptographic-random',
        'unsolvable-math',
        // Environmental
        'opaque-call',
        'external-module',
        'code-from-data',
        // Engineering gaps
        'unimplemented',
        'heap-escape',
      ];
      const have = new Set(Object.values(REASONS));
      for (const r of required) assert(have.has(r), 'missing reason: ' + r);
    },
  },
  {
    name: 'removed reason codes are not present',
    fn: () => {
      const removed = ['user-input', 'randomness', 'timing', 'dynamic-code', 'runtime-type'];
      const have = new Set(Object.values(REASONS));
      for (const r of removed) {
        assert(!have.has(r), 'removed reason still present: ' + r);
      }
    },
  },
  {
    name: 'default severities are correctly categorized',
    fn: () => {
      const { DEFAULT_SEVERITY } = require('../src/assumptions.js');
      // Theoretical-floor reasons are precision.
      assertEqual(DEFAULT_SEVERITY['network'], 'precision');
      assertEqual(DEFAULT_SEVERITY['attacker-input'], 'precision');
      assertEqual(DEFAULT_SEVERITY['runtime-time'], 'precision');
      assertEqual(DEFAULT_SEVERITY['pseudorandom'], 'precision');
      assertEqual(DEFAULT_SEVERITY['cryptographic-random'], 'precision');
      assertEqual(DEFAULT_SEVERITY['unsolvable-math'], 'precision');
      // Environmental and engineering-gap reasons are soundness.
      assertEqual(DEFAULT_SEVERITY['opaque-call'], 'soundness');
      assertEqual(DEFAULT_SEVERITY['external-module'], 'soundness');
      assertEqual(DEFAULT_SEVERITY['code-from-data'], 'soundness');
      assertEqual(DEFAULT_SEVERITY['unimplemented'], 'soundness');
      assertEqual(DEFAULT_SEVERITY['heap-escape'], 'soundness');
    },
  },
  {
    name: 'opaque-call links its assumption id to fields read from mutable objects passed as arguments',
    fn: async () => {
      const { analyze } = require('../src/index.js');
      const tr = await analyze(
        'var o = {}; unknownFn(o, location.hash); document.body.innerHTML = o.x;',
        { z3: false }
      );
      const aById = new Map(tr.assumptions.map(a => [a.id, a]));
      const sinkVal = tr.innerHtmlAssignments[0] && tr.innerHtmlAssignments[0].value;
      assert(sinkVal && sinkVal.kind !== 'concrete', 'o.x must not be projected as an exact concrete value');
      assert(Array.isArray(sinkVal.assumptionIds) && sinkVal.assumptionIds.some(id => {
        const a = aById.get(id);
        return a && a.reason === 'opaque-call';
      }), 'o.x must carry the opaque-call assumption id: ' + JSON.stringify(sinkVal.assumptionIds));
    },
  },
  {
    name: 'opaque-call links its assumption id to pre-populated and nested fields, but leaves Object.freeze intact',
    fn: async () => {
      const { analyze } = require('../src/index.js');
      const trMut = await analyze(
        'var o = { x: "safe", inner: {} }; unknownFn(o, location.hash); ' +
        'document.getElementById("a").innerHTML = o.x; ' +
        'document.getElementById("b").innerHTML = o.inner.y;',
        { z3: false }
      );
      const aById = new Map(trMut.assumptions.map(a => [a.id, a]));
      assertEqual(trMut.innerHtmlAssignments.length, 2);
      for (const assign of trMut.innerHtmlAssignments) {
        assert(assign.value.kind !== 'concrete', 'mutated field must not stay exact concrete');
        assert(assign.value.assumptionIds.some(id => aById.get(id)?.reason === 'opaque-call'),
          'mutated field must carry opaque-call assumption');
      }
      const trFrozen = await analyze(
        'var o = Object.freeze({ x: "safe" }); unknownFn(o, location.hash); document.body.innerHTML = o.x;',
        { z3: false }
      );
      const frozenVal = trFrozen.innerHtmlAssignments[0] && trFrozen.innerHtmlAssignments[0].value;
      assertEqual(frozenVal.kind, 'concrete', 'Object.freeze property cannot be mutated by opaque call');
      assertEqual(frozenVal.value, 'safe');
    },
  },
  {
    name: 'opaque-call links its soundness assumption id to callbacks passed to an opaque callee',
    fn: async () => {
      const { analyze } = require('../src/index.js');
      const tr = await analyze(
        'lib.on("message", function(e) { document.body.innerHTML = e.data; });',
        { z3: false }
      );
      const aById = new Map(tr.assumptions.map(a => [a.id, a]));
      const sinkVal = tr.innerHtmlAssignments[0] && tr.innerHtmlAssignments[0].value;
      assert(sinkVal && Array.isArray(sinkVal.assumptionIds) && sinkVal.assumptionIds.some(id => {
        const a = aById.get(id);
        return a && a.reason === 'opaque-call' && a.severity === 'soundness';
      }), 'callback parameter read at sink must carry soundness-severity opaque-call assumption');
    },
  },
  {
    name: 'opaque-call links its assumption id to mutable objects passed to an unresolved constructor',
    fn: async () => {
      const { analyze } = require('../src/index.js');
      const tr = await analyze(
        'var o = {}; new UnknownCtor(o); document.body.innerHTML = o.x;',
        { z3: false }
      );
      const aById = new Map(tr.assumptions.map(a => [a.id, a]));
      const sinkVal = tr.innerHtmlAssignments[0] && tr.innerHtmlAssignments[0].value;
      assert(sinkVal && sinkVal.kind !== 'concrete', 'o.x must not stay exact concrete after new UnknownCtor(o)');
      assert(sinkVal.assumptionIds.some(id => aById.get(id)?.reason === 'opaque-call'),
        'o.x must carry opaque-call assumption after new UnknownCtor(o)');
    },
  },
  {
    name: 'unresolved constructor returns sound Opaque(Object) with opaque-call linkage, callbacks, and mayThrow (ECMA-262 §10.2.2)',
    fn: async () => {
      const { analyze } = require('../src/index.js');

      // 1. Method call on instance must NOT throw definite TypeError and kill downstream flows.
      const tMethod = await analyze(
        'var x = new UnknownCtor(); x.init(); document.body.innerHTML = location.hash;',
        { z3: false }
      );
      assertEqual(tMethod.taintFlows.length, 1, 'method call on new UnknownCtor() must not abort downstream execution');

      // 2. Property read on 0-arg unresolved constructor carries soundness-severity opaque-call assumption.
      const tRead = await analyze(
        'var x = new UnknownCtor(); document.body.innerHTML = x.html;',
        { z3: false }
      );
      const readById = new Map(tRead.assumptions.map(a => [a.id, a]));
      const readVal = tRead.innerHtmlAssignments[0] && tRead.innerHtmlAssignments[0].value;
      assert(readVal && readVal.kind !== 'concrete', 'new UnknownCtor().html must not fold to concrete undefined');
      assert(readVal.assumptionIds.some(id => readById.get(id)?.reason === 'opaque-call'),
        'new UnknownCtor().html must carry opaque-call assumption id');

      // 3. Opaque('Function') constructor (e.g. typeof-narrowed parameter) must NOT drop taint or skip opaque-call.
      const tOpaqueFn = await analyze(
        'function run(C) { if (typeof C === "function") { var x = new C(location.hash); document.body.innerHTML = x.val; } } window.run = run;',
        { z3: false }
      );
      assertEqual(tOpaqueFn.taintFlows.length, 1, 'new C(tainted) where C is Opaque(Function) must preserve taint on instance reads');
      assert(tOpaqueFn.taintEscapes.length >= 1, 'new C(tainted) where C is Opaque(Function) must record taint escape');

      // 4. Returned Object may alias existing objects, be an Array/callable, or have arbitrary own/proto props.
      const tSoundOps = await analyze([
        'var o = {};',
        'var x = new UnknownCtor(o);',
        'if (x === o) document.body.innerHTML = location.hash;',
        'if (Array.isArray(x)) document.body.innerHTML = location.hash;',
        'if (x instanceof Array) document.body.innerHTML = location.hash;',
        'if ("a" in x) document.body.innerHTML = location.hash;',
        'for (var k in x) document.body.innerHTML = location.hash;',
        'x(); document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tSoundOps.taintFlows.length, 6, 'all 6 sound branches/calls on new UnknownCtor() must remain reachable');

      // 5. ECMA-262 §10.2.2 guarantees Construct returns an Object (never null/undefined/falsy primitive).
      const tNonNull = await analyze([
        'var x = new UnknownCtor();',
        'if (!x || x === null || x === undefined || x == null) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tNonNull.taintFlows.length, 0, 'new UnknownCtor() cannot return null, undefined, or a falsy value');

      // 6. Callback closure passed to unresolved constructor is walked with opaque-call assumption id.
      const tCb = await analyze(
        'new UnknownCtor(function(v) { document.body.innerHTML = v; });',
        { z3: false }
      );
      const cbById = new Map(tCb.assumptions.map(a => [a.id, a]));
      const cbVal = tCb.innerHtmlAssignments[0] && tCb.innerHtmlAssignments[0].value;
      assert(cbVal && cbVal.assumptionIds.some(id => cbById.get(id)?.reason === 'opaque-call'),
        'callback passed to new UnknownCtor(fn) must be walked with opaque-call assumption id');

      // 7. Unresolved constructor may throw (catch block stays reachable).
      const tTry = await analyze(
        'try { new UnknownCtor(); } catch (e) { document.body.innerHTML = location.hash; }',
        { z3: false }
      );
      assertEqual(tTry.taintFlows.length, 1, 'catch block after new UnknownCtor() must be reachable');

      // 8. ECMA-262 §20.4.1.1 / §21.2.1.1: new Symbol() and new BigInt() throw definite TypeError.
      const tNonCtor = await analyze([
        'var hit = 0;',
        'try { new Symbol(); document.body.innerHTML = location.hash; } catch (e) { hit++; }',
        'try { new BigInt(1); document.body.innerHTML = location.hash; } catch (e) { hit++; }',
        'if (hit === 2) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tNonCtor.taintFlows.length, 1, 'new Symbol() and new BigInt() must throw definite TypeError and take catch');
    },
  },
];

module.exports = { tests };
