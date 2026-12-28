'use strict';

const D = require('../src/domain.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'bottom < concrete',
    fn: () => {
      assert(D.leq(D.bottom(), D.concrete(1)));
      assert(!D.leq(D.concrete(1), D.bottom()));
    },
  },
  {
    name: 'concrete < top',
    fn: () => {
      assert(D.leq(D.concrete(1), D.top()));
      assert(!D.leq(D.top(), D.concrete(1)));
    },
  },
  {
    name: 'concrete == concrete for same value',
    fn: () => {
      assert(D.equals(D.concrete(1), D.concrete(1)));
      assert(!D.equals(D.concrete(1), D.concrete(2)));
    },
  },
  {
    name: 'join concrete + concrete = oneOf',
    fn: () => {
      const r = D.join(D.concrete(1), D.concrete(2));
      assertEqual(r.kind, 'oneOf');
      assertEqual(r.values.length, 2);
    },
  },
  {
    name: 'join concrete + same concrete = concrete',
    fn: () => {
      const r = D.join(D.concrete(1), D.concrete(1));
      assertEqual(r.kind, 'concrete');
      assertEqual(r.value, 1);
    },
  },
  {
    name: 'join oneOf + concrete extends set when types match',
    fn: () => {
      // Same JS type (number) → OneOf extension is precise.
      const a = D.oneOf([1, 2], 'number');
      const b = D.concrete(3, 'number');
      const r = D.join(a, b);
      assertEqual(r.kind, 'oneOf');
      assertEqual(r.values.length, 3);
    },
  },
  {
    name: 'join oneOf + concrete with mismatched types → disjunct',
    fn: () => {
      // String + number → must NOT collapse type info; produce a
      // Disjunct so per-path type tracking survives the join.
      const a = D.oneOf([1, 2], 'number');
      const b = D.concrete('hi', 'string');
      const r = D.join(a, b);
      assertEqual(r.kind, 'disjunct');
      assertEqual(r.variants.length, 2);
    },
  },
  {
    name: 'join interval + interval = bounding interval',
    fn: () => {
      const r = D.join(D.interval(1, 5), D.interval(3, 10));
      assertEqual(r.kind, 'interval');
      assertEqual(r.lo, 1);
      assertEqual(r.hi, 10);
    },
  },
  {
    name: 'join bottom + x = x',
    fn: () => {
      const r = D.join(D.bottom(), D.concrete(42));
      assertEqual(r.kind, 'concrete');
      assertEqual(r.value, 42);
    },
  },
  {
    name: 'join top + x = top',
    fn: () => {
      const r = D.join(D.top(), D.concrete(1));
      assertEqual(r.kind, 'top');
    },
  },
  {
    name: 'opaque + concrete → disjunct preserving per-variant shape',
    fn: () => {
      // Mixed Opaque + Concrete must NOT collapse to opaque(null);
      // we keep both variants so per-path type tracking and sink
      // resolution can still see the concrete on its branch.
      const a = D.opaque([1, 2]);
      const b = D.concrete(5);
      const r = D.join(a, b);
      assertEqual(r.kind, 'disjunct');
      assertEqual(r.variants.length, 2);
      // Both variants are accessible.
      const kinds = r.variants.map(v => v.kind).sort();
      assertEqual(kinds[0], 'concrete');
      assertEqual(kinds[1], 'opaque');
    },
  },
  {
    name: 'opaque + opaque unions assumption chains',
    fn: () => {
      const a = D.opaque([1, 2]);
      const b = D.opaque([3, 2]);
      const r = D.join(a, b);
      assertEqual(r.kind, 'opaque');
      assertEqual(r.assumptionIds.length, 3);
    },
  },
  {
    name: 'truthiness: concrete true/false',
    fn: () => {
      assertEqual(D.truthiness(D.concrete(true)), true);
      assertEqual(D.truthiness(D.concrete(false)), false);
      assertEqual(D.truthiness(D.concrete(0)), false);
      assertEqual(D.truthiness(D.concrete(1)), true);
      assertEqual(D.truthiness(D.concrete('')), false);
      assertEqual(D.truthiness(D.concrete('x')), true);
      assertEqual(D.truthiness(D.concrete(null)), false);
      assertEqual(D.truthiness(D.concrete(undefined)), false);
    },
  },
  {
    name: 'truthiness: oneOf all-truthy = true',
    fn: () => {
      assertEqual(D.truthiness(D.oneOf([1, 2, 'x'])), true);
    },
  },
  {
    name: 'truthiness: oneOf mixed = null',
    fn: () => {
      assertEqual(D.truthiness(D.oneOf([0, 1])), null);
    },
  },
  {
    name: 'truthiness: interval [1,5] = true',
    fn: () => {
      assertEqual(D.truthiness(D.interval(1, 5)), true);
    },
  },
  {
    name: 'truthiness: interval [-5,-1] = true (non-zero)',
    fn: () => {
      assertEqual(D.truthiness(D.interval(-5, -1)), true);
    },
  },
  {
    name: 'truthiness: interval [0,0] = false',
    fn: () => {
      assertEqual(D.truthiness(D.interval(0, 0)), false);
    },
  },
  {
    name: 'truthiness: interval [-1,1] = null',
    fn: () => {
      assertEqual(D.truthiness(D.interval(-1, 1)), null);
    },
  },
  {
    name: 'State setReg and getReg',
    fn: () => {
      const s0 = D.createState();
      const s1 = D.setReg(s0, '%r1', D.concrete(42));
      assertEqual(D.getReg(s1, '%r1').value, 42);
      assertEqual(D.getReg(s0, '%r1').kind, 'bottom', 'original state unchanged');
    },
  },
  {
    name: 'joinStates: union of regs',
    fn: () => {
      const a = D.setReg(D.createState(), '%r1', D.concrete(1));
      const b = D.setReg(D.createState(), '%r1', D.concrete(2));
      const j = D.joinStates(a, b);
      assertEqual(D.getReg(j, '%r1').kind, 'oneOf');
    },
  },
  {
    name: 'joinStates: preserves non-conflicting regs',
    fn: () => {
      const a = D.setReg(D.createState(), '%r1', D.concrete(1));
      const b = D.setReg(D.createState(), '%r2', D.concrete(2));
      const j = D.joinStates(a, b);
      assertEqual(D.getReg(j, '%r1').value, 1);
      assertEqual(D.getReg(j, '%r2').value, 2);
    },
  },
  {
    name: 'assumptionIds: constructors, withAssumptionIds, and joinStates stay strictly sorted and duplicate-free',
    fn: () => {
      const o = D.opaque([7, 2, 7, 1, 2], 'String');
      assertEqual(o.assumptionIds.join(','), '1,2,7');
      const o2 = D.withAssumptionIds(o, [5, 2, 7, 3]);
      assertEqual(o2.assumptionIds.join(','), '1,2,3,5,7');
      const o3 = D.withAssumptionIds(o2, [3, 7]);
      assert(o3 === o2, 'adding already-present assumptionIds must return identical value');
      const t = D.top(null, null, [9, 4, 9]);
      assertEqual(t.assumptionIds.join(','), '4,9');
      const bm = D.boundMethod('Array', 'push', null, null, [8, 3, 8]);
      assertEqual(bm.assumptionIds.join(','), '3,8');
      const sA = D.deriveState(D.createState(), { assumptionIds: Object.freeze([5, 1, 5]) });
      const sB = D.deriveState(D.createState(), { assumptionIds: Object.freeze([3, 1, 2]) });
      const sJ = D.joinStates(sA, sB);
      assertEqual(sJ.assumptionIds.join(','), '1,2,3,5');
    },
  },
  {
    name: 'disjunct: constant-formula Concrete and formula-bearing OneOf subsets collapse exactly',
    fn: () => {
      const constF = Object.freeze({ expr: '""', sorts: Object.freeze({}) });
      const symF = Object.freeze({ expr: '|src_1|', sorts: Object.freeze({ src_1: 'String' }) });
      const cEmpty = D.withFormula(D.concrete('', 'string'), constF);
      const falsyFull = D.oneOf([false, null, -0, 0, NaN, ''], null);
      const falsySub1 = D.withFormula(D.oneOf([false, -0, 0, ''], null), symF);
      const falsySub2 = D.withFormula(D.oneOf([false, null, -0, 0, ''], null), symF);
      const merged = D.disjunct([cEmpty, falsyFull, falsySub1, falsySub2]);
      assertEqual(merged.kind, 'oneOf', 'formula-free superset OneOf must subsume constant-formula Concrete and formula-bearing OneOf subsets');
      assertEqual(merged.values.length, 6);
      assert(!merged.formula, 'superset without formula remains formula-free');
      // Two subsets sharing the exact same symbolic formula merge into one OneOf preserving the formula.
      const onlySym = D.disjunct([falsySub1, falsySub2]);
      assertEqual(onlySym.kind, 'oneOf');
      assertEqual(onlySym.values.length, 5);
      assertEqual(onlySym.formula && onlySym.formula.expr, '|src_1|');
    },
  },
  {
    name: 'disjunct: matching _protoPath/_keySourceSym collapse while mismatched metadata and DOM typeNames stay distinct',
    fn: () => {
      const lbl = new Set(['url']);
      const pp = Object.freeze(['__proto__']);
      const mkTagged = (v, kss) => Object.freeze(Object.assign({}, v, { _protoPath: pp, _keySourceSym: kss }));
      const oNull = mkTagged(D.opaque([1], null, null, lbl), 'symA');
      const oObj = mkTagged(Object.freeze(Object.assign({}, D.opaque([2], 'Object', null, lbl), { jsonOrProto: true })), 'symA');
      const oArr = mkTagged(D.opaque([3], 'Array', null, lbl), 'symA');
      const oNotArr = mkTagged(Object.freeze(Object.assign({}, D.opaque([4], null, null, lbl), { notArray: true })), 'symA');
      // Exact complementarity: Opaque(null, notArray:true) ∪ Opaque('Array') === Opaque(null)
      const comp = D.disjunct([oNotArr, oArr]);
      assertEqual(comp.kind, 'opaque');
      assertEqual(comp.typeName, null);
      assert(!comp.notArray, 'complementary notArray ∪ Array must drop notArray');
      assertEqual(comp.assumptionIds.join(','), '3,4');
      assertEqual(comp._keySourceSym, 'symA');
      assertEqual(comp._protoPath && comp._protoPath[0], '__proto__');
      // Matching _protoPath/_keySourceSym plain-JS Opaque subsumed by untyped Opaque(null)
      const sub = D.disjunct([oNull, oObj]);
      assertEqual(sub.kind, 'opaque');
      assertEqual(sub.typeName, null);
      assertEqual(sub.assumptionIds.join(','), '1,2');
      // Mismatched _keySourceSym must NOT be conflated
      const oObjDiff = mkTagged(D.opaque([5], 'Object', null, lbl), 'symB');
      const diff = D.disjunct([oNull, oObjDiff]);
      assertEqual(diff.kind, 'disjunct');
      assertEqual(diff.variants.length, 2);
      // DOM subtype in covariant typeNames must NEVER be dropped by Opaque(null)
      const oDom = D.withTypeNames(D.opaque([6], 'Object', null, lbl), new Set(['Object', 'HTMLScriptElement']));
      const keepDom = D.disjunct([D.opaque([1], null, null, lbl), oDom]);
      assertEqual(keepDom.kind, 'disjunct', 'DOM subtype in typeNames must survive untyped Opaque(null)');
      assertEqual(keepDom.variants.length, 2);
      // Plain-JS covariant typeNames (no DOM subtypes) CAN be subsumed by Opaque(null)
      const oPlainMulti = D.withTypeNames(D.opaque([7], 'Object', null, lbl), new Set(['Object', 'Array']));
      const foldPlain = D.disjunct([D.opaque([1], null, null, lbl), oPlainMulti]);
      assertEqual(foldPlain.kind, 'opaque');
      assertEqual(foldPlain.typeName, null);
      assertEqual(foldPlain.assumptionIds.join(','), '1,7');
    },
  },
  {
    name: 'disjunct: untainted Opaque(String) preserves Concrete strings with non-simple HTML/URL positional summaries',
    fn: () => {
      const unkStr = D.opaque([], 'String');
      const jsScheme = D.disjunct([D.concrete('javascript:', 'string'), unkStr]);
      assertEqual(jsScheme.kind, 'disjunct', 'javascript: literal must not be absorbed into untainted Opaque(String)');
      assertEqual(jsScheme.variants.length, 2);
      const htmlTag = D.disjunct([D.concrete('<a href="', 'string'), unkStr]);
      assertEqual(htmlTag.kind, 'disjunct', 'HTML markup literal must not be absorbed into untainted Opaque(String)');
      assertEqual(htmlTag.variants.length, 2);
      // Simple untainted literal ('hello') IS safely subsumed by untainted Opaque(String).
      const plain = D.disjunct([D.concrete('hello', 'string'), unkStr]);
      assertEqual(plain.kind, 'opaque');
      assertEqual(plain.typeName, 'String');
    },
  },
  {
    name: 'hamt: overlayMatchingDiffKeys matches overlaysDelta filtered by predicate across mutations, deletions, and cache reuse',
    fn: () => {
      const pred = (v) => !!(v && v.tagged);
      const cache = new WeakMap();
      let base = D.overlayEmpty();
      for (let i = 0; i < 80; i++) {
        base = D.overlaySet(base, 'k' + i, Object.freeze({ id: i, tagged: i % 17 === 0 }));
      }
      // Identical overlay -> empty
      assertEqual(D.overlayMatchingDiffKeys(base, base, pred, cache).length, 0);

      // Mutate: untagged->tagged, tagged->untagged, tagged->new tagged, add new tagged, add new untagged, delete tagged
      let cur = base;
      cur = D.overlaySet(cur, 'k5', Object.freeze({ id: 5, tagged: true }));      // untagged -> tagged (match)
      cur = D.overlaySet(cur, 'k17', Object.freeze({ id: 17, tagged: false }));   // tagged -> untagged (exclude)
      cur = D.overlaySet(cur, 'k34', Object.freeze({ id: 34, tagged: true }));    // tagged -> new tagged (match)
      cur = D.overlaySet(cur, 'kNew1', Object.freeze({ id: 101, tagged: true })); // added tagged (match)
      cur = D.overlaySet(cur, 'kNew2', Object.freeze({ id: 102, tagged: false }));// added untagged (exclude)
      cur = D.overlayDelete(cur, 'k51');                                          // deleted tagged (exclude)

      const checkAgainstDelta = (a, b) => {
        const expected = [];
        for (const k of D.overlaysDelta(a, b).keys) {
          const v = D.overlayGetRaw(b, k);
          if (v !== D.overlayGetRaw(a, k) && pred(v)) expected.push(k);
        }
        expected.sort();
        const actual = D.overlayMatchingDiffKeys(a, b, pred, cache).slice().sort();
        assertEqual(actual.join(','), expected.join(','));
      };

      checkAgainstDelta(base, cur);
      // Second call exercises warm WeakMap cache across the same immutable trie nodes.
      checkAgainstDelta(base, cur);
      // Empty base against populated cur
      checkAgainstDelta(D.overlayEmpty(), cur);
      // Populated base against empty cur
      checkAgainstDelta(cur, D.overlayEmpty());
      // Leaf-only overlay against deep branch overlay and vice versa
      const singleTagged = D.overlaySet(D.overlayEmpty(), 'k5', Object.freeze({ id: 5, tagged: true }));
      checkAgainstDelta(singleTagged, cur);
      checkAgainstDelta(cur, singleTagged);
    },
  },
  {
    name: 'hamt: overlaysDelta excludes unchanged sibling leaves when insertions split a leaf into a branch',
    fn: () => {
      let base = D.overlayEmpty();
      const vals = [];
      for (let i = 0; i < 64; i++) {
        const v = Object.freeze({ id: i });
        vals.push(v);
        base = D.overlaySet(base, 'pre_' + i, v);
      }
      // Insert new keys that collide on 5-bit HAMT buckets with pre-existing leaves.
      let cur = base;
      const inserted = new Set();
      for (let j = 0; j < 20; j++) {
        const k = 'tmp_alloc_' + j;
        inserted.add(k);
        cur = D.overlaySet(cur, k, Object.freeze({ tmp: j }));
      }
      const dFwd = D.overlaysDelta(base, cur).keys;
      const dRev = D.overlaysDelta(cur, base).keys;
      assertEqual(dFwd.size, inserted.size, 'forward delta must contain only inserted keys');
      assertEqual(dRev.size, inserted.size, 'reverse delta must contain only removed keys');
      for (const k of inserted) {
        assert(dFwd.has(k), 'missing inserted key in forward delta: ' + k);
        assert(dRev.has(k), 'missing inserted key in reverse delta: ' + k);
      }
      // Mutate one pre-existing key and verify only it plus inserted keys appear.
      cur = D.overlaySet(cur, 'pre_7', Object.freeze({ id: 7, mutated: true }));
      const dMut = D.overlaysDelta(base, cur).keys;
      assertEqual(dMut.size, inserted.size + 1);
      assert(dMut.has('pre_7'));
    },
  },
  {
    name: 'heap: buildCellFieldDeltaPatch captures field, maybeAbsentFields, and absentOwn deltas accurately',
    fn: () => {
      const mkCell = (fields, ma, ao) => Object.freeze({
        fields: Object.freeze(Object.assign(Object.create(null), fields)),
        maybeAbsentFields: ma ? D.freezeSet(new Set(ma)) : null,
        absentOwn: ao ? D.freezeSet(new Set(ao)) : null,
      });
      const v1 = D.concrete(1, 'number');
      const v2 = D.concrete(2, 'number');
      const pre = mkCell({ a: v1, b: v1 }, ['b', 'c'], ['d']);
      const post = mkCell({ a: v1, b: v2, e: v2 }, ['b', 'f'], ['g']);
      assertEqual(D.buildCellFieldDeltaPatch(pre, pre).keys.length, 0);
      const patch = D.buildCellFieldDeltaPatch(pre, post);
      assertEqual(patch.keys.slice().sort().join(','), 'b,c,d,e,f,g');
      const byKey = new Map(patch.entries.map((e) => [e.key, e]));
      assertEqual(byKey.get('b').val, v2);
      assertEqual(byKey.get('b').ma, true);
      assertEqual(byKey.get('c').ma, false);
      assertEqual(byKey.get('d').ao, false);
      assertEqual(byKey.get('e').hasVal, true);
      assertEqual(byKey.get('f').ma, true);
      assertEqual(byKey.get('g').ao, true);
    },
  },
  {
    name: 'boolean top: OneOf([false, true]) canonicalizes to Opaque(Boolean) with exact refineEq/refineNeq',
    fn: () => {
      const opqBool = D.opaque([], 'Boolean');
      const fromOneOf = D.oneOf([true, false], 'boolean');
      const fromJoin = D.join(D.concrete(false, 'boolean'), D.concrete(true, 'boolean'));
      const fromJoinMany = D.joinMany([D.concrete(true, 'boolean'), D.concrete(false, 'boolean')]);
      for (const v of [fromOneOf, fromJoin, fromJoinMany]) {
        assertEqual(v.kind, D.V.OPAQUE);
        assertEqual(v.typeName, 'Boolean');
        assertEqual(D.equals(v, opqBool), true);
        assertEqual(D.valueFingerprint(v, true), D.valueFingerprint(opqBool, true));
      }
      // Mixed OneOf containing false & true plus another primitive remains ONE_OF.
      const mixed = D.oneOf([false, true, null], null);
      assertEqual(mixed.kind, D.V.ONE_OF);
      assertEqual(mixed.values.length, 3);
      // Exact refinement of Opaque('Boolean') under === and !==.
      const eqTrue = D.refineEq(opqBool, true);
      assertEqual(eqTrue.kind, D.V.CONCRETE);
      assertEqual(eqTrue.value, true);
      const eqWrongType = D.refineEq(opqBool, 1);
      assertEqual(eqWrongType.kind, D.V.BOTTOM);
      const neqTrue = D.refineNeq(opqBool, true);
      assertEqual(neqTrue.kind, D.V.CONCRETE);
      assertEqual(neqTrue.value, false);
      const neqFalse = D.refineNeq(opqBool, false);
      assertEqual(neqFalse.kind, D.V.CONCRETE);
      assertEqual(neqFalse.value, true);
    },
  },
  {
    name: 'lattice soundness: plain-JS Opaques satisfy a <= widen(a, b) with untyped Opaque while DOM subtypes stay distinct',
    fn: () => {
      const lbl = new Set(['argv']);
      const oNotNull = Object.freeze(Object.assign({}, D.opaque([], null, null, lbl), { notNull: true }));
      const oNFO = Object.freeze(Object.assign({}, D.opaque([], 'Object', null, lbl), { typeNames: D.freezeSet(['Number', 'Function', 'Object']) }));
      const oNull = D.opaque([], null, null, lbl);
      const oFnJp = Object.freeze(Object.assign({}, D.opaque([], 'Function', null), { jsonOrProto: true }));
      const oFOJp = Object.freeze(Object.assign({}, D.opaque([], 'Object', null, lbl), { jsonOrProto: true, notArray: true, typeNames: D.freezeSet(['Function', 'Object']) }));
      const oldD = D.disjunct([oNotNull, oNFO]);
      const newD = D.disjunct([oNull, oFnJp, oFOJp]);
      const widened = D.widen(oldD, newD);
      assertEqual(D.leq(oldD, widened, null, null, true), true, 'a <= widen(a, b) must hold');
      assertEqual(D.leq(newD, widened, null, null, true), true, 'b <= widen(a, b) must hold');
      // Plain-JS Opaque subsumed by untyped Opaque(null) matches disjunct Pass 0.
      const oPlainMulti = D.withTypeNames(D.opaque([], 'Object', null, lbl), new Set(['Object', 'Array']));
      const folded = D.disjunct([oNull, oPlainMulti]);
      assertEqual(D.leq(oPlainMulti, folded, null, null, true), true, 'x <= disjunct([x, y]) must hold');
      // Non-null primitives are subsumed by Opaque(null, notNull: true); null is not.
      assertEqual(D.leq(D.interval(0, 10), oNotNull), true, 'Interval <= Opaque(null, notNull)');
      assertEqual(D.leq(D.concrete(null, 'null'), oNotNull), false, 'null must not be <= Opaque(null, notNull)');
      // DOM/WebIDL subtypes and named Symbols must NEVER be subsumed by untyped Opaque(null).
      assertEqual(D.leq(D.opaque([], 'HTMLScriptElement'), D.opaque([], null)), false);
      const symIter = Object.freeze(Object.assign({}, D.opaque([], 'Symbol'), { symbolName: 'iterator' }));
      assertEqual(D.leq(symIter, D.opaque([], null)), false);
      // Finite Opaque('Boolean') on a ctrlReg must NOT merge with Concrete(false) alongside a second differing live reg.
      const sFalse = D.setReg(D.setReg(D.createState(), '%flag', D.concrete(false, 'boolean')), '%x', D.concrete('a', 'string'));
      const sBool = D.setReg(D.setReg(D.createState(), '%flag', D.opaque([], 'Boolean')), '%x', D.concrete('b', 'string'));
      const merged = D.tryMergeVariantStates(sFalse, sBool, {
        liveRegs: new Set(['%flag', '%x']),
        ctrlRegs: new Set(['%flag']),
      });
      assertEqual(merged, null, 'Concrete(false) vs Opaque(Boolean) on ctrlReg must not merge unrelated siblings');
    },
  },
  {
    name: 'widen: Disjunct fast-path preserves pointer identity when _via/_protoPath are subsumed and preserves unseen witness steps',
    fn: () => {
      const viaA = Object.freeze([{ kind: 'prop', target: 'obj', property: 'x', writeLoc: { file: 'a.js', pos: 10 } }]);
      const viaB = Object.freeze([{ kind: 'prop', target: 'obj', property: 'y', writeLoc: { file: 'a.js', pos: 20 } }]);
      const ppA = Object.freeze(['__proto__']);
      const ppB = Object.freeze(['constructor']);
      const lbl = new Set(['url']);
      const objA = D.withProtoPath(D.withVia(D.opaque([1], 'Function', null, lbl), viaA), ppA);
      const nullV = D.concrete(null, 'null');
      const d = D.disjunct([nullV, objA]);
      // 1. Subsumed single variant carrying already-present _via and _protoPath -> exact === d identity.
      const wSame = D.widen(d, objA);
      assert(wSame === d, 'converged widen with subsumed _via/_protoPath must return exact === a');
      // 2. Subsumed disjunct carrying already-present _via and _protoPath -> exact === d identity.
      const dSub = D.disjunct([D.concrete(null, 'null'), D.withProtoPath(D.withVia(D.opaque([1], 'Function', null, lbl), viaA), ppA)]);
      const wSameDisj = D.widen(d, dSub);
      assert(wSameDisj === d, 'converged Disjunct-to-Disjunct widen must return exact === a');
      // 3. Semantically subsumed variant carrying an UNSEEN _via step must NOT drop the new witness step.
      const objNewVia = D.withProtoPath(D.withVia(D.opaque([1], 'Function', null, lbl), viaB), ppA);
      const wNewVia = D.widen(d, objNewVia);
      assert(wNewVia !== d, 'unseen _via step must not be dropped by fast-path');
      const fnVar = wNewVia.variants.find(v => v.kind === 'opaque' && v.typeName === 'Function');
      assert(fnVar && fnVar._via && fnVar._via.length === 2, 'merged _via must retain both witness steps');
      // 4. Semantically subsumed variant carrying an UNSEEN _protoPath step must NOT drop it.
      const objNewPp = D.withProtoPath(D.withVia(D.opaque([1], 'Function', null, lbl), viaA), ppB);
      const wNewPp = D.widen(d, objNewPp);
      const fnVar2 = wNewPp.variants.find(v => v.kind === 'opaque' && v.typeName === 'Function');
      assert(fnVar2 && fnVar2._protoPath && fnVar2._protoPath.length === 2, 'merged _protoPath must retain both steps');
    },
  },
  {
    name: 'overlayPruneKeys: preserves identity when clean, deletes dead keys, and rebuilds when dead keys dominate',
    fn: () => {
      const m = new Map();
      for (let i = 0; i < 30; i++) m.set('%r' + i, D.concrete(i, 'number'));
      const full = D.overlayFromMap(m);
      const allKeys = new Set(m.keys());
      // 1. No dead keys -> exact pointer identity.
      const same = D.overlayPruneKeys(full, allKeys);
      assert(same === full, 'overlayPruneKeys with all keys kept must return exact same overlay');
      // 2. Few dead keys (3 dead, 27 kept -> trieDelete path).
      const keepMost = new Set();
      for (let i = 0; i < 27; i++) keepMost.add('%r' + i);
      const prunedFew = D.overlayPruneKeys(full, keepMost);
      assertEqual(D.overlaySize(prunedFew), 27, 'prunedFew must retain exactly 27 keys');
      for (let i = 0; i < 27; i++) assertEqual(D.overlayGet(prunedFew, '%r' + i).value, i);
      for (let i = 27; i < 30; i++) assertEqual(D.overlayGet(prunedFew, '%r' + i), undefined);
      // 3. Many dead keys (26 dead, 4 kept -> rebuild from keepSet path).
      const keepFew = new Set(['%r0', '%r5', '%r10', '%r99']);
      const prunedMany = D.overlayPruneKeys(full, keepFew);
      assertEqual(D.overlaySize(prunedMany), 3, 'prunedMany must retain only the 3 present kept keys');
      assertEqual(D.overlayGet(prunedMany, '%r0').value, 0);
      assertEqual(D.overlayGet(prunedMany, '%r5').value, 5);
      assertEqual(D.overlayGet(prunedMany, '%r10').value, 10);
      assertEqual(D.overlayGet(prunedMany, '%r1'), undefined);
      // 4. Empty keepSet -> empty frozen overlay.
      const prunedEmpty = D.overlayPruneKeys(full, new Set());
      assertEqual(D.overlaySize(prunedEmpty), 0, 'empty keepSet must produce size 0 overlay');
    },
  },
  {
    name: 'frameStructFps & callStackContains outFlags: strips formulas while tracking nonCutoffStructFps and usedRecFp soundly',
    fn: () => {
      const f1 = Object.freeze({ expr: '|sym_a|', symName: 'sym_a', syms: D.freezeSet(['sym_a']) });
      const f2 = Object.freeze({ expr: '|sym_b|', symName: 'sym_b', syms: D.freezeSet(['sym_b']) });
      const v1 = Object.freeze(Object.assign({}, D.opaque([], 'String'), { formula: f1 }));
      const v2 = Object.freeze(Object.assign({}, D.opaque([], 'String'), { formula: f2 }));
      assert(D.valueFingerprint(v1, true, false) !== D.valueFingerprint(v2, true, false),
        'default valueFingerprint must distinguish distinct SMT formulas');
      assertEqual(D.valueFingerprint(v1, true, true), D.valueFingerprint(v2, true, true),
        'ignoreFormulas=true must equate structurally identical values differing only in SMT formulas');
      const sf1 = {
        funcId: 'F1',
        recFp: 'p=' + D.valueFingerprint(v1, true) + ',',
        recParamsFp: 'p=' + D.valueFingerprint(v1, true) + ',',
        _structFpInputs: { paramVals: [v1], extraArgs: null, capVals: null, thisVal: null },
        argObjIds: new Set(),
        argScalars: new Set(['string:a']),
        isRecursive: false,
        widenedRec: false,
      };
      const sf2 = {
        funcId: 'F1',
        recFp: 'p=' + D.valueFingerprint(v2, true) + ',',
        recParamsFp: 'p=' + D.valueFingerprint(v2, true) + ',',
        _structFpInputs: { paramVals: [v2], extraArgs: null, capVals: null, thisVal: null },
        argObjIds: new Set(),
        argScalars: new Set(['string:b']),
        isRecursive: true,
        widenedRec: false,
      };
      assertEqual(D.frameStructFps(sf1).full, D.frameStructFps(sf2).full,
        'frameStructFps must strip formula differences from recFp');
      // When sf2 differs only in formula from ancestor sf1 and does NOT cut off,
      // callStackContains must set outFlags.usedRecFp = true so exact recFp stays checked.
      const st = D.pushCallStack(D.createState(), sf1);
      const flagsSameStruct = { usedRootHeap: false, usedRecFp: false, nonCutoffStructFull: null, nonCutoffStructNoCaps: null };
      assertEqual(D.callStackContains(st, sf2, flagsSameStruct), false);
      assertEqual(flagsSameStruct.usedRecFp, true,
        'non-cutoff frame sharing ancestor structural fingerprint must flag usedRecFp');
      // When frame has a distinct structural fingerprint and does NOT cut off,
      // callStackContains must record nonCutoffStructFull and leave usedRecFp false.
      const vNum = D.concrete(42, 'number');
      const sf3 = {
        funcId: 'F1',
        recFp: 'p=' + D.valueFingerprint(vNum, true) + ',',
        recParamsFp: 'p=' + D.valueFingerprint(vNum, true) + ',',
        _structFpInputs: null,
        argObjIds: new Set(),
        argScalars: new Set(['number:42']),
        isRecursive: true,
        widenedRec: true,
      };
      const flagsDiffStruct = { usedRootHeap: false, usedRecFp: false, nonCutoffStructFull: null, nonCutoffStructNoCaps: null };
      assertEqual(D.callStackContains(st, sf3, flagsDiffStruct), false);
      assertEqual(flagsDiffStruct.usedRecFp, false);
      assertEqual(flagsDiffStruct.nonCutoffStructFull, D.frameStructFps(sf3).full);
      assertEqual(flagsDiffStruct.nonCutoffStructNoCaps, D.frameStructFps(sf3).noCaps);
    },
  },
  {
    name: 'deepFreeze memoization: freezes cyclic graphs and nested FrozenSet items while skipping already-frozen subtrees',
    fn: () => {
      const { deepFreeze, freezeSet } = require('../src/immutable.js');
      const leaf = { k: 1 };
      const shared = { nested: { a: [1, 2], s: new Set(['x']) } };
      const cyc = { name: 'root', shared, fset: freezeSet([leaf]) };
      cyc.self = cyc;
      deepFreeze(cyc);
      assert(Object.isFrozen(cyc), 'cyclic root must be frozen');
      assert(Object.isFrozen(shared.nested), 'nested object must be frozen');
      assert(Object.isFrozen(leaf), 'object inside FrozenSet must be frozen');
      let threw = false;
      try { shared.nested.s.add('y'); } catch (_e) { threw = true; }
      assert(threw, 'Set inside deepFreeze target must become FrozenSet');
      // Re-invoking on a new outer wrapper pointing to already-deep-frozen `shared`
      // must freeze the new outer wrapper and its fresh sibling while skipping `shared`.
      const freshSibling = { v: [10] };
      const outer = { shared, freshSibling };
      deepFreeze(outer);
      assert(Object.isFrozen(outer), 'new outer wrapper must be frozen');
      assert(Object.isFrozen(freshSibling), 'fresh sibling must be frozen');
      assert(Object.isFrozen(freshSibling.v), 'fresh sibling array must be frozen');

      // FrozenSet(Set) and FrozenMap(Map) fast paths preserve entries and throw on mutation.
      const { freezeMap } = require('../src/immutable.js');
      const fsFromSet = freezeSet(new Set(['a', 'b']));
      assertEqual(Array.from(fsFromSet).join(','), 'a,b');
      let fsThrew = false;
      try { fsFromSet.add('c'); } catch (_e) { fsThrew = true; }
      assert(fsThrew, 'FrozenSet from Set must be immutable');
      const fmFromMap = freezeMap(new Map([['k1', 1], ['k2', 2]]));
      assertEqual(fmFromMap.get('k1'), 1);
      assertEqual(fmFromMap.get('k2'), 2);
      let fmThrew = false;
      try { fmFromMap.set('k3', 3); } catch (_e) { fmThrew = true; }
      assert(fmThrew, 'FrozenMap from Map must be immutable');

      // ValueView.projectValue frozen leaf cache strips internal keys and preserves identity across calls.
      const ValueView = require('../src/value-view.js');
      const rawLeaf = Object.freeze(Object.assign({}, D.concrete('hi', 'string'), { _via: ['internal'] }));
      const p1 = ValueView.projectValue(rawLeaf);
      const p2 = ValueView.projectValue(rawLeaf);
      assert(p1 === p2, 'projectValue must memoize identical frozen leaf projections');
      assertEqual(p1.value, 'hi');
      assertEqual(Object.prototype.hasOwnProperty.call(p1, '_via'), false, 'internal key must be stripped');
    },
  },
  {
    name: 'buildCellFieldDeltaPatch parent-chain fast path matches full-scan across add, overwrite, delete, and flags',
    fn: () => {
      let base = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.assign(Object.create(null), { f0: D.concrete(0, 'number'), f1: D.concrete(1, 'number') })),
        typeName: 'Object',
        origin: null,
      });
      for (let i = 2; i < 40; i++) {
        base = D.cellWithMap(base, 'fields', 'f' + i, D.concrete(i, 'number'), false);
      }
      // 3-hop chain (within parent-chain fast path): add f40, overwrite f5, weak-add f41.
      let post3 = D.cellWithMap(base, 'fields', 'f40', D.concrete(40, 'number'), false);
      post3 = D.cellWithMap(post3, 'fields', 'f5', D.concrete(500, 'number'), false);
      post3 = D.cellWithMap(post3, 'fields', 'f41', D.concrete(41, 'number'), true);
      const d3 = D.buildCellFieldDeltaPatch(base, post3);
      assert(d3 !== null, '3-hop delta must succeed');
      assertEqual(d3.keys.slice().sort().join(','), 'f40,f41,f5');
      const replayed3 = D.applyCellFieldDeltaPatch(base, d3);
      assertEqual(replayed3.fields.f40.value, 40);
      assertEqual(replayed3.fields.f5.value, 500);
      assertEqual(replayed3.fields.f41.value, 41);
      assert(replayed3.maybeAbsentFields && replayed3.maybeAbsentFields.has('f41'), 'weak flag must survive delta');
      // Single-entry delete via applyCellFieldDeltaPatch preserves parent link.
      const delDelta = { entries: [{ key: 'f1', hasVal: false, val: undefined, ma: false, ao: false }], keys: ['f1'] };
      const postDel = D.applyCellFieldDeltaPatch(base, delDelta);
      assert(D.getCellFieldParent(postDel.fields) !== null, 'single-entry delete must record parent link');
      const dDel = D.buildCellFieldDeltaPatch(base, postDel);
      assertEqual(dDel.keys.join(','), 'f1');
      assertEqual(dDel.entries[0].hasVal, false);
      // 20-hop chain (> 16 hop fallback to full scan) must produce exact keys.
      let post20 = base;
      for (let j = 0; j < 20; j++) {
        post20 = D.cellWithMap(post20, 'fields', 'g' + j, D.concrete(j, 'number'), false);
      }
      const d20 = D.buildCellFieldDeltaPatch(base, post20);
      assertEqual(d20.keys.length, 20);
    },
  },
  {
    name: 'cmpVariantKeys fast paths match lexicographic variantKey ordering for plain Opaque and Concrete booleans',
    fn: () => {
      const { cmpVariantKeys, variantKey } = require('../src/domain/value-core.js');
      const vals = [
        D.concrete(false, 'boolean'),
        D.concrete(true, 'boolean'),
        D.opaque([], null),
        D.opaque([], 'String'),
        D.opaque([], 'Number'),
        D.opaque([], 'String', null, new Set(['url'])),
        D.opaque([], 'String', null, new Set(['dom'])),
        D.opaque([], 'String', null, new Set(['dom', 'url'])),
        D.opaque([], 'Number', null, new Set(['url'])),
      ];
      for (let i = 0; i < vals.length; i++) {
        for (let j = 0; j < vals.length; j++) {
          const got = Math.sign(cmpVariantKeys(vals[i], vals[j]));
          const ka = variantKey(vals[i]);
          const kb = variantKey(vals[j]);
          const exp = ka === kb ? 0 : (ka < kb ? -1 : 1);
          assertEqual(got, exp, 'cmpVariantKeys mismatch for ' + ka + ' vs ' + kb);
        }
      }
    },
  },
  {
    name: 'json-closure per-trie cache replays _readLog full and AUX_META_HAS_NON_WRITABLE reads soundly',
    fn: () => {
      const { valueStaysInJsonClosure, valueMayContainExoticStringProto } = require('../src/transfer/props/json-closure.js');
      const childCell = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.assign(Object.create(null), { x: D.concrete('ok', 'string') })),
        typeName: 'Object',
        origin: null,
      });
      const rootCell = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.assign(Object.create(null), { nested: D.objectRef('O:child', 'Object') })),
        typeName: 'Object',
        origin: null,
      });
      const baseHeap = D.overlayMergeMap(D.overlayEmpty(), new Map([
        ['O:root', rootCell],
        ['O:child', childCell],
      ]));
      const ref1 = D.objectRef('O:root', 'Object');
      const ref2 = D.objectRef('O:root', 'Object');
      // Call 1 without readLog warms trie cache.
      assertEqual(valueStaysInJsonClosure({ heap: baseHeap }, ref1, false), true);
      assertEqual(valueMayContainExoticStringProto({ heap: baseHeap }, ref1), false);
      // Call 2 with a fresh readLog (and fresh D.objectRef wrapper) must still record both oids + auxMeta.
      const rl1 = D.createReadLog();
      assertEqual(valueStaysInJsonClosure({ heap: D.overlayWithReadLog(baseHeap, rl1) }, ref2, false), true);
      assert(rl1._full.has('O:root') && rl1._full.has('O:child'), 'first readLog must record O:root and O:child');
      assert((rl1._auxMeta.get('O:root') & D.AUX_META_HAS_NON_WRITABLE) !== 0, 'first readLog must record auxMeta for O:root');
      assert((rl1._auxMeta.get('O:child') & D.AUX_META_HAS_NON_WRITABLE) !== 0, 'first readLog must record auxMeta for O:child');
      // Call 3 with a second distinct readLog must replay the cached entry identically.
      const rl2 = D.createReadLog();
      assertEqual(valueStaysInJsonClosure({ heap: D.overlayWithReadLog(baseHeap, rl2) }, D.objectRef('O:root', 'Object'), false), true);
      assert(rl2._full.has('O:root') && rl2._full.has('O:child'), 'second readLog must replay O:root and O:child');
      assert((rl2._auxMeta.get('O:root') & D.AUX_META_HAS_NON_WRITABLE) !== 0, 'second readLog must replay auxMeta for O:root');
      assert((rl2._auxMeta.get('O:child') & D.AUX_META_HAS_NON_WRITABLE) !== 0, 'second readLog must replay auxMeta for O:child');
    },
  },
  {
    name: 'sync-first for-in, TypedArray.sort, and batched multi-PHI preserves taint and exact results',
    fn: async () => {
      const { analyze } = require('../src/index.js');
      const trace = await analyze(`
        var src = location.hash.slice(1);
        var o = { a: src, b: 'safe' };
        var acc = '', count = 0, last = '';
        for (var k in o) {
          acc += o[k];
          count += 1;
          last = k;
        }
        var u = new Uint8Array([3, 1, 2]);
        u.sort();
        document.body.innerHTML = acc;
      `, { z3: false });
      assertEqual(trace.partial, false);
      assert(trace.taintFlows.length >= 1, 'for-in tainted accumulation must reach innerHTML');
    },
  },
  {
    name: 'lazy overlayChild defers Map allocation until first write and freezes back to parent on read-only path',
    fn: () => {
      const base = D.overlayMergeMap(D.overlayEmpty(), new Map([['r1', D.concrete(1, 'number')]]));
      const child = D.overlayChild(base);
      assertEqual(child.own, null, 'read-only overlayChild must keep own === null');
      assertEqual(D.overlayGet(child, 'r1').value, 1);
      assertEqual(D.overlayHas(child, 'r1'), true);
      assertEqual(D.overlayHas(child, 'r2'), false);
      // Unmodified unfreezeState + freezeState preserves parent overlays without allocating Maps.
      const baseState = D.freezeState(D.setReg(D.unfreezeState(D.createState()), 'r1', D.concrete(1, 'number')));
      const st0 = D.unfreezeState(baseState);
      assertEqual(st0.regs.own, null, 'fresh mutable state regs.own must start null');
      assertEqual(st0.heap.own, null, 'fresh mutable state heap.own must start null');
      const stUnchanged = D.freezeState(st0);
      assertEqual(stUnchanged.regs, baseState.regs, 'freezing unmodified regs overlay must return parent');
      assertEqual(stUnchanged.heap, baseState.heap, 'freezing unmodified heap overlay must return parent');
      // Writing via setReg lazily allocates regs.own only.
      const stMut = D.unfreezeState(baseState);
      const st1 = D.setReg(stMut, 'r2', D.concrete('hi', 'string'));
      assert(st1.regs.own instanceof Map && st1.regs.own.size === 1, 'setReg must lazily allocate regs.own');
      assertEqual(st1.heap.own, null, 'setReg must not allocate heap.own');
      const stF = D.freezeState(st1);
      assertEqual(D.getReg(stF, 'r1').value, 1);
      assertEqual(D.getReg(stF, 'r2').value, 'hi');
    },
  },
  {
    name: 'sync-first Object/Reflect builtins preserve exact results on plain objects and Proxy traps',
    fn: async () => {
      const { analyze } = require('../src/index.js');
      const trace = await analyze(`
        var src = location.hash.slice(1);
        var proto = { inherited: 'safe' };
        var obj = Object.create(proto);
        obj.secret = src;
        var hasOwn = Object.hasOwn(obj, 'secret') && obj.hasOwnProperty('secret') && !obj.hasOwnProperty('inherited');
        var isP = proto.isPrototypeOf(obj) && Object.getPrototypeOf(obj) === proto && Reflect.getPrototypeOf(obj) === proto;
        var desc = Object.getOwnPropertyDescriptor(obj, 'secret');
        var rDesc = Reflect.getOwnPropertyDescriptor(obj, 'secret');
        var keys = Object.keys(obj);
        var vals = Object.values(obj);
        var p = new Proxy({ k: 'clean' }, {
          getOwnPropertyDescriptor: function () { return { value: src, enumerable: true, configurable: true, writable: true }; },
          getPrototypeOf: function () { return proto; },
        });
        var pd = Object.getOwnPropertyDescriptor(p, 'k');
        var pIsP = proto.isPrototypeOf(p);
        if (hasOwn && isP && pIsP && Reflect.isExtensible(obj) && keys[0] === 'secret') {
          document.body.innerHTML = desc.value + rDesc.value + vals[0] + pd.value;
        }
      `, { z3: false });
      assertEqual(trace.partial, false);
      assert(trace.taintFlows.length >= 1, 'taint through sync-first Object/Reflect and Proxy trap must reach innerHTML');
    },
  },
  {
    name: 'disjunct: one-sided _protoPath/_keySourceSym and strPattern collapse cleanly while invalid kinds drop metadata',
    fn: () => {
      const lbl = new Set(['argv']);
      // Intervals and untainted non-string primitives never carry _protoPath or _keySourceSym.
      const ivAll = D.interval(-Infinity, Infinity, true);
      const ivPos = D.interval(0, Infinity, true);
      const ivWithPp = D.withProtoPath(ivAll, ['__proto__']);
      assert(!ivWithPp._protoPath, 'Interval must not carry _protoPath');
      const ivMerged = D.disjunct([ivAll, ivPos]);
      assertEqual(ivMerged.kind, 'interval');
      assertEqual(ivMerged.lo, -Infinity);
      assertEqual(ivMerged.hi, Infinity);

      // Untyped Opaque(null) carrying _protoPath and _keySourceSym subsumes plain OneOf and strPattern String opaque.
      const oNull = Object.freeze(Object.assign({}, D.opaque([1], null, null, lbl), {
        _protoPath: Object.freeze(['__proto__']),
        _keySourceSym: 'symArgv',
      }));
      const falsyOneOf = D.oneOf([false, 0, ''], null, null, lbl);
      const patStr = Object.freeze(Object.assign({}, D.opaque([2], 'String', null, lbl), {
        strPattern: Object.freeze({ exactLength: 1 }),
      }));
      const folded = D.disjunct([oNull, falsyOneOf, patStr]);
      assertEqual(folded.kind, 'opaque', 'untyped Opaque(null) must subsume OneOf and strPattern opaque with one-sided metadata');
      assertEqual(folded.typeName, null);
      assertEqual(folded._keySourceSym, 'symArgv');
      assertEqual(folded._protoPath && folded._protoPath[0], '__proto__');
      assertEqual(folded.assumptionIds.join(','), '1,2');
    },
  },
  {
    name: 'heap cell lattice: joinObject drops computedWriteKey, protoOpaque, and cwCallableTracked against unbounded cells so a <= join and b <= join',
    fn: () => {
      const cwVal = D.opaque([], null, null, new Set(['argv']));
      // 1. computedWriteKey: constrained vs unbounded computedWrite
      const cKeyed = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({
          computedWrite: cwVal,
          computedWriteKey: D.concrete('foo', 'string'),
        }),
      });
      const cUnboundedKey = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({
          computedWrite: cwVal,
        }),
      });
      const jKey1 = D.joinObject(cKeyed, cUnboundedKey, null, null, null, null);
      const jKey2 = D.joinObject(cUnboundedKey, cKeyed, null, null, null, null);
      assert(!jKey1.meta.computedWriteKey && !jKey2.meta.computedWriteKey,
        'joinObject must drop computedWriteKey when either side has unbounded computedWrite');
      assert(D.objectCellLeq(cKeyed, jKey1, null), 'cKeyed <= join(cKeyed, cUnboundedKey)');
      assert(D.objectCellLeq(cUnboundedKey, jKey1, null), 'cUnboundedKey <= join(cKeyed, cUnboundedKey)');
      assert(D.objectCellLeq(cKeyed, jKey2, null), 'cKeyed <= join(cUnboundedKey, cKeyed)');
      assert(D.objectCellLeq(cUnboundedKey, jKey2, null), 'cUnboundedKey <= join(cUnboundedKey, cKeyed)');
      assert(!D.objectCellLeq(cUnboundedKey, cKeyed, null), 'unbounded computedWriteKey must NOT be <= keyed');

      // 2. protoOpaque: constrained vs unbounded protoUnknown
      const cProtoOpq = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.create(null)),
        protoUnknown: true,
        meta: Object.freeze({
          protoOpaque: Object.freeze(Object.assign({}, D.opaque([], null), { jsonDecoded: true })),
        }),
      });
      const cProtoUnb = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.create(null)),
        protoUnknown: true,
      });
      const jProto = D.joinObject(cProtoOpq, cProtoUnb, null, null, null, null);
      assert(!(jProto.meta && jProto.meta.protoOpaque),
        'joinObject must drop protoOpaque when joined with unbounded protoUnknown');
      assert(D.objectCellLeq(cProtoOpq, jProto, null), 'cProtoOpq <= join(cProtoOpq, cProtoUnb)');
      assert(D.objectCellLeq(cProtoUnb, jProto, null), 'cProtoUnb <= join(cProtoOpq, cProtoUnb)');
      assert(!D.objectCellLeq(cProtoUnb, cProtoOpq, null), 'unbounded protoUnknown must NOT be <= protoOpaque');

      // 3. cwCallableTracked / cwCallableKey: tracked vs untracked computedWrite
      const cCallTrk = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({
          computedWrite: cwVal,
          cwCallableTracked: D.concrete(true, 'boolean'),
          cwCallableKey: D.concrete('fn', 'string'),
        }),
      });
      const jCall = D.joinObject(cCallTrk, cUnboundedKey, null, null, null, null);
      assert(!jCall.meta.cwCallableTracked && !jCall.meta.cwCallableKey,
        'joinObject must drop cwCallableTracked/cwCallableKey against untracked computedWrite');
      assert(D.objectCellLeq(cCallTrk, jCall, null), 'cCallTrk <= join');
      assert(D.objectCellLeq(cUnboundedKey, jCall, null), 'cUnboundedKey <= join');
      assert(!D.objectCellLeq(cUnboundedKey, cCallTrk, null), 'untracked computedWrite must NOT be <= cwCallableTracked');
    },
  },
  {
    name: 'widen and typeNames: Disj[OneOf, O:String:notMatchRe] is widen-idempotent and join(jsonDecoded, NON_CALLABLE) preserves non-callability',
    fn: () => {
      const nmr = Object.freeze({ source: '^$|[^0-9]', flags: '' });
      assertEqual(D.notMatchReExcludesLiteral(nmr, '__proto__'), true);
      assertEqual(D.notMatchReExcludesLiteral(nmr, '42'), false);

      const one = D.oneOf(['toString', 'valueOf'], 'string');
      const numStr = Object.freeze(Object.assign({}, D.opaque([], 'String'), { notMatchRe: nmr }));
      const disj = D.disjunct([one, numStr]);
      const wSelf = D.widen(disj, disj);
      assert(D.equals(wSelf, disj), 'widen(Disj[OneOf, O:String:NMR], self) must be strictly idempotent');

      // Widening with a matching numeric string literal absorbs into the NMR opaque without collapsing.
      const wNum = D.widen(disj, D.concrete('123', 'string'));
      assertEqual(wNum.kind, 'disjunct', 'widening with non-excluded numeric literal keeps Disj[OneOf, O:String:NMR]');
      assert(D.leq(disj, wNum) && D.leq(D.concrete('123', 'string'), wNum), 'widen upper-bound axiom holds');

      // Widening with an excluded literal outside OneOf collapses soundly.
      const wExcl = D.widen(disj, D.concrete('__proto__', 'string'));
      assertEqual(wExcl.kind, 'opaque', 'widening with excluded literal outside OneOf must collapse to String opaque');
      assert(!wExcl.notMatchRe, 'collapsed String opaque must drop notMatchRe');
      assert(D.leq(disj, wExcl) && D.leq(D.concrete('__proto__', 'string'), wExcl), 'collapsed widen upper-bound axiom holds');

      // Joining untyped jsonDecoded with NON_CALLABLE jsonOrProto preserves non-callability and satisfies leq.
      const jd = Object.freeze(Object.assign({}, D.opaque([], null, null, new Set(['argv'])), { jsonDecoded: true }));
      const nonCallTypes = D.freezeSet(new Set(['Object', 'Array', 'String', 'Number', 'Boolean', 'null', 'undefined']));
      const jpNonCall = D.withTypeNames(
        Object.freeze(Object.assign({}, D.opaque([], null), { jsonOrProto: true, noStringProto: true })),
        nonCallTypes
      );
      const j = D.join(jd, jpNonCall);
      assert(j.typeNames && !j.typeNames.has('Function'), 'join(jsonDecoded, NON_CALLABLE) must stay non-callable');
      assert(j.typeNames.has('Object') && j.typeNames.has('undefined') && j.typeNames.has('null'),
        'join(jsonDecoded, NON_CALLABLE) must keep full non-callable type set');
      assert(D.leq(jd, j), 'untyped jsonDecoded <= join(jd, jpNonCall)');
      assert(D.leq(jpNonCall, j), 'jpNonCall <= join(jd, jpNonCall)');
    },
  },
];

module.exports = { tests };
