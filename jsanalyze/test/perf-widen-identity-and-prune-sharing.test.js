// Behavioral tests for Wave 8W-b widening/join reference-identity fast paths,
// template-based HAMT pruning, batched register writes, and widening convergence.
'use strict';

const api = require('../src/index.js');
const D = require('../src/domain.js');
const DR = require('../src/domain/dense-rel.js');
const HAMT = require('../src/domain/hamt.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'denseRel join preserves exact reference identity on unchanged maps',
    fn() {
      const v0 = D.concrete('x', 'string');
      let s1 = D.createState();
      s1 = D.setDenseLenReg(s1, '%rLen', 'O:a:1', 0);
      s1 = D.setDenseElem(s1, 'O:a:1|%rI', v0, ['%rI', '%rEl'], ['O:a:1'], false);
      s1 = D.setDensePrefix(s1, 'O:a:1', '%rOut');
      const dr1 = s1.denseRel;

      // Joining identical denseRel returns the exact reference.
      assert(DR.joinDenseRel(dr1, dr1) === dr1, 'identical join must preserve identity');

      // Joining a subset denseRel with a superset (extra keys on other side) preserves subset by identity.
      const s2 = D.setDenseElem(s1, 'O:a:2|%rJ', v0, ['%rJ', '%rEl2'], ['O:a:2'], false);
      const dr2 = s2.denseRel;
      assert(DR.joinDenseRel(dr1, dr2) === dr1, 'subset a must be returned by identity');
      assert(DR.joinDenseRel(dr2, dr1) === dr1, 'subset b must be returned by identity');

      // Joining when elem map has a matching subset preserves elem sub-map identity.
      const s3 = D.setDensePrefix(s1, 'O:a:2', '%rOut2');
      const dr3 = s3.denseRel;
      assert(DR.joinDenseRel(dr1, dr3) === dr1, 'shared prefix subset preserves a identity');
      assert(DR.joinDenseRel(dr3, dr1) === dr1, 'shared prefix subset preserves b identity');
    },
  },
  {
    name: 'domain join and widen preserve reference identity for intervals, plain opaques, oneOf, and sanitizedFor',
    fn() {
      const locA = { file: 'a.js', line: 1, col: 0, pos: 0 };
      const locB = { file: 'a.js', line: 2, col: 0, pos: 10 };

      // Interval join & widen identity.
      const ivInf = D.interval(0, Infinity, [locA], null, true);
      const c5 = D.concrete(5, 'number', [locB]);
      assert(D.join(ivInf, c5) === ivInf, 'join(interval(0..Inf), 5) returns interval by identity');
      assert(D.join(c5, ivInf) === ivInf, 'join(5, interval(0..Inf)) returns interval by identity');
      const c0 = D.concrete(0, 'number', [locA]);
      assert(D.widen(c0, ivInf) === ivInf, 'widen(0, interval(0..Inf)) reuses widened b interval by identity');

      // OneOf join identity.
      const oo = D.oneOf(['a', 'b'], 'string', [locA]);
      const ca = D.concrete('a', 'string', [locB]);
      assert(D.join(oo, ca) === oo, 'join(oneOf("a"|"b"), "a") returns oneOf by identity');
      assert(D.join(ca, oo) === oo, 'join("a", oneOf("a"|"b")) returns oneOf by identity');

      // Plain Opaque('String') + sanitizedFor set identity on join & widen.
      const san1 = D.freezeSet(['atom']);
      const san2 = D.freezeSet(['atom']);
      const lbl = D.freezeSet(['url']);
      const op1 = D.withSanitizedFor(D.opaque([1], 'String', [locA], lbl), san1);
      const op2 = D.withSanitizedFor(D.opaque([1], 'String', [locA], lbl), san2);
      const joinedOp = D.join(op1, op2);
      assert(joinedOp === op1, 'join of equal plain Opaque(String) with distinct equal sanitizedFor Sets reuses op1');
      assert(joinedOp.sanitizedFor === san1, 'merged sanitizedFor preserves existing frozen Set identity');
      const widenedOp = D.widen(op1, op2);
      assert(widenedOp === op1, 'widen of equal plain Opaque(String) reuses op1 by identity');

      // Plain Opaque('Error') subsuming a Disjunct of error subtypes on widen.
      const db = api.defaultTypeDB;
      const errOp = D.opaque([], 'Error', [locA]);
      const errDisj = D.disjunct([
        D.opaque([], 'TypeError', [locB]),
        D.opaque([], 'RangeError', [locB]),
      ]);
      assert(D.widen(errOp, errDisj, db) === errOp, 'widen(Opaque(Error), TypeError|RangeError) reuses Opaque(Error) by identity');
    },
  },
  {
    name: 'overlayPruneKeys with templateOverlay preserves HAMT sharing and never leaks dead keys',
    fn() {
      const keepSet = new Set(['%r1', '%r2', '%r3', '%r4']);
      const v1 = D.concrete(1, 'number');
      const v2 = D.concrete(2, 'number');
      const v3 = D.concrete(3, 'number');
      const v4 = D.concrete(4, 'number');
      const v5 = D.concrete(5, 'number');

      const baseMap = new Map([['%r1', v1], ['%r2', v2], ['%r3', v3]]);
      for (let i = 0; i < 20; i++) baseMap.set('%dead' + i, v5);
      const ov1 = HAMT.overlayFromMap(baseMap);
      const tmpl = HAMT.overlayPruneKeys(ov1, keepSet, null);
      assertEqual(HAMT.overlaySize(tmpl), 3);
      assertEqual(HAMT.overlayGetRaw(tmpl, '%r1'), v1);
      assertEqual(HAMT.overlayGetRaw(tmpl, '%dead0'), undefined);

      // Same live values plus different dead keys -> exact template identity returned.
      const map2 = new Map([['%r1', v1], ['%r2', v2], ['%r3', v3]]);
      for (let i = 0; i < 25; i++) map2.set('%otherDead' + i, v4);
      const ov2 = HAMT.overlayFromMap(map2);
      const pruned2 = HAMT.overlayPruneKeys(ov2, keepSet, tmpl);
      assert(pruned2 === tmpl, 'equal live keys with template must return templateOverlay by identity');

      // Modified live key + added live key + deleted live key -> exact pruned result, zero dead leaks.
      const map3 = new Map([['%r1', v1], ['%r2', v5], ['%r4', v4]]);
      for (let i = 0; i < 25; i++) map3.set('%tmp' + i, v3);
      const ov3 = HAMT.overlayFromMap(map3);
      const pruned3 = HAMT.overlayPruneKeys(ov3, keepSet, tmpl);
      assertEqual(HAMT.overlaySize(pruned3), 3);
      assertEqual(HAMT.overlayGetRaw(pruned3, '%r1'), v1);
      assertEqual(HAMT.overlayGetRaw(pruned3, '%r2'), v5);
      assertEqual(HAMT.overlayGetRaw(pruned3, '%r3'), undefined);
      assertEqual(HAMT.overlayGetRaw(pruned3, '%r4'), v4);
      assertEqual(HAMT.overlayGetRaw(pruned3, '%tmp0'), undefined);
    },
  },
  {
    name: 'setRegsBatch matches sequential setReg semantics including dynIdx and denseRel invalidation',
    fn() {
      let s0 = D.createState();
      const v0 = D.concrete(0, 'number');
      const v1 = D.concrete(1, 'number');
      const v2 = D.concrete(2, 'number');
      s0 = D.setReg(s0, '%rIdx', v0);
      s0 = D.setReg(s0, '%rKeep', v1);
      s0 = D.setDenseLenReg(s0, '%rLen', 'O:a:1', 0);
      s0 = D.setDenseElem(s0, 'O:a:1|%rIdx', v1, ['%rIdx', '%rEl'], ['O:a:1'], false);
      s0 = D.setDynIdx(s0, 'O:a:1|%rIdx', {
        val: v1,
        objIds: ['O:a:1'],
        coveredObjIds: ['O:a:1'],
        partial: false,
        regs: ['%rIdx', '%rEl'],
        cells: [],
        aliasReg: '%rEl',
      });

      const seq = D.setReg(D.setReg(s0, '%rIdx', v2), '%rNew', v1);
      const batch = D.setRegsBatch(s0, new Map([['%rIdx', v2], ['%rNew', v1]]), false);

      assertEqual(D.getReg(batch, '%rIdx'), v2);
      assertEqual(D.getReg(batch, '%rNew'), v1);
      assertEqual(D.getReg(batch, '%rKeep'), v1);
      assertEqual(batch.dynIdx, seq.dynIdx);
      assert(batch.denseRel && seq.denseRel, 'unrelated denseRel entries survive');
      assertEqual(JSON.stringify(batch.denseRel.elem), JSON.stringify(seq.denseRel.elem));
      assertEqual(batch.denseRel.elem['O:a:1|%rIdx'].elemRegs.join(','), '%rEl');
      assertEqual(batch.denseRel.lenReg['%rLen'].objId, 'O:a:1');
    },
  },
  {
    name: 'latchJoin and wideningJoin with allowFormulaDrop preserve taint and safe branch precision',
    async fn() {
      const code = [
        'function scan(arr, mode, user) {',
        '  let out = "";',
        '  let clean = "safe";',
        '  let i = 0;',
        '  while (i < arr.length) {',
        '    i++;',
        '    if (mode === "a") { out += user; continue; }',
        '    if (mode === "b") { out += "x"; continue; }',
        '    clean = "still-safe";',
        '  }',
        '  document.getElementById("a").innerHTML = out;',
        '  document.getElementById("b").innerHTML = clean;',
        '}',
        'scan(window.items, location.search, location.hash);',
      ].join('\n');
      const trace = await api.analyze(code);
      assert(trace.taintFlows.length >= 1, 'tainted loop latch must propagate flow');
      assert(trace.taintFlows.every(f => f.sink && f.sink.prop === 'innerHTML'), 'flow hits innerHTML');
      assertEqual(trace.taintFlows.length, 1, 'clean variable must remain untainted');
    },
  },
];

module.exports = { tests };
