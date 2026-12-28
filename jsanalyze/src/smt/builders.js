// smt/builders.js — SMT-LIB2 formula constructors, boolean algebra, path deltas, and declarations.
//
// Strictly iterative, catch-free.

'use strict';

const {
  quoteName, mergeSorts, sortOf, isUpgradableBareSym, resolveOperandSorts,
  concreteTruthiness, _AST_TRUE, _AST_FALSE, _AST_ZERO, _AST_EMPTY,
  _notHashOf, astOf, astHash, astEquals, _mkFormula, mkWitnessOnly, toBoolAst,
} = require('./ast.js');

// --- Public formula constructors ---------------------------------------

function mkSym(name, sort) {
  const s = sort || 'Int';
  const sorts = Object.create(null);
  sorts[name] = s;
  const quoted = quoteName(name);
  const ast = { sym: quoted.slice(1, -1), piped: true };
  return _mkFormula(ast, sorts, s === 'Bool', {
    symName: name,
    stringResult: s === 'String',
  });
}

const EMPTY_SORTS = Object.freeze(Object.create(null));

// Pre-interned immutable constant formulas for the overwhelmingly common
// concrete values (`true`, `false`, `null`, `undefined`, `""`, small integers)
// so hot transfer/refinement paths avoid allocating & freezing fresh Formula
// records on every constant.
const _CONST_TRUE = _mkFormula(_AST_TRUE, EMPTY_SORTS, true, { value: { kind: 'bool', val: true } });
const _CONST_FALSE = _mkFormula(_AST_FALSE, EMPTY_SORTS, true, { value: { kind: 'bool', val: false } });
const _CONST_EMPTY = _mkFormula(_AST_EMPTY, EMPTY_SORTS, false, { value: { kind: 'str', val: '' }, stringResult: true });
const _CONST_NULL = _mkFormula(_AST_FALSE, EMPTY_SORTS, true, { value: { kind: 'null', val: null }, incompatible: true });
const _CONST_UNDEF = _mkFormula(_AST_FALSE, EMPTY_SORTS, true, { value: { kind: 'undef', val: undefined }, incompatible: true });
const _CONST_SMALL_INTS = new Map();
for (let _ci = -1; _ci <= 64; _ci++) {
  _CONST_SMALL_INTS.set(_ci, _mkFormula(_ci === 0 ? _AST_ZERO : { int: _ci }, EMPTY_SORTS, false, {
    value: { kind: 'int', val: _ci },
  }));
}

function mkConst(value) {
  if (typeof value === 'boolean') {
    return value ? _CONST_TRUE : _CONST_FALSE;
  }
  if (typeof value === 'number') {
    if (!Number.isSafeInteger(value)) {
      return _mkFormula(_AST_ZERO, EMPTY_SORTS, false, {
        value: { kind: 'num', val: value },
        incompatible: true,
      });
    }
    if (value >= -1 && value <= 64 && !Object.is(value, -0)) {
      return _CONST_SMALL_INTS.get(value);
    }
    return _mkFormula(value === 0 ? _AST_ZERO : { int: value }, EMPTY_SORTS, false, {
      value: { kind: 'int', val: value },
    });
  }
  if (typeof value === 'string') {
    if (value === '') return _CONST_EMPTY;
    return _mkFormula({ lit: value }, EMPTY_SORTS, false, {
      value: { kind: 'str', val: value },
      stringResult: true,
    });
  }
  if (value === null) return _CONST_NULL;
  if (value === undefined) return _CONST_UNDEF;
  if (typeof value === 'bigint') {
    return _mkFormula(_AST_ZERO, EMPTY_SORTS, false, {
      value: { kind: 'bigint', val: value },
      incompatible: true,
    });
  }
  return _mkFormula(_AST_TRUE, EMPTY_SORTS, true, {
    value: { kind: 'other', val: value },
    incompatible: true,
  });
}

// General AST-first custom-operator formula builder (e.g. `js.toLowerCase`,
// `js.trim`, `js.atob`, `js.urlProtocol`, `js.decodeURIComponent`).
function mkApp(op, argFormulas, opts) {
  const args = [];
  let sorts = Object.create(null);
  let incompat = false;
  let witnessOnly = false;
  for (let i = 0; i < argFormulas.length; i++) {
    const f = argFormulas[i];
    if (!f) return null;
    if (f.incompatible) incompat = true;
    if (f.witnessOnly) witnessOnly = true;
    const merged = mergeSorts(sorts, f.sorts);
    sorts = merged.sorts;
    if (merged.conflict) incompat = true;
    args.push(astOf(f));
  }
  const o = opts || {};
  return _mkFormula({ op, args }, sorts, !!o.isBool, {
    stringResult: !!o.stringResult,
    incompatible: incompat || !!o.incompatible,
    witnessOnly: witnessOnly || !!o.witnessOnly,
  });
}

function toBoolFormula(o) {
  if (!o) return null;
  if (o.isBool) return o;
  if (o.value) return mkConst(concreteTruthiness(o.value));
  const b = toBoolAst(o);
  return _mkFormula(b, o.sorts, true, {
    incompatible: !!o.incompatible,
    witnessOnly: !!o.witnessOnly,
  });
}

function mkNot(o) {
  if (!o) return null;
  if (o.value) return mkConst(!concreteTruthiness(o.value));
  const b = toBoolAst(o);
  const incompat = !!o.incompatible;
  const witnessOnly = !!o.witnessOnly;
  // Double-negation elimination: `(not (not X))` ≡ `X` for boolean ASTs.
  if (b && b.op === 'not' && b.args && b.args.length === 1) {
    return _mkFormula(b.args[0], o.sorts, true, { incompatible: incompat, witnessOnly });
  }
  return _mkFormula(
    { op: 'not', args: [b] },
    o.sorts,
    true,
    { incompatible: incompat, witnessOnly }
  );
}

// Extract the residual conjunction `delta` such that `extPath ≡ basePath ∧ delta`.
// Returns `{ ok: true, delta }` (with `delta === null` when `extPath ≡ basePath`),
// or `{ ok: false, delta: null }` when `extPath` is not a conjunction extension of `basePath`.
function extractPathDelta(basePath, extPath) {
  if (!extPath) return basePath ? { ok: false, delta: null } : { ok: true, delta: null };
  if (!basePath) return { ok: true, delta: extPath };
  if (extPath === basePath) return { ok: true, delta: null };
  const ta = astOf(basePath);
  const tb = astOf(extPath);
  if (!ta || !tb) return { ok: false, delta: null };
  if (astEquals(ta, tb)) return { ok: true, delta: null };
  const collectConj = (node, out) => {
    const stk = [node];
    while (stk.length > 0) {
      const n = stk.pop();
      if (n && n.op === 'and' && Array.isArray(n.args)) {
        for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
      } else if (n) {
        out.push(n);
      }
    }
  };
  const ca = [];
  const cb = [];
  collectConj(ta, ca);
  collectConj(tb, cb);
  if (cb.length < ca.length) return { ok: false, delta: null };
  const matched = new Array(cb.length).fill(false);
  for (let i = 0; i < ca.length; i++) {
    let found = false;
    for (let j = 0; j < cb.length; j++) {
      if (!matched[j] && astEquals(ca[i], cb[j])) {
        matched[j] = true;
        found = true;
        break;
      }
    }
    if (!found) return { ok: false, delta: null };
  }
  const rest = [];
  for (let j = 0; j < cb.length; j++) {
    if (!matched[j]) rest.push(cb[j]);
  }
  if (rest.length === 0) return { ok: true, delta: null };
  const deltaAst = rest.length === 1 ? rest[0] : { op: 'and', args: rest };
  const delta = _formulaFromAstSubset(deltaAst, extPath);
  return { ok: true, delta };
}

function _formulaFromAstSubset(subAst, srcFormula) {
  const usedSyms = new Set();
  const walkSyms = (n) => {
    if (!n) return;
    if (n.sym !== undefined) { usedSyms.add(n.sym); return; }
    if (n.args) for (let i = 0; i < n.args.length; i++) walkSyms(n.args[i]);
  };
  walkSyms(subAst);
  const subSorts = Object.create(null);
  if (srcFormula && srcFormula.sorts && usedSyms.size > 0) {
    for (const s of usedSyms) {
      if (Object.prototype.hasOwnProperty.call(srcFormula.sorts, s)) {
        subSorts[s] = srcFormula.sorts[s];
      }
    }
    if (Object.keys(subSorts).length < usedSyms.size) {
      for (const k in srcFormula.sorts) {
        const q = quoteName(k).slice(1, -1);
        if (usedSyms.has(q)) subSorts[k] = srcFormula.sorts[k];
      }
    }
  }
  return _mkFormula(subAst, subSorts, true, {
    incompatible: !!(srcFormula && srcFormula.incompatible),
    witnessOnly: !!(srcFormula && srcFormula.witnessOnly),
  });
}

// Factor out top-level `and`-conjuncts shared by both `pathA` and `pathB`,
// returning `{ diffA, diffB }` where `pathA ≡ common ∧ diffA` and
// `pathB ≡ common ∧ diffB`. Under the joined path `common ∧ (diffA ∨ diffB)`,
// `ite(pathA, da, db) ≡ ite(diffA, da, db)`, preventing outer caller path
// conjuncts from leaking into joined heap-cell `ite` formulas.
function diffPathPrefix(pathA, pathB) {
  if (!pathA || !pathB || pathA === pathB) return { diffA: null, diffB: null };
  const ta = astOf(pathA);
  const tb = astOf(pathB);
  if (!ta || !tb) return { diffA: pathA, diffB: pathB };
  if (astEquals(ta, tb)) return { diffA: null, diffB: null };
  const collectConj = (node, out) => {
    const stk = [node];
    while (stk.length > 0) {
      const n = stk.pop();
      if (n && n.op === 'and' && Array.isArray(n.args)) {
        for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
      } else if (n) {
        out.push(n);
      }
    }
  };
  const ca = [];
  const cb = [];
  collectConj(ta, ca);
  collectConj(tb, cb);
  const matchedA = new Uint8Array(ca.length);
  const matchedB = new Uint8Array(cb.length);
  let shared = 0;
  for (let i = 0; i < ca.length; i++) {
    for (let j = 0; j < cb.length; j++) {
      if (!matchedB[j] && astEquals(ca[i], cb[j])) {
        matchedA[i] = 1;
        matchedB[j] = 1;
        shared++;
        break;
      }
    }
  }
  if (shared === 0) return { diffA: pathA, diffB: pathB };
  const remA = [];
  for (let i = 0; i < ca.length; i++) if (!matchedA[i]) remA.push(ca[i]);
  const remB = [];
  for (let j = 0; j < cb.length; j++) if (!matchedB[j]) remB.push(cb[j]);
  const diffA = remA.length === 0
    ? null
    : _formulaFromAstSubset(remA.length === 1 ? remA[0] : { op: 'and', args: remA }, pathA);
  const diffB = remB.length === 0
    ? null
    : _formulaFromAstSubset(remB.length === 1 ? remB[0] : { op: 'and', args: remB }, pathB);
  return { diffA, diffB };
}

function mkAnd(a, b) {
  if (!a) return b;
  if (!b) return a;
  if (a.value) {
    if (concreteTruthiness(a.value)) return b;
    return a.value.kind === 'bool' ? a : mkConst(false);
  }
  if (b.value) {
    if (concreteTruthiness(b.value)) return a;
    return b.value.kind === 'bool' ? b : mkConst(false);
  }
  const { sorts, conflict } = mergeSorts(a.sorts, b.sorts);
  const ta = toBoolAst(a);
  const tb = toBoolAst(b);
  const incompat = !!(a.incompatible || b.incompatible || conflict);
  const witnessOnly = !!(a.witnessOnly || b.witnessOnly);
  if (!incompat) {
    if (astEquals(ta, tb)) return _mkFormula(ta, sorts, true, { witnessOnly });
    if ((ta.op === 'not' && ta.args && ta.args.length === 1 && astEquals(ta.args[0], tb)) ||
        (tb.op === 'not' && tb.args && tb.args.length === 1 && astEquals(tb.args[0], ta))) {
      return witnessOnly ? mkWitnessOnly(mkConst(false)) : mkConst(false);
    }
    // Check top-level conjuncts of `ta` against `tb` (and vice versa) so
    // `(and A B) ∧ A ≡ (and A B)` and `(and A B) ∧ (not A) ≡ false` fold
    // immediately on Layer 2 without spawning redundant or dead path variants.
    const collectConj = (node, out) => {
      const stk = [node];
      while (stk.length > 0) {
        const n = stk.pop();
        if (n && n.op === 'and' && Array.isArray(n.args)) {
          for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
        } else if (n) {
          out.push(n);
        }
      }
    };
    const isNegOf = (x, y) =>
      (x.op === 'not' && x.args && x.args.length === 1 && astEquals(x.args[0], y)) ||
      (y.op === 'not' && y.args && y.args.length === 1 && astEquals(y.args[0], x));
    // Strip tautological `(or X (not X))` conjuncts so `(and (or P (not P)) Q)` ≡ `Q`.
    const isTautOr = (n) => !!(n && n.op === 'or' && Array.isArray(n.args) && n.args.length === 2 &&
      isNegOf(n.args[0], n.args[1]));
    if (isTautOr(ta) && !isTautOr(tb)) return _mkFormula(tb, sorts, true, { witnessOnly });
    if (isTautOr(tb) && !isTautOr(ta)) return _mkFormula(ta, sorts, true, { witnessOnly });
    const extractEqTermLit = (node) => {
      if (!node || node.op !== '=' || !Array.isArray(node.args) || node.args.length !== 2) return null;
      const a0 = node.args[0];
      const a1 = node.args[1];
      const a0Lit = !!(a0 && Object.prototype.hasOwnProperty.call(a0, 'lit'));
      const a1Lit = !!(a1 && Object.prototype.hasOwnProperty.call(a1, 'lit'));
      if (a1Lit && !a0Lit) return { term: a0, lit: a1.lit };
      if (a0Lit && !a1Lit) return { term: a1, lit: a0.lit };
      return null;
    };
    // Exact concrete-literal equality propagation across conjuncts: detects
    // contradictions (`(= t l1) ∧ (= t l2)` with `l1 ≠ l2`, `(= t l) ∧ ¬(= t l)`,
    // and `str.contains`/`prefixof`/`suffixof` contradicting `(= t s)`) and
    // drops strictly implied conjuncts (`¬(= t l2)` when `(= t l1)` with `l1 ≠ l2`,
    // or satisfied string predicates) without invoking Z3.
    const simplifyEqLitConjuncts = (conjuncts) => {
      if (conjuncts.length < 2) return null;
      let eqMap = null;
      let dropMask = null;
      for (let i = 0; i < conjuncts.length; i++) {
        const pair = extractEqTermLit(conjuncts[i]);
        if (!pair) continue;
        if (typeof pair.lit === 'number' && Number.isNaN(pair.lit)) continue;
        if (!eqMap) eqMap = new Map();
        const th = astHash(pair.term);
        let bucket = eqMap.get(th);
        let found = false;
        if (bucket) {
          for (let bi = 0; bi < bucket.length; bi++) {
            if (astEquals(bucket[bi].term, pair.term)) {
              if (typeof bucket[bi].lit === typeof pair.lit && bucket[bi].lit !== pair.lit) {
                return { unsat: true, kept: null };
              }
              if (bucket[bi].lit === pair.lit) {
                if (!dropMask) dropMask = new Uint8Array(conjuncts.length);
                dropMask[i] = 1;
              }
              found = true;
              break;
            }
          }
        } else {
          bucket = [];
          eqMap.set(th, bucket);
        }
        if (!found) bucket.push(pair);
      }
      if (!eqMap) return null;
      const lookupLit = (node) => {
        if (!node) return null;
        const bucket = eqMap.get(astHash(node));
        if (!bucket) return null;
        for (let bi = 0; bi < bucket.length; bi++) {
          if (astEquals(bucket[bi].term, node)) return bucket[bi];
        }
        return null;
      };
      for (let i = 0; i < conjuncts.length; i++) {
        if (dropMask && dropMask[i]) continue;
        let c = conjuncts[i];
        if (!c) continue;
        let negated = false;
        if (c.op === 'not' && Array.isArray(c.args) && c.args.length === 1) {
          negated = true;
          c = c.args[0];
        }
        if (!c || !Array.isArray(c.args) || c.args.length !== 2) continue;
        if (negated && c.op === '=') {
          const pair = extractEqTermLit(c);
          if (pair) {
            const bound = lookupLit(pair.term);
            if (bound && typeof bound.lit === typeof pair.lit) {
              if (bound.lit === pair.lit) return { unsat: true, kept: null };
              if (!dropMask) dropMask = new Uint8Array(conjuncts.length);
              dropMask[i] = 1;
            }
          }
        } else if (c.op === 'str.contains') {
          const hay = c.args[0];
          const ndl = c.args[1];
          if (ndl && typeof ndl.lit === 'string') {
            const bound = lookupLit(hay);
            if (bound && typeof bound.lit === 'string') {
              const holds = bound.lit.indexOf(ndl.lit) !== -1;
              if (negated ? holds : !holds) return { unsat: true, kept: null };
              if (!dropMask) dropMask = new Uint8Array(conjuncts.length);
              dropMask[i] = 1;
            }
          }
        } else if (c.op === 'str.prefixof') {
          const pref = c.args[0];
          const hay = c.args[1];
          if (pref && typeof pref.lit === 'string') {
            const bound = lookupLit(hay);
            if (bound && typeof bound.lit === 'string') {
              const holds = bound.lit.startsWith(pref.lit);
              if (negated ? holds : !holds) return { unsat: true, kept: null };
              if (!dropMask) dropMask = new Uint8Array(conjuncts.length);
              dropMask[i] = 1;
            }
          }
        } else if (c.op === 'str.suffixof') {
          const suf = c.args[0];
          const hay = c.args[1];
          if (suf && typeof suf.lit === 'string') {
            const bound = lookupLit(hay);
            if (bound && typeof bound.lit === 'string') {
              const holds = bound.lit.endsWith(suf.lit);
              if (negated ? holds : !holds) return { unsat: true, kept: null };
              if (!dropMask) dropMask = new Uint8Array(conjuncts.length);
              dropMask[i] = 1;
            }
          }
        }
      }
      if (!dropMask) return null;
      const kept = [];
      for (let i = 0; i < conjuncts.length; i++) {
        if (!dropMask[i]) kept.push(conjuncts[i]);
      }
      return { unsat: false, kept };
    };
    if (ta.op === 'and' || tb.op === 'and') {
      const ca = [];
      const cb = [];
      collectConj(ta, ca);
      collectConj(tb, cb);
      const caByHash = new Map();
      for (let i = 0; i < ca.length; i++) {
        const h = astHash(ca[i]);
        let bucket = caByHash.get(h);
        if (!bucket) { bucket = []; caByHash.set(h, bucket); }
        bucket.push(ca[i]);
      }
      const extraB = [];
      for (let j = 0; j < cb.length; j++) {
        const bj = cb[j];
        const bh = astHash(bj);
        // Contradiction check: `bj` is `(not x)` where `x ∈ ca`, or `(not bj) ∈ ca`.
        const negTargetH = (bj.op === 'not' && bj.args && bj.args.length === 1)
          ? astHash(bj.args[0])
          : _notHashOf(bh);
        const negBucket = caByHash.get(negTargetH);
        if (negBucket) {
          for (let i = 0; i < negBucket.length; i++) {
            if (isNegOf(negBucket[i], bj)) return witnessOnly ? mkWitnessOnly(mkConst(false)) : mkConst(false);
          }
        }
        // Duplicate check: `bj ∈ ca`.
        let dup = false;
        const eqBucket = caByHash.get(bh);
        if (eqBucket) {
          for (let i = 0; i < eqBucket.length; i++) {
            if (astEquals(eqBucket[i], bj)) { dup = true; break; }
          }
        }
        if (!dup) extraB.push(bj);
      }
      if (extraB.length === 0) return _mkFormula(ta, sorts, true, { witnessOnly });
      const simp = simplifyEqLitConjuncts(ca.concat(extraB));
      if (simp) {
        if (simp.unsat) return witnessOnly ? mkWitnessOnly(mkConst(false)) : mkConst(false);
        let cur = simp.kept[0];
        for (let k = 1; k < simp.kept.length; k++) {
          cur = { op: 'and', args: [cur, simp.kept[k]] };
        }
        return _mkFormula(cur, sorts, true, { witnessOnly });
      }
      if (extraB.length < cb.length) {
        let cur = ta;
        for (let j = 0; j < extraB.length; j++) {
          cur = { op: 'and', args: [cur, extraB[j]] };
        }
        return _mkFormula(cur, sorts, true, { witnessOnly });
      }
    } else {
      const simp = simplifyEqLitConjuncts([ta, tb]);
      if (simp) {
        if (simp.unsat) return witnessOnly ? mkWitnessOnly(mkConst(false)) : mkConst(false);
        return _mkFormula(simp.kept[0], sorts, true, { witnessOnly });
      }
    }
  }
  return _mkFormula({ op: 'and', args: [ta, tb] }, sorts, true, { incompatible: incompat, witnessOnly });
}

function mkOrMany(formulas) {
  if (!Array.isArray(formulas) || formulas.length === 0) return null;
  let sorts = Object.create(null);
  let incompat = false;
  let witnessOnly = false;
  const terms = [];
  const seenByHash = new Map();
  const stack = [];
  for (let fi = formulas.length - 1; fi >= 0; fi--) {
    const f = formulas[fi];
    if (!f) continue;
    if (f.value) {
      if (concreteTruthiness(f.value)) return f.value.kind === 'bool' ? f : mkConst(true);
      continue;
    }
    const merged = mergeSorts(sorts, f.sorts);
    sorts = merged.sorts;
    if (merged.conflict || f.incompatible) incompat = true;
    if (f.witnessOnly) witnessOnly = true;
    stack.push(toBoolAst(f));
  }
  if (stack.length === 0) {
    return witnessOnly ? _mkFormula(mkConst(false).ast, sorts, true, { witnessOnly: true }) : mkConst(false);
  }
  if (incompat) {
    let cur = stack[stack.length - 1];
    for (let i = stack.length - 2; i >= 0; i--) {
      cur = { op: 'or', args: [cur, stack[i]] };
    }
    return _mkFormula(cur, sorts, true, { incompatible: true, witnessOnly });
  }
  while (stack.length > 0) {
    const node = stack.pop();
    if (!node) continue;
    if (node.bool === true) return mkConst(true);
    if (node.bool === false) continue;
    if (node.op === 'or' && Array.isArray(node.args)) {
      for (let i = node.args.length - 1; i >= 0; i--) stack.push(node.args[i]);
      continue;
    }
    const nh = astHash(node);
    const negH = (node.op === 'not' && node.args && node.args.length === 1)
      ? astHash(node.args[0])
      : _notHashOf(nh);
    const negBucket = seenByHash.get(negH);
    if (negBucket) {
      for (let i = 0; i < negBucket.length; i++) {
        const prev = negBucket[i];
        if ((prev.op === 'not' && prev.args && prev.args.length === 1 && astEquals(prev.args[0], node)) ||
            (node.op === 'not' && node.args && node.args.length === 1 && astEquals(node.args[0], prev))) {
          return mkConst(true);
        }
      }
    }
    let dup = false;
    let eqBucket = seenByHash.get(nh);
    if (eqBucket) {
      for (let i = 0; i < eqBucket.length; i++) {
        if (astEquals(eqBucket[i], node)) { dup = true; break; }
      }
    }
    if (!dup) {
      terms.push(node);
      if (!eqBucket) { eqBucket = []; seenByHash.set(nh, eqBucket); }
      eqBucket.push(node);
    }
  }
  if (terms.length === 0) {
    return witnessOnly ? _mkFormula(mkConst(false).ast, sorts, true, { witnessOnly: true }) : mkConst(false);
  }
  if (terms.length === 1) return _mkFormula(terms[0], sorts, true, { witnessOnly });
  let cur = terms[0];
  for (let i = 1; i < terms.length; i++) {
    cur = { op: 'or', args: [cur, terms[i]] };
  }
  return _mkFormula(cur, sorts, true, { witnessOnly });
}

function mkOr(a, b) {
  if (!a) return b;
  if (!b) return a;
  if (a.value) {
    if (concreteTruthiness(a.value)) return a.value.kind === 'bool' ? a : mkConst(true);
    return b;
  }
  if (b.value) {
    if (concreteTruthiness(b.value)) return b.value.kind === 'bool' ? b : mkConst(true);
    return a;
  }
  if (!a.incompatible && !b.incompatible) {
    const aa = toBoolAst(a);
    const bb = toBoolAst(b);
    if (aa && bb && (
      (aa.op === 'not' && aa.args && aa.args.length === 1 && astEquals(aa.args[0], bb)) ||
      (bb.op === 'not' && bb.args && bb.args.length === 1 && astEquals(bb.args[0], aa))
    )) {
      return mkConst(true);
    }
  }
  return mkOrMany([a, b]);
}

function mkCmp(op, l, r) {
  if (!l || !r) return null;
  if (l.value && r.value && l.value.kind !== 'other' && r.value.kind !== 'other') {
    const lv = l.value.val;
    const rv = r.value.val;
    let ok;
    switch (op) {
      case '<':   ok = lv < rv; break;
      case '>':   ok = lv > rv; break;
      case '<=':  ok = lv <= rv; break;
      case '>=':  ok = lv >= rv; break;
      case '==':  ok = lv == rv; break;       // eslint-disable-line eqeqeq
      case '===': ok = lv === rv; break;
      case '!=':  ok = lv != rv; break;       // eslint-disable-line eqeqeq
      case '!==': ok = lv !== rv; break;
      default:    return null;
    }
    return mkConst(ok);
  }

  // `_indexOfZero` (from `indexOf(needle)`) and `_lastIndexOfZero` (from
  // `lastIndexOf(needle)`, marked `incompatible: true` so non-presence position
  // comparisons like `=== 2` stay soundly opaque) both lower exact presence
  // comparisons (`=== -1`, `<= -1`, `< 0`, `!== -1`, `> -1`, `>= 0`) to
  // `(not (str.contains h n))` / `(str.contains h n)`.
  let io = null;
  let cmpOp = op;
  let numVal = null;
  if (!r.incompatible && r.value && r.value.kind === 'int') {
    if (!l.incompatible && l._indexOfZero) {
      io = l._indexOfZero;
      numVal = r.value.val;
    } else if (l._lastIndexOfZero) {
      io = l._lastIndexOfZero;
      numVal = r.value.val;
    }
  } else if (!l.incompatible && l.value && l.value.kind === 'int') {
    if (!r.incompatible && r._indexOfZero) {
      io = r._indexOfZero;
      numVal = l.value.val;
    } else if (r._lastIndexOfZero) {
      io = r._lastIndexOfZero;
      numVal = l.value.val;
    }
    if (io !== null) {
      if (op === '<') cmpOp = '>';
      else if (op === '>') cmpOp = '<';
      else if (op === '<=') cmpOp = '>=';
      else if (op === '>=') cmpOp = '<=';
    }
  }
  if (io !== null && numVal !== null) {
    if (((cmpOp === '===' || cmpOp === '==' || cmpOp === '<=') && numVal === -1) ||
        (cmpOp === '<' && numVal === 0)) {
      const res = mkNot(mkContains(io.haystack, io.needle));
      return (l.witnessOnly || r.witnessOnly) ? mkWitnessOnly(res) : res;
    }
    if (((cmpOp === '!==' || cmpOp === '!=' || cmpOp === '>') && numVal === -1) ||
        (cmpOp === '>=' && numVal === 0)) {
      const res = mkContains(io.haystack, io.needle);
      return (l.witnessOnly || r.witnessOnly) ? mkWitnessOnly(res) : res;
    }
  }

  const isOrder = (op === '<' || op === '>' || op === '<=' || op === '>=');
  const isEq = (op === '==' || op === '===' || op === '!=' || op === '!==');
  if (!isOrder && !isEq) return null;

  let targetSort;
  if (isOrder) {
    targetSort = 'Int';
  } else {
    const ls = sortOf(l);
    const rs = sortOf(r);
    if (ls === rs) {
      targetSort = ls;
    } else if (isUpgradableBareSym(l) && !isUpgradableBareSym(r)) {
      targetSort = rs;
    } else if (isUpgradableBareSym(r) && !isUpgradableBareSym(l)) {
      targetSort = ls;
    } else {
      targetSort = ls;
    }
  }

  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: l, targetSort },
    { formula: r, targetSort },
  ]);

  let la = astOf(l);
  let ra = astOf(r);
  if (!incompatible && !witnessOnly && l.expr && l.expr === r.expr) {
    if (op === '==' || op === '===' || op === '<=' || op === '>=') return mkConst(true);
    if (op === '!=' || op === '!==' || op === '<' || op === '>') return mkConst(false);
  }
  // Exact SMT-LIB 2.6 / ECMA-262 string-replacement equality reduction:
  // For non-empty concrete string literals `p`, `r` and concrete `target`:
  // if `target` does not contain `r`, no replacement can have fired (since
  // `str.replace` / `str.replace_all` never re-scan replacement text):
  //   - if `target` contains `p`, `str.replace[_all](s, p, r) === target` is FALSE
  //   - otherwise, `str.replace[_all](s, p, r) === target` <=> `s === target`.
  if (!incompatible && isEq && targetSort === 'String') {
    const unwrapReplaceEq = (node, targetStr) => {
      let cur = node;
      let changed = false;
      while (cur && (cur.op === 'str.replace_all' || cur.op === 'str.replace') &&
             Array.isArray(cur.args) && cur.args.length === 3) {
        const pNode = cur.args[1];
        const rNode = cur.args[2];
        if (!pNode || typeof pNode.lit !== 'string' || pNode.lit.length === 0) break;
        if (!rNode || typeof rNode.lit !== 'string' || rNode.lit.length === 0) break;
        if (targetStr.indexOf(rNode.lit) !== -1) break;
        if (targetStr.indexOf(pNode.lit) !== -1) return { status: 'false', node: null };
        cur = cur.args[0];
        changed = true;
      }
      return changed ? { status: 'eq', node: cur } : null;
    };
    const isNeq = (op === '!=' || op === '!==');
    let red = null;
    let litSide = null;
    if (ra && typeof ra.lit === 'string' && la && (la.op === 'str.replace_all' || la.op === 'str.replace')) {
      red = unwrapReplaceEq(la, ra.lit);
      litSide = 'right';
    } else if (la && typeof la.lit === 'string' && ra && (ra.op === 'str.replace_all' || ra.op === 'str.replace')) {
      red = unwrapReplaceEq(ra, la.lit);
      litSide = 'left';
    }
    if (red) {
      if (red.status === 'false') {
        const res = mkConst(isNeq);
        return witnessOnly ? mkWitnessOnly(res) : res;
      }
      if (red.node && typeof red.node.lit === 'string') {
        const targetLit = litSide === 'right' ? ra.lit : la.lit;
        const res = mkConst(isNeq ? (red.node.lit !== targetLit) : (red.node.lit === targetLit));
        return witnessOnly ? mkWitnessOnly(res) : res;
      }
      if (litSide === 'right') la = red.node;
      else ra = red.node;
    }
  }
  if (op === '!=' || op === '!==') {
    return _mkFormula(
      { op: 'not', args: [{ op: '=', args: [la, ra] }] },
      sorts, true, { incompatible, witnessOnly }
    );
  }
  const smtOp = (op === '==' || op === '===') ? '=' : op;
  return _mkFormula({ op: smtOp, args: [la, ra] }, sorts, true, { incompatible, witnessOnly });
}

function coerceConcreteToString(f) {
  if (!f || !f.value) return f;
  if (f.value.kind === 'str') return f;
  if (f.value.kind === 'other' || f.value.kind === 'bigint') return f;
  return mkConst(String(f.value.val));
}

function mkConcat(l, r) {
  if (!l || !r) return null;
  const lc = coerceConcreteToString(l);
  const rc = coerceConcreteToString(r);
  if (lc.value && lc.value.kind === 'str' && rc.value && rc.value.kind === 'str') {
    return mkConst(lc.value.val + rc.value.val);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: lc, targetSort: 'String' },
    { formula: rc, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.++', args: [astOf(lc), astOf(rc)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkLength(s) {
  if (!s) return null;
  if (s.value && s.value.kind === 'str') return mkConst(s.value.val.length);
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula({ op: 'str.len', args: [astOf(s)] }, sorts, false, { incompatible, witnessOnly });
}

function mkContains(haystack, needle) {
  if (!haystack || !needle) return null;
  if (haystack.value && haystack.value.kind === 'str' &&
      needle.value && needle.value.kind === 'str') {
    return mkConst(haystack.value.val.indexOf(needle.value.val) >= 0);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: haystack, targetSort: 'String' },
    { formula: needle, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.contains', args: [astOf(haystack), astOf(needle)] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkPrefixOf(prefix, full) {
  if (!prefix || !full) return null;
  if (prefix.value && prefix.value.kind === 'str' &&
      full.value && full.value.kind === 'str') {
    return mkConst(full.value.val.indexOf(prefix.value.val) === 0);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: prefix, targetSort: 'String' },
    { formula: full, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.prefixof', args: [astOf(prefix), astOf(full)] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkSuffixOf(suffix, full) {
  if (!suffix || !full) return null;
  if (suffix.value && suffix.value.kind === 'str' &&
      full.value && full.value.kind === 'str') {
    const sv = suffix.value.val;
    const fv = full.value.val;
    return mkConst(fv.length >= sv.length && fv.slice(fv.length - sv.length) === sv);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: suffix, targetSort: 'String' },
    { formula: full, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.suffixof', args: [astOf(suffix), astOf(full)] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkInRe(s, reAst) {
  if (!s || !reAst) return null;
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.in_re', args: [astOf(s), reAst] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkSubstr(s, start, length) {
  if (!s || !start || !length) return null;
  if (s.value && s.value.kind === 'str' &&
      start.value && start.value.kind === 'int' &&
      length.value && length.value.kind === 'int') {
    const sv = s.value.val;
    const a = start.value.val;
    const len = length.value.val;
    if (a < 0 || len <= 0 || a >= sv.length) return mkConst('');
    return mkConst(sv.slice(a, a + len));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: start, targetSort: 'Int' },
    { formula: length, targetSort: 'Int' },
  ]);
  return _mkFormula(
    { op: 'str.substr', args: [astOf(s), astOf(start), astOf(length)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkAt(s, i) {
  if (!s || !i) return null;
  if (s.value && s.value.kind === 'str' &&
      i.value && i.value.kind === 'int') {
    return mkConst(s.value.val.charAt(i.value.val));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: i, targetSort: 'Int' },
  ]);
  return _mkFormula(
    { op: 'str.at', args: [astOf(s), astOf(i)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkIndexOf(haystack, needle, offset) {
  if (!haystack || !needle) return null;
  let off = offset || mkConst(0);
  if (off.value && off.value.kind === 'int' && off.value.val < 0) {
    off = mkConst(0);
  }
  if (haystack.value && haystack.value.kind === 'str' &&
      needle.value && needle.value.kind === 'str' &&
      off.value && off.value.kind === 'int') {
    return mkConst(haystack.value.val.indexOf(needle.value.val, off.value.val));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: haystack, targetSort: 'String' },
    { formula: needle, targetSort: 'String' },
    { formula: off, targetSort: 'Int' },
  ]);
  const hayAst = astOf(haystack);
  const needleAst = astOf(needle);
  const offAst = astOf(off);
  const offIsConcreteNonNeg = !!(off.value && off.value.kind === 'int' && off.value.val >= 0);
  const offIsConcreteZero = !!(off.value && off.value.kind === 'int' && off.value.val === 0);
  const effOffAst = offIsConcreteNonNeg
    ? offAst
    : { op: 'ite', args: [{ op: '<', args: [offAst, _AST_ZERO] }, _AST_ZERO, offAst] };
  const needleIsConcrete = !!(needle.value && needle.value.kind === 'str');
  const needleIsEmpty = needleIsConcrete && needle.value.val === '';
  const lenAst = { op: 'str.len', args: [hayAst] };

  let ast;
  if (needleIsEmpty) {
    // JS `s.indexOf("", off)` returns `Math.min(Math.max(0, off), s.length)`
    // (never -1), whereas SMT-LIB `(str.indexof s "" off)` returns -1 when `off > s.length`.
    const clampHi = { op: 'ite', args: [{ op: '>', args: [offAst, lenAst] }, lenAst, offAst] };
    ast = offIsConcreteNonNeg
      ? clampHi
      : { op: 'ite', args: [{ op: '<', args: [offAst, _AST_ZERO] }, _AST_ZERO, clampHi] };
  } else if (!needleIsConcrete && !offIsConcreteZero) {
    const emptyBranch = { op: 'ite', args: [{ op: '<', args: [effOffAst, lenAst] }, effOffAst, lenAst] };
    ast = {
      op: 'ite',
      args: [
        { op: '=', args: [needleAst, _AST_EMPTY] },
        emptyBranch,
        { op: 'str.indexof', args: [hayAst, needleAst, effOffAst] },
      ],
    };
  } else {
    ast = { op: 'str.indexof', args: [hayAst, needleAst, effOffAst] };
  }

  const extra = { incompatible, witnessOnly };
  if (!incompatible && offIsConcreteZero) {
    extra._indexOfZero = { haystack, needle };
  }
  return _mkFormula(ast, sorts, false, extra);
}

// `String.prototype.lastIndexOf(needle)` (no fromIndex): returns `-1` iff
// `!(str.contains haystack needle)`. Marked `incompatible: true` so exact
// position comparisons (`=== 2`) remain soundly opaque while presence checks
// (`=== -1` / `!== -1` / `< 0` / `>= 0`) lower cleanly in `mkCmp`.
function mkLastIndexOf(haystack, needle) {
  if (!haystack || !needle) return null;
  if (haystack.value && haystack.value.kind === 'str' &&
      needle.value && needle.value.kind === 'str') {
    return mkConst(haystack.value.val.lastIndexOf(needle.value.val));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: haystack, targetSort: 'String' },
    { formula: needle, targetSort: 'String' },
  ]);
  const extra = { incompatible: true, witnessOnly };
  if (!incompatible) {
    extra._lastIndexOfZero = { haystack, needle };
  }
  return _mkFormula(
    { op: 'js.lastIndexOf', args: [astOf(haystack), astOf(needle)] },
    sorts,
    false,
    extra
  );
}

function mkReplace(s, from, to) {
  if (!s || !from || !to) return null;
  if (s.value && s.value.kind === 'str' &&
      from.value && from.value.kind === 'str' &&
      to.value && to.value.kind === 'str') {
    const sv = s.value.val, fv = from.value.val, tv = to.value.val;
    const i = sv.indexOf(fv);
    return mkConst(i < 0 ? sv : sv.slice(0, i) + tv + sv.slice(i + fv.length));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: from, targetSort: 'String' },
    { formula: to, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.replace', args: [astOf(s), astOf(from), astOf(to)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkReplaceAll(s, from, to) {
  if (!s || !from || !to) return null;
  if (s.value && s.value.kind === 'str' &&
      from.value && from.value.kind === 'str' &&
      to.value && to.value.kind === 'str') {
    const fv = from.value.val;
    const sv = s.value.val;
    const tv = to.value.val;
    if (fv === '') {
      return mkConst(sv === '' ? tv : tv + sv.split('').join(tv) + tv);
    }
    return mkConst(sv.split(fv).join(tv));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: from, targetSort: 'String' },
    { formula: to, targetSort: 'String' },
  ]);
  // SMT-LIB `str.replace_all(s, "", r)` returns `s`, whereas JS `replaceAll("", r)`
  // inserts `r` between every code unit; require a concrete non-empty needle.
  const emptyOrSymNeedle = !(from.value && from.value.kind === 'str' && from.value.val !== '');
  return _mkFormula(
    { op: 'str.replace_all', args: [astOf(s), astOf(from), astOf(to)] },
    sorts, false, { stringResult: true, incompatible: incompatible || emptyOrSymNeedle, witnessOnly }
  );
}

function mkToLower(s) {
  if (!s) return null;
  if (s.value && s.value.kind === 'str') return mkConst(s.value.val.toLowerCase());
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'js.toLowerCase', args: [astOf(s)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkToUpper(s) {
  if (!s) return null;
  if (s.value && s.value.kind === 'str') return mkConst(s.value.val.toUpperCase());
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'js.toUpperCase', args: [astOf(s)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkIte(cond, thenF, elseF) {
  if (!cond || !thenF || !elseF) return null;
  if (cond.value) {
    return concreteTruthiness(cond.value) ? thenF : elseF;
  }
  if (thenF === elseF || (astEquals(astOf(thenF), astOf(elseF)) &&
      sortOf(thenF) === sortOf(elseF) &&
      !thenF.incompatible && !elseF.incompatible)) {
    return (cond.witnessOnly || thenF.witnessOnly || elseF.witnessOnly) ? mkWitnessOnly(thenF) : thenF;
  }
  if (thenF.value && thenF.value.kind === 'bool' &&
      elseF.value && elseF.value.kind === 'bool') {
    if (thenF.value.val === true && elseF.value.val === false) {
      if (cond.isBool) return cond;
      return _mkFormula(toBoolAst(cond), cond.sorts, true, {
        incompatible: !!cond.incompatible,
        witnessOnly: !!cond.witnessOnly,
      });
    }
    if (thenF.value.val === false && elseF.value.val === true) {
      return mkNot(cond);
    }
  }

  const ts = sortOf(thenF);
  const es = sortOf(elseF);
  let branchSort;
  if (ts === es) {
    branchSort = ts;
  } else if (isUpgradableBareSym(thenF) && !isUpgradableBareSym(elseF)) {
    branchSort = es;
  } else if (isUpgradableBareSym(elseF) && !isUpgradableBareSym(thenF)) {
    branchSort = ts;
  } else {
    branchSort = ts;
  }

  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: cond, targetSort: null },
    { formula: thenF, targetSort: branchSort },
    { formula: elseF, targetSort: branchSort },
  ]);

  return _mkFormula(
    { op: 'ite', args: [toBoolAst(cond), astOf(thenF), astOf(elseF)] },
    sorts, branchSort === 'Bool',
    { stringResult: branchSort === 'String', incompatible, witnessOnly }
  );
}

function mkArith(op, l, r) {
  if (!l || !r) return null;
  if (l.value && l.value.kind === 'int' && r.value && r.value.kind === 'int') {
    switch (op) {
      case '+': return mkConst(l.value.val + r.value.val);
      case '-': return mkConst(l.value.val - r.value.val);
      case '*': return mkConst(l.value.val * r.value.val);
      case '/': if (r.value.val !== 0) return mkConst(Math.trunc(l.value.val / r.value.val)); break;
      case '%': if (r.value.val !== 0) { const rem = l.value.val % r.value.val; return mkConst(rem === 0 ? 0 : rem); } break;
    }
  }
  const smtOp = op === '/' ? 'div' : op === '%' ? 'mod' : op;
  if (smtOp !== '+' && smtOp !== '-' && smtOp !== '*' && smtOp !== 'div' && smtOp !== 'mod') {
    return null;
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: l, targetSort: 'Int' },
    { formula: r, targetSort: 'Int' },
  ]);
  // JS `/` is IEEE-754 float division and JS `%` is truncated remainder
  // (plus `/ 0` and `% 0` yield Infinity/NaN), which diverge from SMT-LIB
  // total Euclidean `div`/`mod` on non-exact or negative operands. Mark
  // symbolic `div`/`mod` incompatible so Z3 never falsely refutes a path.
  const divModIncompat = (smtOp === 'div' || smtOp === 'mod');
  return _mkFormula(
    { op: smtOp, args: [astOf(l), astOf(r)] },
    sorts, false, { incompatible: incompatible || divModIncompat, witnessOnly }
  );
}

// hasSym(o) — true iff the formula references at least one sym.
// Used by the engine to decide whether SMT can possibly help.
function hasSym(o) {
  if (!o || !o.sorts) return false;
  for (const k in o.sorts) {
    return true;
  }
  return false;
}

// emitDeclarations(formula) — return the SMT-LIB declare-const
// lines a solver needs before asserting `formula`. Used by the
// Z3 driver in Phase D.
function emitDeclarations(formula) {
  if (!formula || !formula.sorts) return '';
  const lines = [];
  for (const k in formula.sorts) {
    lines.push('(declare-const ' + quoteName(k) + ' ' + formula.sorts[k] + ')');
  }
  return lines.join('\n');
}

module.exports = Object.freeze({
  mkSym, mkConst, mkApp, toBoolFormula, mkNot, extractPathDelta, diffPathPrefix,
  mkAnd, mkOrMany, mkOr, mkCmp, mkConcat, mkLength, mkContains, mkPrefixOf,
  mkSuffixOf, mkInRe, mkSubstr, mkAt, mkIndexOf, mkLastIndexOf, mkReplace,
  mkReplaceAll, mkToLower, mkToUpper, mkIte, mkArith, hasSym, emitDeclarations,
});
