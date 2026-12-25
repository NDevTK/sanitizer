// worklist/refine/loose-equality.js — ECMA-262 §7.2.14 (IsLooselyEqual) and
// Annex B §B.3.6.2 (`document.all` / `HTMLAllCollection`) branch refinements.
//
// Strictly iterative, zero catch clauses, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { SPECIAL_KEY_FACT_SETS } = require('./core-helpers.js');
const { addGuardFacts, refineClosureCellIfRead } = require('./closure-and-guards.js');

// Loose equality against `null` / `undefined` (`x != null`, `x == undefined`)
// has exact, coercion-free semantics in ECMA-262 §7.2.14 (+ Annex B §B.3.6.2
// for `document.all` / `HTMLAllCollection`): `x == null` iff `x` is `null`,
// `undefined`, or an `[[IsHTMLDDA]]` object.
function refineLooseNullishEq(state, defs, varReg, varValue, op, taken, db) {
  const excludeNullish = (op === '!=' && taken) || (op === '==' && !taken);
  let refined;
  if (excludeNullish) {
    refined = D.refineNeq(D.refineNeq(varValue, null), undefined);
  } else {
    const nullishParts = [];
    const vars = D.disjunctVariants(varValue);
    for (let vi = 0; vi < vars.length; vi++) {
      const v = vars[vi];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.CONCRETE) {
        if (v.value === null || v.value === undefined) nullishParts.push(v);
      } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
        const kept = v.values.filter(x => x === null || x === undefined);
        if (kept.length === 1) {
          let nv = D.concrete(kept[0], kept[0] === null ? 'null' : 'undefined', v.provenance, v.labels);
          if (v.assumptionIds && v.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, v.assumptionIds);
          if (v.formula) nv = D.withFormula(nv, v.formula);
          nullishParts.push(nv);
        } else if (kept.length > 1) {
          let nv = D.oneOf(kept, null, v.provenance, v.labels);
          if (v.assumptionIds && v.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, v.assumptionIds);
          if (v.formula) nv = D.withFormula(nv, v.formula);
          nullishParts.push(nv);
        }
      } else if (v.kind === D.V.OBJECT) {
        if (v.typeName === 'HTMLAllCollection') nullishParts.push(v);
      } else if (v.kind === D.V.OPAQUE) {
        if (v.typeName === 'HTMLAllCollection') {
          nullishParts.push(v);
        } else if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
                   v.typeName === 'Symbol' || v.typeName === 'BigInt' || v.typeName === 'Function' ||
                   (typeof v.typeName === 'string' && v.typeName.startsWith('Global'))) {
          // Provably non-nullish.
        } else {
          let nv = D.oneOf([null, undefined], null, v.provenance, v.labels);
          if (v.assumptionIds && v.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, v.assumptionIds);
          if (v.formula) nv = D.withFormula(nv, v.formula);
          nullishParts.push(nv);
        }
      }
    }
    refined = nullishParts.length === 0
      ? D.bottom()
      : (nullishParts.length === 1 ? nullishParts[0] : D.joinMany(nullishParts, db));
  }
  if (refined === varValue) return state;
  state = D.refineReg(state, varReg, refined);
  return refineClosureCellIfRead(state, defs, varReg, refined);
}

// ECMA-262 §7.2.14 (IsLooselyEqual):
//   1. When every variant of `varValue` provably shares `lit`'s runtime JS type
//      (e.g. `String == "foo"`, `Number == 1`, `Boolean == true`), `==` / `!=`
//      delegates directly to `===` / `!==` with zero coercion (`allSameType: true`).
//   2. On the NEGATED branch (`!(x == lit)` / `x != lit`) for any non-NaN
//      primitive `lit`, `x === lit` is impossible (since `lit == lit` is true),
//      so `D.refineNeq` and negative key facts (`!__proto__`, etc.) are sound
//      even for untyped operands.
function refineLooseNonNullishEq(state, defs, varReg, varValue, lit, isEq, taken) {
  const litJsType = lit === null ? 'null' : (lit === undefined ? 'undefined' : typeof lit);
  const sameTypeAsLit = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return true;
    if (v.kind === D.V.CONCRETE) return (v.value === null ? 'null' : typeof v.value) === litJsType;
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      return v.values.every(x => (x === null ? 'null' : typeof x) === litJsType);
    }
    if (v.kind === D.V.INTERVAL) return litJsType === 'number';
    if (v.kind === D.V.STR_PATTERN) return litJsType === 'string';
    if (v.kind === D.V.OPAQUE && v.typeName) {
      const tn = v.typeName;
      if (litJsType === 'string') return tn === 'String' || tn === 'string';
      if (litJsType === 'number') return tn === 'Number' || tn === 'number';
      if (litJsType === 'boolean') return tn === 'Boolean' || tn === 'boolean';
      if (litJsType === 'bigint') return tn === 'BigInt' || tn === 'bigint';
      if (litJsType === 'symbol') return tn === 'Symbol' || tn === 'symbol';
    }
    return false;
  };
  const allSameType = !!(varValue && varValue.kind !== D.V.BOTTOM &&
    D.disjunctVariants(varValue).every(sameTypeAsLit));
  if (allSameType) {
    return { state, allSameType: true };
  }
  const wantEqLoose = isEq ? taken : !taken;
  if (!wantEqLoose && !(typeof lit === 'number' && Number.isNaN(lit))) {
    const rNeq = D.refineNeq(varValue, lit);
    if (rNeq !== varValue) {
      state = D.refineReg(state, varReg, rNeq);
      state = refineClosureCellIfRead(state, defs, varReg, rNeq);
    }
    const sf = typeof lit === 'string' ? SPECIAL_KEY_FACT_SETS.get(lit) : null;
    if (sf && rNeq && rNeq.kind !== D.V.BOTTOM) {
      state = addGuardFacts(state, defs, varReg, sf);
    }
  } else if (wantEqLoose && varValue && varValue.kind !== D.V.BOTTOM) {
    // ECMA-262 §7.2.14 (IsLooselyEqual): when `x == lit` holds for a
    // non-nullish primitive `lit`, drop every primitive variant that
    // cannot loosely equal `lit` (e.g. `1 == "__proto__"` is false
    // because `ToNumber("__proto__")` is `NaN`) and narrow same-type
    // `String` variants to `lit`, while preserving object variants
    // that could coerce via `ToPrimitive`.
    const litIsNaN = typeof lit === 'number' && Number.isNaN(lit);
    const litAsNum = (typeof lit === 'string' || typeof lit === 'boolean' || typeof lit === 'number')
      ? Number(lit) : NaN;
    const litValidBigIntStr = typeof lit === 'string' &&
      /^\s*(?:[+-]?\d+|0[bB][01]+|0[oO][0-7]+|0[xX][0-9a-fA-F]+)?\s*$/.test(lit);
    const narrowLooseEqAtom = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return v;
      if (litIsNaN) return D.bottom();
      if (v.kind === D.V.CONCRETE) {
        if (v.value !== null && (typeof v.value === 'object' || typeof v.value === 'function')) return v;
        // eslint-disable-next-line eqeqeq
        return (v.value == lit) ? v : D.bottom();
      }
      if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
        const kept = v.values.filter(x =>
          // eslint-disable-next-line eqeqeq
          (x !== null && (typeof x === 'object' || typeof x === 'function')) || (x == lit));
        if (kept.length === 0) return D.bottom();
        if (kept.length === v.values.length) return v;
        const base = kept.length === 1
          ? D.concrete(kept[0], typeof kept[0] === 'object' ? undefined : typeof kept[0], v.provenance, v.labels)
          : D.oneOf(kept, v.typeName, v.provenance, v.labels);
        return D.preserveValueMeta ? D.preserveValueMeta(v, base) : base;
      }
      if (v.kind === D.V.INTERVAL) {
        if (typeof lit === 'symbol') return D.bottom();
        if (typeof lit === 'bigint') return v;
        if (Number.isNaN(litAsNum)) return D.bottom();
        if (litAsNum < v.lo || litAsNum > v.hi) return D.bottom();
        if (v.isInt !== false && !Number.isInteger(litAsNum)) return D.bottom();
        if (litAsNum === 0) return v;
        let c = D.concrete(litAsNum, 'number', v.provenance, v.labels);
        if (v.formula) c = D.withFormula(c, v.formula);
        if (v.assumptionIds && v.assumptionIds.length > 0) c = D.withAssumptionIds(c, v.assumptionIds);
        return c;
      }
      if (v.kind === D.V.STR_PATTERN) {
        if (typeof lit === 'symbol') return D.bottom();
        if (typeof lit !== 'string') return v;
        if (v.prefix && !lit.startsWith(v.prefix)) return D.bottom();
        if (v.suffix && !lit.endsWith(v.suffix)) return D.bottom();
        if (v.prefix && v.suffix && lit.length < v.prefix.length + v.suffix.length) return D.bottom();
        if (v.sanitizedFor && v.sanitizedFor.has('!' + lit)) return D.bottom();
      }
      if (v.kind === D.V.OPAQUE && v.typeName) {
        const tn = v.typeName;
        if (tn === 'null' || tn === 'undefined') return D.bottom();
        if (tn === 'Symbol' || tn === 'symbol') {
          return typeof lit === 'symbol' ? v : D.bottom();
        }
        if (tn === 'Number' || tn === 'number') {
          if (typeof lit === 'symbol') return D.bottom();
          if (typeof lit !== 'bigint' && Number.isNaN(litAsNum)) return D.bottom();
          return v;
        }
        if (tn === 'Boolean' || tn === 'boolean') {
          // eslint-disable-next-line eqeqeq
          const tOk = (true == lit);
          // eslint-disable-next-line eqeqeq
          const fOk = (false == lit);
          if (!tOk && !fOk) return D.bottom();
          if (tOk !== fOk) {
            let c = D.concrete(tOk, 'boolean', v.provenance, v.labels);
            if (v.formula) c = D.withFormula(c, v.formula);
            if (v.assumptionIds && v.assumptionIds.length > 0) c = D.withAssumptionIds(c, v.assumptionIds);
            return c;
          }
          return v;
        }
        if (tn === 'BigInt' || tn === 'bigint') {
          if (typeof lit === 'symbol') return D.bottom();
          if (typeof lit === 'string' && !litValidBigIntStr) return D.bottom();
          return v;
        }
        if (tn === 'String' || tn === 'string') {
          if (typeof lit === 'symbol') return D.bottom();
          if (typeof lit !== 'string') return v;
          if (v.sanitizedFor && v.sanitizedFor.has('!' + lit)) return D.bottom();
          if (v.strPattern) {
            const sp = v.strPattern;
            if (sp.prefix && !lit.startsWith(sp.prefix)) return D.bottom();
            if (sp.suffix && !lit.endsWith(sp.suffix)) return D.bottom();
            if (sp.exactLength !== undefined && lit.length !== sp.exactLength) return D.bottom();
            if (sp.minLength !== undefined && lit.length < sp.minLength) return D.bottom();
            if (sp.maxLength !== undefined && lit.length > sp.maxLength) return D.bottom();
          }
          if (v.labels && v.labels.size > 0) {
            let o = D.opaque(v.assumptionIds || [], 'String', v.provenance, v.labels);
            if (v.formula) o = D.withFormula(o, v.formula);
            if (v.sanitizedFor) o = D.withSanitizedFor(o, v.sanitizedFor);
            const extra = { strPattern: Object.freeze({ prefix: lit, suffix: '', exactLength: lit.length }) };
            if (v.jsonDecoded) extra.jsonDecoded = true;
            if (v.jsonOrProto) extra.jsonOrProto = true;
            if (v.singletonKeyId) extra.singletonKeyId = v.singletonKeyId;
            if (v.valId) extra.valId = v.valId;
            if (v.ownKeyOf) extra.ownKeyOf = v.ownKeyOf;
            if (v.forInOf) extra.forInOf = v.forInOf;
            if (v.keyFresh) extra.keyFresh = true;
            if (v._via && v._via.length > 0) extra._via = v._via;
            if (v._keySourceSym) extra._keySourceSym = v._keySourceSym;
            return Object.freeze(Object.assign({}, o, extra));
          }
          let c = D.concrete(lit, 'string', v.provenance, v.labels);
          if (v.formula) c = D.withFormula(c, v.formula);
          if (v.assumptionIds && v.assumptionIds.length > 0) c = D.withAssumptionIds(c, v.assumptionIds);
          if (v._via && v._via.length > 0) c = D.withVia(c, v._via);
          if (v._keySourceSym) c = Object.freeze(Object.assign({}, c, { _keySourceSym: v._keySourceSym }));
          return c;
        }
      }
      // Object / Closure / untyped Opaque variants could coerce via ToPrimitive.
      return v;
    };
    const vars = D.disjunctVariants(varValue);
    let acc = D.bottom();
    let changed = false;
    for (let vi = 0; vi < vars.length; vi++) {
      const nv = narrowLooseEqAtom(vars[vi]);
      if (nv !== vars[vi]) changed = true;
      if (nv && nv.kind !== D.V.BOTTOM) acc = D.join(acc, nv);
    }
    if (changed) {
      state = D.refineReg(state, varReg, acc);
      state = refineClosureCellIfRead(state, defs, varReg, acc);
    }
  }
  return { state, allSameType: false };
}

module.exports = Object.freeze({
  refineLooseNullishEq,
  refineLooseNonNullishEq,
});
