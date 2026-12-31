// transfer/operators.js — pure JS/abstract/SMT binary & string/array operator semantics.
// Zero dependencies on worklist, heap, or transfer.js. Catch-free & iterative.

'use strict';

const D = require('../domain.js');
const SMT = require('../smt.js');
const TF = require('../taint-facts.js');
const BOUNDS = require('../bounds.js');
const { REASONS } = require('../assumptions.js');

// Produce the SMT formula for a Value: the value's attached
// formula if any, or a const-literal if the value is concrete,
// or null otherwise.
function formulaOf(value) {
  if (!value) return null;
  if (value.formula) return value.formula;
  if (value.kind === D.V.CONCRETE) {
    return SMT.mkConst(value.value);
  }
  return null;
}

function isStringLikeValue(v) {
  if (!v) return false;
  if (v.kind === D.V.DISJUNCT) {
    if (!Array.isArray(v.variants) || v.variants.length === 0) return false;
    let saw = false;
    for (let i = 0; i < v.variants.length; i++) {
      const vv = v.variants[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      saw = true;
      if (!isStringLikeValue(vv)) return false;
    }
    return saw;
  }
  if (v.kind === D.V.CONCRETE && typeof v.value === 'string') return true;
  if (v.kind === D.V.STR_PATTERN) return true;
  if (v.typeName === 'String' || v.typeName === 'string') return true;
  return false;
}

function isNumericOnlyValue(v) {
  if (!v) return false;
  if (v.kind === D.V.CONCRETE) {
    return typeof v.value === 'number' || typeof v.value === 'boolean' || typeof v.value === 'bigint';
  }
  if (v.kind === D.V.INTERVAL) return true;
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    return v.values.every(x => typeof x === 'number' || typeof x === 'boolean' || typeof x === 'bigint');
  }
  if (v.kind === D.V.OPAQUE) {
    const isNumTn = (tn) => tn === 'Number' || tn === 'Boolean' || tn === 'BigInt';
    if (v.typeNames && v.typeNames.size > 0) {
      for (const tn of v.typeNames) if (!isNumTn(tn)) return false;
      return true;
    }
    return isNumTn(v.typeName);
  }
  return false;
}

function isNonNullishOpaque(v) {
  if (!v || v.kind !== D.V.OPAQUE) return false;
  if (v.boundCall || v.strPattern) return true;
  if (D.truthiness(v) === true) return true;
  const isNonNullishTn = (tn) => !!tn && tn !== 'HTMLAllCollection' && (
    tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
    tn === 'BigInt' || tn === 'Symbol' || tn === 'Function' ||
    tn.startsWith('Global') || D.isTruthyOpaqueType(tn)
  );
  if (v.typeNames && v.typeNames.size > 0) {
    for (const tn of v.typeNames) {
      if (!isNonNullishTn(tn)) return false;
    }
    return true;
  }
  return isNonNullishTn(v.typeName);
}

// Nullishness check for `a ?? b`:
//   true  → definitely null or undefined
//   false → definitely neither null nor undefined
//   null  → could be either
function nullishness(v) {
  if (!v) return null;
  switch (v.kind) {
    case D.V.CONCRETE:
      return v.value === null || v.value === undefined;
    case D.V.ONE_OF: {
      let anyN = false, anyNon = false;
      for (const x of v.values) {
        if (x === null || x === undefined) anyN = true;
        else anyNon = true;
      }
      if (anyN && !anyNon) return true;
      if (anyNon && !anyN) return false;
      return null;
    }
    case D.V.OBJECT:
    case D.V.CLOSURE:
    case D.V.BOUND_METHOD:
    case D.V.KEY_LIST:
    case D.V.INTERVAL:
    case D.V.STR_PATTERN:
      return false;
    case D.V.OPAQUE:
      return isNonNullishOpaque(v) ? false : null;
    case D.V.DISJUNCT: {
      if (!Array.isArray(v.variants) || v.variants.length === 0) return null;
      let anyT = false, anyF = false;
      for (let i = 0; i < v.variants.length; i++) {
        const vv = v.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        let r = null;
        if (vv.kind === D.V.CONCRETE) r = (vv.value === null || vv.value === undefined);
        else if (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
                 vv.kind === D.V.KEY_LIST || vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) r = false;
        else if (vv.kind === D.V.OPAQUE) r = isNonNullishOpaque(vv) ? false : null;
        else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
          let nT = false, nF = false;
          for (let j = 0; j < vv.values.length; j++) {
            if (vv.values[j] === null || vv.values[j] === undefined) nT = true;
            else nF = true;
          }
          if (nT && !nF) r = true;
          else if (nF && !nT) r = false;
        }
        if (r === null) return null;
        if (r) anyT = true; else anyF = true;
        if (anyT && anyF) return null;
      }
      if (anyT && !anyF) return true;
      if (anyF && !anyT) return false;
      return null;
    }
    default:
      return null;
  }
}

// An untainted built string carrying its prefix summary (taint-facts.js).
function hasPrefixSummary(v) {
  if (!v || !v.sanitizedFor || (v.labels && v.labels.size > 0)) return false;
  for (const t of v.sanitizedFor) if (t.startsWith(TF.H_PREFIX)) return true;
  return false;
}

function computeBinOp(op, a, b, loc, db, ctx) {
  // Taint labels propagate through every binary operation. The
  // result inherits the union of both operands' label sets,
  // regardless of whether the value itself folded to a concrete.
  // This is critical for soundness: `"<a>" + location.hash`
  // must produce a string-valued result that still carries the
  // `url` label.
  const labels = D.unionLabels(a, b);
  const tainted = !!(labels && labels.size > 0);
  // Sanitizer / guard facts of the result (src/taint-facts.js):
  //   * `+` on numeric-only operands produces a number (`TF.NUM_ATOM`);
  //     otherwise `+` builds a string and re-derives facts from the
  //     operands by tokenizing trusted text and checking each tainted piece.
  //   * bitwise and numeric arithmetic operators (`-`, `*`, `/`, `%`, `**`)
  //     coerce to numbers/BigInts (`TF.NUM_ATOM`: inert everywhere except
  //     URL host/origin position and `tagopen`).
  //   * the logical / nullish operators return one of their operands.
  //   * comparisons yield booleans (no facts needed).
  let mergedSan = null;
  if (tainted) {
    if (op === '+') {
      mergedSan = (isNumericOnlyValue(a) && isNumericOnlyValue(b))
        ? TF.NUM_ATOM
        : TF.concatFacts(db || null, a, b);
    } else if (op === '|' || op === '&' || op === '^' || op === '<<' || op === '>>' || op === '>>>' ||
               op === '-' || op === '*' || op === '/' || op === '%' || op === '**') {
      mergedSan = TF.NUM_ATOM;
    } else if (op === '||' || op === '&&' || op === '??') {
      mergedSan = D.mergeSanitizedFor(a, b, db);
    }
  }

  // Assumption ids propagate from both operands. Previously
  // this only pulled from Opaque — but values of any kind may
  // carry assumption ids (a Disjunct envelope, a Top reached
  // via widening, an imprecise-index-joined OneOf). Reading
  // `assumptionIds` off the operand unconditionally picks up
  // every contributing assumption so the flow's audit trail
  // survives through every concat / arith.
  const aIds = (a && a.assumptionIds) || [];
  const bIds = (b && b.assumptionIds) || [];
  let chainIds = aIds;
  if (bIds.length > 0) {
    if (chainIds.length === 0) {
      chainIds = bIds;
    } else {
      const seen = new Set(aIds);
      chainIds = aIds.slice();
      for (const i of bIds) if (!seen.has(i)) { seen.add(i); chainIds.push(i); }
    }
  }

  // B2: build the SMT formula for the result by combining the
  // operands' formulas. This is the symbolic representation
  // Phase D's Z3 layer queries to refute infeasible flows.
  // The formula is constructed even when the value-level
  // result folds to a concrete: a concrete `"<a>" + tainted`
  // still produces a (str.++ "<a>" |sym|) formula so a
  // downstream branch can ask "is this string equal to
  // a specific literal?"
  const formula = buildBinOpFormula(op, a, b);

  const mergedVia = (a && a._via) || (b && b._via)
    ? D.mergeVia(D.collectTaintedVia(a), D.collectTaintedVia(b))
    : null;

  const attach = (v) => {
    let out = v;
    if (out && out.labels && out.labels.size > 0) {
      if (mergedSan) out = D.withSanitizedFor(out, mergedSan);
      if (mergedVia) out = D.attachViaIfFlowCarrier(out, mergedVia);
    } else if (op === '+' && out && (out.kind === D.V.OPAQUE || out.kind === D.V.TOP) &&
               (plusIsString || hasPrefixSummary(a) || hasPrefixSummary(b))) {
      // An untainted string built from pieces: it is not a finding, but
      // it keeps the summary of its text (tokenizer / URL end state) so
      // a tainted piece appended later is judged in the right context.
      const summary = TF.concatFacts(db || null, a, b);
      if (summary) out = D.withSanitizedFor(out, summary);
    }
    if (formula) out = D.withFormula(out, formula);
    return out;
  };

  // Logical & nullish short-circuit operators (`||`, `&&`, `??`)
  // return one of their operands directly in JS. Preserving the
  // actual operand values (or their join) keeps ObjectRefs,
  // Closures, DOM typeNames, and Disjuncts intact instead of
  // degrading `(null || { html: h })` or `(elA || elB)` to Top.
  if (op === '||') {
    const ta = D.truthiness(a);
    if (ta === true) return formula ? D.withFormula(a, formula) : a;
    if (ta === false) {
      let out = b;
      if (a && a.labels && a.labels.size > 0) {
        out = D.withLabels(out, a.labels);
        if (mergedSan) out = D.withSanitizedFor(out, mergedSan);
      }
      if (aIds.length > 0) out = D.withAssumptionIds(out, aIds);
      return formula ? D.withFormula(out, formula) : out;
    }
    const joined = D.join(a, b);
    return formula ? D.withFormula(joined, formula) : joined;
  }
  if (op === '&&') {
    const ta = D.truthiness(a);
    if (ta === false) return formula ? D.withFormula(a, formula) : a;
    if (ta === true) {
      let out = b;
      if (a && a.labels && a.labels.size > 0) {
        out = D.withLabels(out, a.labels);
        if (mergedSan) out = D.withSanitizedFor(out, mergedSan);
      }
      if (aIds.length > 0) out = D.withAssumptionIds(out, aIds);
      return formula ? D.withFormula(out, formula) : out;
    }
    const joined = D.join(a, b);
    return formula ? D.withFormula(joined, formula) : joined;
  }
  if (op === '??') {
    const na = nullishness(a);
    if (na === false) return formula ? D.withFormula(a, formula) : a;
    if (na === true) {
      let out = b;
      if (a && a.labels && a.labels.size > 0) {
        out = D.withLabels(out, a.labels);
        if (mergedSan) out = D.withSanitizedFor(out, mergedSan);
      }
      if (aIds.length > 0) out = D.withAssumptionIds(out, aIds);
      return formula ? D.withFormula(out, formula) : out;
    }
    const joined = D.join(a, b);
    return formula ? D.withFormula(joined, formula) : joined;
  }

  const plusIsString = (op === '+') && (isStringLikeValue(a) || isStringLikeValue(b));

  // Strict/loose equality between a guaranteed non-nullish object/function
  // (`ObjectRef` / `Closure` / `Disjunct` thereof) and a concrete primitive: in JS,
  // an object or function is NEVER `===` to any primitive and NEVER `==` to `null`/`undefined`.
  const isSingleRefVal = (v) => !!(v && (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
    v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST));
  const isRefVal = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.DISJUNCT) {
      return Array.isArray(v.variants) && v.variants.length > 0 && v.variants.every(isSingleRefVal);
    }
    return isSingleRefVal(v);
  };
  const isPrimConcrete = (v) => v && v.kind === D.V.CONCRETE && (v.value === null || typeof v.value !== 'object');
  if ((isRefVal(a) && isPrimConcrete(b)) || (isRefVal(b) && isPrimConcrete(a))) {
    const prim = isPrimConcrete(a) ? a.value : b.value;
    if (op === '===') return attach(D.concrete(false, 'boolean', loc));
    if (op === '!==') return attach(D.concrete(true, 'boolean', loc));
    if (prim === null || prim === undefined) {
      if (op === '==') return attach(D.concrete(false, 'boolean', loc));
      if (op === '!=') return attach(D.concrete(true, 'boolean', loc));
    }
  }
  // Singleton built-in prototype & single-allocation object identity
  // (`Object.getPrototypeOf({}) === Object.prototype`, `e === np`, etc.):
  // `builtin:*` cells and allocation sites proved to execute at most once
  // (`ctx.alloc.singletonObjIds && !ctx.alloc.multiAllocObjIds`) represent unique
  // runtime objects, so reference equality is exact.
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
      a && a.kind === D.V.OBJECT && b && b.kind === D.V.OBJECT &&
      a.objId && b.objId) {
    if (a.objId !== b.objId) {
      // Distinct heap allocation sites never share runtime object identity.
      const isEqOp = (op === '===' || op === '==');
      return attach(D.concrete(!isEqOp, 'boolean', loc));
    }
    let isVerifiedSingleton = a.objId.startsWith('builtin:') ||
      (a.typeName && a.typeName.startsWith('class:') && !a.objId.includes('@'));
    if (!isVerifiedSingleton && ctx && ctx.alloc) {
      if (ctx.frame) ctx.frame.observedSingletonId = true;
      isVerifiedSingleton = !!(ctx.alloc.singletonObjIds.has(a.objId) &&
        !ctx.alloc.multiAllocObjIds.has(a.objId));
    }
    if (isVerifiedSingleton) {
      const isEqOp = (op === '===' || op === '==');
      return attach(D.concrete(isEqOp, 'boolean', loc));
    }
  }
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
      a && a.kind === D.V.CLOSURE && b && b.kind === D.V.CLOSURE &&
      a.fnCell && b.fnCell) {
    if (a.fnCell !== b.fnCell) {
      const isEqOp = (op === '===' || op === '==');
      return attach(D.concrete(!isEqOp, 'boolean', loc));
    }
    let isVerifiedSingletonFn = false;
    if (ctx && ctx.alloc) {
      if (ctx.frame) ctx.frame.observedSingletonId = true;
      isVerifiedSingletonFn = !!(ctx.alloc.singletonFnCells.has(a.fnCell) &&
        !ctx.alloc.multiAllocFnCells.has(a.fnCell));
    }
    if (isVerifiedSingletonFn) {
      const isEqOp = (op === '===' || op === '==');
      return attach(D.concrete(isEqOp, 'boolean', loc));
    }
  }
  // ECMA-262 §25.5.1: every value produced by JSON.parse (without reviver) is a
  // JSON primitive or a freshly allocated plain Object/Array; it can never be
  // strictly equal (`===`) to a JS-allocated heap Object, built-in prototype,
  // Closure, BoundMethod, constructor, DOM host object, or non-JSON opaque.
  if ((op === '===' || op === '!==') && a && b) {
    const isSingleJsonVal = (v) => !!(v && v.kind === D.V.OPAQUE && v.jsonDecoded);
    const isJsonVal = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      if (v.kind === D.V.DISJUNCT) {
        return Array.isArray(v.variants) && v.variants.length > 0 && v.variants.every(isSingleJsonVal);
      }
      return isSingleJsonVal(v);
    };
    const isSingleDisjointFromJson = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return true;
      if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) return true;
      if (v.kind === D.V.OPAQUE) {
        if (v.domCell || v.boundCall || v._promiseBox) return true;
        if (v.typeName && !v.typeNames) {
          return v.typeName === 'Function' || v.typeName === 'Symbol' || v.typeName === 'BigInt' ||
            v.typeName === 'RegExp' || v.typeName === 'Date' || v.typeName === 'Map' ||
            v.typeName === 'Set' || v.typeName === 'WeakMap' || v.typeName === 'WeakSet' ||
            v.typeName === 'Error' || v.typeName === 'Promise' ||
            (v.typeName.startsWith('Global') && v.typeName.endsWith('Ctor'));
        }
      }
      return false;
    };
    const isDisjointFromJson = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      if (v.kind === D.V.DISJUNCT) {
        return Array.isArray(v.variants) && v.variants.length > 0 && v.variants.every(isSingleDisjointFromJson);
      }
      return isSingleDisjointFromJson(v);
    };
    if ((isJsonVal(a) && isDisjointFromJson(b)) || (isJsonVal(b) && isDisjointFromJson(a))) {
      return attach(D.concrete(op === '!==', 'boolean', loc));
    }
  }
  // ECMA-262 §7.2.15 / §7.2.14: when every variant of `a` and every variant
  // of `b` carry the same live activation-parameter identity token (`valId`)
  // and cannot be `NaN`, both operands hold the exact same runtime value.
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') && a && b) {
    const definiteNonNaNValId = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return null;
      let id = null;
      for (let i = 0; i < vs.length; i++) {
        const u = vs[i];
        if (!u || typeof u.valId !== 'string' || !u.valId) return null;
        if (u.kind === D.V.OBJECT) {
          // Objects are never NaN.
        } else if (u.kind === D.V.OPAQUE) {
          if (!u.typeName) {
            if (!(u.objectOrNull && u.notNull)) return null;
          } else {
            if (u.typeName === 'Number' || u.typeName === 'number') return null;
            if (u.typeNames) {
              for (const tn of u.typeNames) {
                if (!tn || tn === 'Number' || tn === 'number') return null;
              }
            }
          }
        } else {
          return null;
        }
        if (id === null) id = u.valId;
        else if (id !== u.valId) return null;
      }
      return id;
    };
    const vidA = definiteNonNaNValId(a);
    if (vidA !== null && vidA === definiteNonNaNValId(b)) {
      return attach(D.concrete(op === '===' || op === '==', 'boolean', loc));
    }
    // HTML Living Standard §7.2 / WHATWG DOM §4.5: the realm's `window` and
    // `document` objects are immutable singletons; two references carrying the
    // same realm singleton `domCell` denote the identical JS object, and a
    // realm singleton never equals the other singleton, a detached `celdoc:`
    // document, or an Element/Node.
    const realmSingletonDomCell = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return null;
      let id = null;
      for (let i = 0; i < vs.length; i++) {
        const u = vs[i];
        if (!u || u.kind !== D.V.OPAQUE ||
            (u.domCell !== 'dom:global:document' && u.domCell !== 'dom:global:window')) {
          return null;
        }
        if (id === null) id = u.domCell;
        else if (id !== u.domCell) return null;
      }
      return id;
    };
    const domSingA = realmSingletonDomCell(a);
    const domSingB = realmSingletonDomCell(b);
    if (domSingA !== null && domSingB !== null) {
      const same = domSingA === domSingB;
      return attach(D.concrete((op === '===' || op === '==') ? same : !same, 'boolean', loc));
    }
    if ((domSingA !== null || domSingB !== null) && db) {
      const singId = domSingA || domSingB;
      const other = domSingA ? b : a;
      const oVars = D.disjunctVariants(other);
      const disjointFromSingleton = oVars.length > 0 && oVars.every((u) => {
        if (!u || u.kind === D.V.BOTTOM) return true;
        if (u.kind !== D.V.OPAQUE) return false;
        if (typeof u.domCell === 'string' &&
            (u.domCell.startsWith('celdoc:') || u.domCell.startsWith('cel:') || u.domCell.startsWith('celchild:'))) {
          return true;
        }
        if (!u.typeName) return false;
        if (singId === 'dom:global:document') {
          return u.typeName === 'Window' || u.typeName === 'Element' ||
            D.typeChainIncludes(db, u.typeName, 'Element');
        }
        return u.typeName === 'Document' || u.typeName === 'Element' ||
          D.typeChainIncludes(db, u.typeName, 'Document') ||
          D.typeChainIncludes(db, u.typeName, 'Element');
      });
      if (disjointFromSingleton) {
        return attach(D.concrete(op === '!==' || op === '!=', 'boolean', loc));
      }
    }
  }
  // ECMA-262 §25.5.1 (JSON.parse without reviver) + §7.2.15 / §7.2.14 step 1:
  // Every Object/Array produced by JSON.parse forms a strictly acyclic tree.
  // While no `jsonDecoded` object property or metadata has been mutated,
  // check pairwise variant disjointness across `a` and `b` combining
  // disjoint JS types, distinct allocation sites, JSON-vs-JS-heap disjointness,
  // and disjoint `jsonDepth` intervals.
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') && a && b &&
      !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.jsonTreeMutated))) {
    const aVars = D.disjunctVariants(a);
    const bVars = D.disjunctVariants(b);
    if (aVars.length > 0 && bVars.length > 0 &&
        (aVars.some(v => v && v.jsonDecoded && v.jsonDepth) ||
         bVars.some(v => v && v.jsonDecoded && v.jsonDepth))) {
      const isDefPrim = (v) => {
        if (!v) return false;
        if (v.kind === D.V.CONCRETE) return v.value === null || (typeof v.value !== 'object' && typeof v.value !== 'function');
        if (v.kind === D.V.ONE_OF) return Array.isArray(v.values) && v.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
        if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
        if (v.kind === D.V.OPAQUE) {
          const isP = (tn) => tn === 'String' || tn === 'string' || tn === 'Number' || tn === 'number' ||
            tn === 'Boolean' || tn === 'boolean' || tn === 'Symbol' || tn === 'symbol' ||
            tn === 'BigInt' || tn === 'bigint' || tn === 'undefined' || tn === 'null';
          if (v.typeNames && v.typeNames.size > 0) {
            for (const tn of v.typeNames) if (!isP(tn)) return false;
            return true;
          }
          return isP(v.typeName);
        }
        return false;
      };
      const isDefNonPrimObj = (v) => !!(v && (
        v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST ||
        (v.kind === D.V.OPAQUE && (
          v.typeName === 'Object' || v.typeName === 'Array' || v.typeName === 'Function' ||
          (!v.typeName && !!(v.objectOrNull && v.notNull)) ||
          (v.typeName && v.typeName.startsWith('Global') && v.typeName.endsWith('Ctor'))
        ))
      ));
      const isSingleJsonDisj = (v) => !!(v && (
        v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
        (v.kind === D.V.OPAQUE && (
          v.domCell || v.boundCall || v._promiseBox ||
          (v.typeName && !v.typeNames && (
            v.typeName === 'Function' || v.typeName === 'Symbol' || v.typeName === 'BigInt' ||
            v.typeName === 'RegExp' || v.typeName === 'Date' || v.typeName === 'Map' ||
            v.typeName === 'Set' || v.typeName === 'WeakMap' || v.typeName === 'WeakSet' ||
            v.typeName === 'Error' || v.typeName === 'Promise' ||
            (v.typeName.startsWith('Global') && v.typeName.endsWith('Ctor'))
          ))
        ))
      ));
      const isDefJsonObj = (v) => !!(v && v.kind === D.V.OPAQUE && v.jsonDecoded && (
        v.typeName === 'Object' || v.typeName === 'Array' ||
        (!v.typeName && !!(v.objectOrNull && v.notNull))
      ));
      const isStrict = (op === '===' || op === '!==');
      const pairDisjoint = (av, bv) => {
        if (!av || av.kind === D.V.BOTTOM || !bv || bv.kind === D.V.BOTTOM) return true;
        if (av.kind === D.V.OBJECT && bv.kind === D.V.OBJECT && av.objId && bv.objId && av.objId !== bv.objId) return true;
        if (av.kind === D.V.OPAQUE && av.jsonDecoded && av.jsonDepth &&
            bv.kind === D.V.OPAQUE && bv.jsonDecoded && bv.jsonDepth) {
          if (av.jsonDepth.hi < bv.jsonDepth.lo || bv.jsonDepth.hi < av.jsonDepth.lo) {
            if (isStrict ? (isDefJsonObj(av) || isDefJsonObj(bv)) : (isDefJsonObj(av) && isDefJsonObj(bv))) {
              return true;
            }
          }
        }
        if (isStrict) {
          if ((av.kind === D.V.OPAQUE && av.jsonDecoded && isSingleJsonDisj(bv)) ||
              (bv.kind === D.V.OPAQUE && bv.jsonDecoded && isSingleJsonDisj(av))) {
            return true;
          }
          if ((isDefNonPrimObj(av) && isDefPrim(bv)) || (isDefNonPrimObj(bv) && isDefPrim(av))) {
            return true;
          }
          if ((av.kind === D.V.OPAQUE && av.typeName === 'Array' && bv.kind === D.V.OPAQUE && bv.notArray) ||
              (bv.kind === D.V.OPAQUE && bv.typeName === 'Array' && av.kind === D.V.OPAQUE && av.notArray)) {
            return true;
          }
        }
        return false;
      };
      let allDisjoint = true;
      for (let i = 0; i < aVars.length && allDisjoint; i++) {
        for (let j = 0; j < bVars.length; j++) {
          if (!pairDisjoint(aVars[i], bVars[j])) { allDisjoint = false; break; }
        }
      }
      if (allDisjoint) {
        return attach(D.concrete(op === '!==' || op === '!=', 'boolean', loc));
      }
    }
  }
  if ((op === '===' || op === '!==') && a && b) {
    if (a.kind === D.V.CONCRETE && typeof a.value === 'string' &&
        (a.value === '__proto__' || a.value === 'constructor' || a.value === 'prototype') &&
        D.valueExcludesKey(b, '!str:' + a.value)) {
      return attach(D.concrete(op === '!==', 'boolean', loc));
    }
    if (b.kind === D.V.CONCRETE && typeof b.value === 'string' &&
        (b.value === '__proto__' || b.value === 'constructor' || b.value === 'prototype') &&
        D.valueExcludesKey(a, '!str:' + b.value)) {
      return attach(D.concrete(op === '!==', 'boolean', loc));
    }
    const hasNotMatchRe = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      if (v.kind === D.V.OPAQUE) return !!(v.notMatchRe && typeof v.notMatchRe.source === 'string');
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) {
          const u = v.variants[i];
          if (u && u.kind === D.V.OPAQUE && u.notMatchRe && typeof u.notMatchRe.source === 'string') return true;
        }
      }
      return false;
    };
    if (a.kind === D.V.CONCRETE && typeof a.value === 'string' && hasNotMatchRe(b) &&
        D.refineEq(b, a.value).kind === D.V.BOTTOM) {
      return attach(D.concrete(op === '!==', 'boolean', loc));
    }
    if (b.kind === D.V.CONCRETE && typeof b.value === 'string' && hasNotMatchRe(a) &&
        D.refineEq(a, b.value).kind === D.V.BOTTOM) {
      return attach(D.concrete(op === '!==', 'boolean', loc));
    }
  }
  // Disjunct vs ObjectRef strict equality (`o[u] === Object.prototype`,
  // `x === SENTINEL`): when every variant in the Disjunct is provably a
  // primitive, distinct allocation site, JSON.parse value, or incompatible
  // function/global, `a === b` is definitely `false` (`a !== b` is `true`).
  if ((op === '===' || op === '!==') && a && b &&
      ((a.kind === D.V.DISJUNCT && b.kind === D.V.OBJECT && b.objId) ||
       (b.kind === D.V.DISJUNCT && a.kind === D.V.OBJECT && a.objId))) {
    const objSide = a.kind === D.V.OBJECT ? a : b;
    const disjSide = a.kind === D.V.OBJECT ? b : a;
    const objIsFnLike = objSide.objId === 'builtin:Function.prototype' ||
      objSide.typeName === 'Function' || objSide.typeName === 'Proxy' ||
      !!(objSide.typeName && objSide.typeName.startsWith('class:'));
    const isPrimOpaque = (tn) => tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
      tn === 'BigInt' || tn === 'Symbol' || tn === 'undefined' || tn === 'null';
    const variantDisjointFromObj = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return true;
      if (v.kind === D.V.OBJECT) return !!(v.objId && v.objId !== objSide.objId);
      if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF ||
          v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST) {
        return true;
      }
      if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) return !objIsFnLike;
      if (v.kind === D.V.OPAQUE) {
        if (v.jsonDecoded) return true;
        if (v.typeName) {
          if (isPrimOpaque(v.typeName)) return true;
          if (!objIsFnLike && (v.typeName === 'Function' || v.typeName.startsWith('Global'))) return true;
        }
      }
      return false;
    };
    if (Array.isArray(disjSide.variants) && disjSide.variants.length > 0 &&
        disjSide.variants.every(variantDisjointFromObj)) {
      return attach(D.concrete(op === '!==', 'boolean', loc));
    }
  }
  // Global DOM singleton identity (`document === document`, `window === window`,
  // `document.body === document.body`, `window !== document`).
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
      a && a.kind === D.V.OPAQUE && b && b.kind === D.V.OPAQUE &&
      a.domCell && b.domCell) {
    const isDomSingleton = (k) => k === 'dom:global:window' ||
      k === 'dom:global:document' ||
      k === 'dom:Document.body' ||
      k === 'dom:Document.head' ||
      k === 'dom:Document.documentElement';
    if (isDomSingleton(a.domCell) && isDomSingleton(b.domCell)) {
      const isEqOp = (op === '===' || op === '==');
      const same = a.domCell === b.domCell;
      return attach(D.concrete(isEqOp ? same : !same, 'boolean', loc));
    }
  }
  // Realm singleton intrinsic constructors (`self.Object === Object`,
  // `x.constructor === Object`, `Object !== Array`, ECMA-262 §9.3).
  if (op === '===' || op === '!==' || op === '==' || op === '!=') {
    const isGlobalCtor = (v) => !!(
      v && v.kind === D.V.OPAQUE && !v.typeNames &&
      typeof v.typeName === 'string' &&
      v.typeName.startsWith('Global') && v.typeName.endsWith('Ctor')
    );
    if (isGlobalCtor(a) && isGlobalCtor(b)) {
      const isEqOp = (op === '===' || op === '==');
      const same = a.typeName === b.typeName;
      return attach(D.concrete(isEqOp ? same : !same, 'boolean', loc));
    }
  }
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
      a && a.kind === D.V.CLOSURE && b && b.kind === D.V.CLOSURE &&
      a.functionId && b.functionId && a.functionId !== b.functionId) {
    const isEqOp = (op === '===' || op === '==');
    return attach(D.concrete(!isEqOp, 'boolean', loc));
  }
  // ECMA-262 intrinsic built-in method identity (`Array.prototype[Symbol.iterator] === Array.prototype.values`,
  // `Map.prototype[Symbol.iterator] === Map.prototype.entries`, `Set.prototype.keys === Set.prototype.values`).
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
      a && a.kind === D.V.BOUND_METHOD && b && b.kind === D.V.BOUND_METHOD &&
      a.ownerType && b.ownerType && a.methodName && b.methodName) {
    const canonMethod = (o, m) => (o === 'Set' && m === 'keys') ? 'values' : m;
    const same = a.ownerType === b.ownerType &&
      canonMethod(a.ownerType, a.methodName) === canonMethod(b.ownerType, b.methodName) &&
      (a.namespaceName || null) === (b.namespaceName || null);
    const isEqOp = (op === '===' || op === '==');
    return attach(D.concrete(isEqOp ? same : !same, 'boolean', loc));
  }
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') && a && b) {
    const aIsSym = a.kind === D.V.OPAQUE && a.typeName === 'Symbol';
    const bIsSym = b.kind === D.V.OPAQUE && b.typeName === 'Symbol';
    const isEqOp = (op === '===' || op === '==');
    const isStrictOp = (op === '===' || op === '!==');
    if (aIsSym && bIsSym && a.symbolName && b.symbolName && a.symbolName !== 'any' && b.symbolName !== 'any') {
      const same = a.symbolName === b.symbolName;
      if (!same || (!a.symIsSummary && !b.symIsSummary)) {
        return attach(D.concrete(isEqOp ? same : !same, 'boolean', loc));
      }
    }
    const isNonSymPrimType = (tn) => tn === 'String' || tn === 'string' ||
      tn === 'Number' || tn === 'number' ||
      tn === 'Boolean' || tn === 'boolean' ||
      tn === 'BigInt' || tn === 'bigint' ||
      tn === 'Undefined' || tn === 'undefined' ||
      tn === 'Null' || tn === 'null';
    const isProvablyDisjointFromSymbol = (v, targetSymName) => {
      if (!v || v.kind === D.V.BOTTOM) return true;
      if (v.kind === D.V.CONCRETE) return typeof v.value !== 'symbol';
      if (v.kind === D.V.ONE_OF) {
        return Array.isArray(v.values) && v.values.length > 0 &&
          v.values.every(x => typeof x !== 'symbol');
      }
      if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
      if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
          v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
        return isStrictOp;
      }
      if (v.kind === D.V.OPAQUE) {
        if (v.typeName === 'Symbol' || v.typeName === 'symbol') {
          return !!(targetSymName && targetSymName !== 'any' &&
            v.symbolName && v.symbolName !== 'any' && v.symbolName !== targetSymName);
        }
        if (v.typeNames && v.typeNames.size > 0) {
          for (const tn of v.typeNames) {
            if (tn === 'Symbol' || tn === 'symbol') return false;
            if (!isStrictOp && !isNonSymPrimType(tn)) return false;
          }
          return true;
        }
        if (v.typeName) {
          return isStrictOp || isNonSymPrimType(v.typeName);
        }
        // ECMA-262 §25.5.1: JSON.parse only produces null, boolean, number,
        // string, plain Array, or plain Object — never a Symbol.
        if (v.jsonDecoded) return isStrictOp;
        return false;
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
        return v.variants.every(vv => isProvablyDisjointFromSymbol(vv, targetSymName));
      }
      return false;
    };
    if ((aIsSym && isProvablyDisjointFromSymbol(b, a.symbolName)) ||
        (bIsSym && isProvablyDisjointFromSymbol(a, b.symbolName))) {
      return attach(D.concrete(!isEqOp, 'boolean', loc));
    }
  }

  if (op === '===' || op === '!==' || op === '==' || op === '!=') {
    const exactStrOf = (v) => {
      if (!v) return null;
      if (v.kind === D.V.CONCRETE && typeof v.value === 'string') return v.value;
      if (v.kind === D.V.OPAQUE && v.strPattern && typeof v.strPattern.exactLength === 'number') {
        const p = v.strPattern.prefix || '';
        if (p.length === v.strPattern.exactLength) return p;
        const s = v.strPattern.suffix || '';
        if (s.length === v.strPattern.exactLength) return s;
      }
      return null;
    };
    const sa = exactStrOf(a);
    const sb = exactStrOf(b);
    if (sa !== null && sb !== null && (a.kind === D.V.OPAQUE || b.kind === D.V.OPAQUE)) {
      const same = sa === sb;
      return attach(D.concrete((op === '===' || op === '==') ? same : !same, 'boolean', loc));
    }
    // HTML5 finite tag-set refutation on `node.nodeName === 'SCRIPT'` or
    // `node.nodeName.toLowerCase() === 'script'` when `domHtml` excludes the tag.
    if (sa !== null && b && b.kind !== D.V.BOTTOM) {
      const bVars = D.disjunctVariants(b);
      if (bVars.length > 0 && bVars.every(v =>
          (v.kind === D.V.CONCRETE && typeof v.value === 'string' && v.value !== sa) ||
          (v.kind === D.V.OPAQUE && v.typeName === 'String' && v.domHtml && D.domHtmlCannotContainTag(v.domHtml, sa)))) {
        const isEqOp = (op === '===' || op === '==');
        return attach(D.concrete(!isEqOp, 'boolean', loc));
      }
    }
    if (sb !== null && a && a.kind !== D.V.BOTTOM) {
      const aVars = D.disjunctVariants(a);
      if (aVars.length > 0 && aVars.every(v =>
          (v.kind === D.V.CONCRETE && typeof v.value === 'string' && v.value !== sb) ||
          (v.kind === D.V.OPAQUE && v.typeName === 'String' && v.domHtml && D.domHtmlCannotContainTag(v.domHtml, sb)))) {
        const isEqOp = (op === '===' || op === '==');
        return attach(D.concrete(!isEqOp, 'boolean', loc));
      }
    }
  }

  // ECMA-262 §19.1: an intrinsic built-in constructor (`Object`, `Array`,
  // `Function`, ...) is never equal to a user-defined function closure.
  if (op === '===' || op === '!==' || op === '==' || op === '!=') {
    const isIntrinsicCtor = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      return vs.length > 0 && vs.every(u => u && u.kind === D.V.OPAQUE &&
        typeof u.typeName === 'string' && u.typeName.startsWith('Global') && u.typeName.endsWith('Ctor'));
    };
    const isUserClosure = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      return vs.length > 0 && vs.every(u => u && u.kind === D.V.CLOSURE);
    };
    if ((isIntrinsicCtor(a) && isUserClosure(b)) || (isUserClosure(a) && isIntrinsicCtor(b))) {
      return attach(D.concrete(op === '!==' || op === '!=', 'boolean', loc));
    }
  }

  // Disjoint type identity: a plain heap Object literal (`{}`) can never be
  // strictly equal (`===`) to a primitive, Closure, BoundMethod, or Opaque
  // carrying a distinct built-in / host interface type (e.g. `Promise === {}`
  // or `Disjunct([Promise1, Promise2]) === {}` in async generator state machines).
  if (op === '===' || op === '!==') {
    const isSinglePlainHeapObj = (v) => !!(v && v.kind === D.V.OBJECT &&
      (!v.typeName || v.typeName === 'Object'));
    const isPlainHeapObj = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      if (v.kind === D.V.DISJUNCT) {
        return Array.isArray(v.variants) && v.variants.length > 0 && v.variants.every(isSinglePlainHeapObj);
      }
      return isSinglePlainHeapObj(v);
    };
    const isDisjointAtom = (x) => !!(x && (
      (x.kind === D.V.OPAQUE && x.typeName && x.typeName !== 'Object') ||
      x.kind === D.V.CONCRETE || x.kind === D.V.ONE_OF ||
      x.kind === D.V.INTERVAL || x.kind === D.V.STR_PATTERN ||
      x.kind === D.V.CLOSURE || x.kind === D.V.BOUND_METHOD || x.kind === D.V.KEY_LIST
    ));
    const isDisjointFromPlainObj = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vars = D.disjunctVariants(v);
      return vars.length > 0 && vars.every(isDisjointAtom);
    };
    if ((isPlainHeapObj(a) && isDisjointFromPlainObj(b)) ||
        (isPlainHeapObj(b) && isDisjointFromPlainObj(a))) {
      return attach(D.concrete(op === '!==', 'boolean', loc));
    }
  }

  // Strict equality (`===` / `!==`) between values of provably disjoint JS
  // runtime `typeof` / null tag sets (e.g. `Disj(Object|Array) === Disj(1|undefined)`,
  // `false === Opaque('String')`, `Symbol === Opaque(jsonDecoded)`) always folds
  // to a definite boolean and never emits a cross-sort SMT formula.
  if (op === '===' || op === '!==') {
    const T_UNDEF = 1, T_NULL = 2, T_BOOL = 4, T_NUM = 8, T_BIGINT = 16,
          T_STR = 32, T_SYM = 64, T_OBJ = 128, T_FN = 256;
    const tagMaskForPrimValue = (x) => {
      if (x === null) return T_NULL;
      switch (typeof x) {
        case 'undefined': return T_UNDEF;
        case 'boolean':   return T_BOOL;
        case 'number':    return T_NUM;
        case 'bigint':    return T_BIGINT;
        case 'string':    return T_STR;
        case 'symbol':    return T_SYM;
        case 'function':  return T_FN;
        case 'object':    return T_OBJ;
        default:          return 0;
      }
    };
    const tagMaskForTypeName = (tn, jsonDecoded) => {
      if (!tn) return 0;
      if (tn === 'String' || tn === 'string') return T_STR;
      if (tn === 'Number' || tn === 'number') return T_NUM;
      if (tn === 'Boolean' || tn === 'boolean') return T_BOOL;
      if (tn === 'BigInt' || tn === 'bigint') return T_BIGINT;
      if (tn === 'Symbol' || tn === 'symbol') return T_SYM;
      if (tn === 'undefined' || tn === 'Undefined') return T_UNDEF;
      if (tn === 'null' || tn === 'Null') return T_NULL;
      if (tn === 'Function') return T_FN;
      if (tn === 'Object') return jsonDecoded ? T_OBJ : (T_OBJ | T_FN);
      if (tn === 'Array' || tn === 'RegExp' || tn === 'Date' || tn === 'Map' || tn === 'Set' ||
          tn === 'WeakMap' || tn === 'WeakSet' || tn === 'Error' || tn === 'Promise' ||
          tn === 'ArrayBuffer' || tn === 'DataView') return T_OBJ;
      if (tn.startsWith('Global')) {
        const gtd = db && db.types && Object.prototype.hasOwnProperty.call(db.types, tn) ? db.types[tn] : null;
        if (gtd && (gtd.call || gtd.construct)) return T_FN;
        return (tn.endsWith('Ctor') || tn === 'GlobalNumber' || tn === 'GlobalBoolean' || tn === 'GlobalBigInt')
          ? T_FN : T_OBJ;
      }
      if (D.isTruthyOpaqueType(tn)) {
        const td = db && db.types && Object.prototype.hasOwnProperty.call(db.types, tn) ? db.types[tn] : null;
        if (td && (td.call || td.construct)) return T_FN;
        return T_OBJ;
      }
      return 0;
    };
    const jsTypeTagsOf = (v) => {
      if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.TOP) return 0;
      if (v.kind === D.V.DISJUNCT) {
        if (!Array.isArray(v.variants) || v.variants.length === 0) return 0;
        let mask = 0;
        for (let i = 0; i < v.variants.length; i++) {
          const m = jsTypeTagsOf(v.variants[i]);
          if (!m) return 0;
          mask |= m;
        }
        return mask;
      }
      if (v.kind === D.V.CONCRETE) return tagMaskForPrimValue(v.value);
      if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
        let mask = 0;
        for (let i = 0; i < v.values.length; i++) {
          const m = tagMaskForPrimValue(v.values[i]);
          if (!m) return 0;
          mask |= m;
        }
        return mask;
      }
      if (v.kind === D.V.INTERVAL) return T_NUM;
      if (v.kind === D.V.STR_PATTERN) return T_STR;
      if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) return T_FN;
      if (v.kind === D.V.KEY_LIST) return T_OBJ;
      if (v.kind === D.V.OBJECT) {
        if (v.typeName === 'Proxy') return T_OBJ | T_FN;
        return ((v.typeName && v.typeName.startsWith('class:')) || v.objId === 'builtin:Function.prototype') ? T_FN : T_OBJ;
      }
      if (v.kind === D.V.OPAQUE) {
        const extraNull = (v.objectOrNull && !v.notNull) ? T_NULL : 0;
        if (v.typeNames && v.typeNames.size > 0) {
          const tns = D.allTypeNames(v);
          let mask = 0;
          if (!tns || tns.size === 0) return 0;
          for (const tn of tns) {
            const m = tagMaskForTypeName(tn, v.jsonDecoded);
            if (!m) return 0;
            mask |= m;
          }
          return mask | extraNull;
        }
        if (v.boundCall) return T_FN;
        if (v.strPattern) return T_STR;
        if (v.typeName) {
          const m = tagMaskForTypeName(v.typeName, v.jsonDecoded);
          if (m) return m | extraNull;
        }
        if (v.domCell) return T_OBJ | extraNull;
        if (v.objectOrNull) return v.notNull ? (T_OBJ | T_FN) : (T_NULL | T_OBJ | T_FN);
        if (v.jsonDecoded) return T_NULL | T_BOOL | T_NUM | T_STR | T_OBJ;
      }
      return 0;
    };
    const tagsA = jsTypeTagsOf(a);
    const tagsB = jsTypeTagsOf(b);
    if (tagsA && tagsB && (tagsA & tagsB) === 0) {
      return D.withFormula(D.concrete(op === '!==', 'boolean', loc), SMT.mkConst(op === '!=='));
    }
    const isNullVal = (v) => !!(v && v.kind === D.V.CONCRETE && v.value === null);
    const isDefNotNull = (v) => {
      if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.TOP) return false;
      if (v.kind === D.V.DISJUNCT) return Array.isArray(v.variants) && v.variants.length > 0 && v.variants.every(isDefNotNull);
      if (v.kind === D.V.CONCRETE) return v.value !== null;
      if (v.kind === D.V.ONE_OF) return Array.isArray(v.values) && v.values.length > 0 && v.values.every(x => x !== null);
      if (v.kind === D.V.OPAQUE) {
        if (v.notNull || v.boundCall || v.domCell || v.strPattern) return true;
        if (v.objectOrNull) return false;
        if (v.typeNames && v.typeNames.size > 0) {
          for (const tn of v.typeNames) {
            if (!tn || tn === 'null' || tn === 'Null' || tn === 'unknown' || tn === 'any') return false;
          }
          return true;
        }
        return !!(v.typeName && v.typeName !== 'null' && v.typeName !== 'Null' && v.typeName !== 'unknown' && v.typeName !== 'any');
      }
      return true;
    };
    if ((isNullVal(a) && isDefNotNull(b)) || (isNullVal(b) && isDefNotNull(a))) {
      return D.withFormula(D.concrete(op === '!==', 'boolean', loc), SMT.mkConst(op === '!=='));
    }
  }

  // ECMA-262 §7.2.14 (IsLooselyEqual) with null/undefined: `x == null` /
  // `x == undefined` is true iff `x` is null, undefined, or an [[IsHTMLDDA]]
  // exotic object (`document.all`). Any provably non-nullish JS value
  // (primitive string/number/boolean/bigint/symbol, closure, non-Proxy heap
  // object, or Disjunct thereof) is guaranteed `!= null` and `!= undefined`.
  if (op === '==' || op === '!=') {
    const isDefNullish = (v) => {
      if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.TOP) return false;
      if (v.kind === D.V.DISJUNCT) {
        return Array.isArray(v.variants) && v.variants.length > 0 && v.variants.every(isDefNullish);
      }
      if (v.kind === D.V.CONCRETE) return v.value === null || v.value === undefined;
      if (v.kind === D.V.ONE_OF) {
        return Array.isArray(v.values) && v.values.length > 0 && v.values.every(x => x === null || x === undefined);
      }
      return false;
    };
    const isDefNonNullish = (v) => {
      if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.TOP) return false;
      if (v.kind === D.V.DISJUNCT) {
        return Array.isArray(v.variants) && v.variants.length > 0 && v.variants.every(isDefNonNullish);
      }
      if (v.kind === D.V.CONCRETE) return v.value !== null && v.value !== undefined;
      if (v.kind === D.V.ONE_OF) {
        return Array.isArray(v.values) && v.values.length > 0 && v.values.every(x => x !== null && x !== undefined);
      }
      if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
          v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
        return true;
      }
      if (v.kind === D.V.OBJECT) {
        return v.typeName !== 'Proxy' && v.typeName !== 'HTMLAllCollection';
      }
      if (v.kind === D.V.OPAQUE) {
        return isNonNullishOpaque(v) || !!(v.notNull && v.jsonDecoded);
      }
      return false;
    };
    const aNullish = isDefNullish(a);
    const bNullish = isDefNullish(b);
    if (aNullish && bNullish) {
      return D.withFormula(D.concrete(op === '==', 'boolean', loc), SMT.mkConst(op === '=='));
    }
    if ((aNullish && isDefNonNullish(b)) || (bNullish && isDefNonNullish(a))) {
      return D.withFormula(D.concrete(op === '!=', 'boolean', loc), SMT.mkConst(op === '!='));
    }
  }

  const mkFolded = (vals) => {
    let uniq;
    if (vals.length <= 1) {
      uniq = vals;
    } else if (vals.length <= 8) {
      uniq = [];
      for (let i = 0; i < vals.length; i++) {
        const rv = vals[i];
        let dup = false;
        for (let j = 0; j < uniq.length; j++) {
          if (Object.is(uniq[j], rv)) { dup = true; break; }
        }
        if (!dup) uniq.push(rv);
      }
    } else {
      const seen = new Set();
      let hasNegZero = false;
      uniq = [];
      for (let i = 0; i < vals.length; i++) {
        const rv = vals[i];
        if (rv === 0 && Object.is(rv, -0)) {
          if (!hasNegZero) { hasNegZero = true; uniq.push(rv); }
        } else if (!seen.has(rv)) {
          seen.add(rv);
          uniq.push(rv);
        }
      }
    }
    const lbls = (labels && labels.size > 0) ? labels : undefined;
    let out = uniq.length === 1
      ? D.concrete(uniq[0], undefined, loc, lbls)
      : D.oneOf(uniq, undefined, loc, lbls);
    if (chainIds && chainIds.length > 0) out = D.withAssumptionIds(out, chainIds);
    return attach(out);
  };
  // Both concrete → fold directly.
  if (a && a.kind === D.V.CONCRETE && b && b.kind === D.V.CONCRETE) {
    const folded = evalJsBinOp(op, a.value, b.value);
    if (folded !== undefined) {
      return mkFolded([folded]);
    }
  }
  const isBoolCmp = (op === '===' || op === '!==' || op === '==' || op === '!=' ||
      op === '<' || op === '<=' || op === '>' || op === '>=' ||
      op === 'in' || op === 'instanceof');
  const isNumericOp = (op === '-' || op === '*' || op === '/' || op === '%' || op === '**' ||
      op === '|' || op === '&' || op === '^' || op === '<<' || op === '>>' || op === '>>>');
  const BOOL_DOMAIN = [false, true];
  const finitePrimValues = (v) => {
    if (!v) return null;
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) return v.values;
    if (v.kind === D.V.OPAQUE && v.typeName === 'Boolean' &&
        !(v.typeNames && v.typeNames.size > 1) && (!isBoolCmp || !v.formula)) {
      return BOOL_DOMAIN;
    }
    return null;
  };
  const aFinite = finitePrimValues(a);
  const bFinite = finitePrimValues(b);
  // Both finite primitive sets → cartesian product, bounded by BOUNDS.ONEOF_PRODUCT_LIMIT.
  if (aFinite && bFinite) {
    const productSize = aFinite.length * bFinite.length;
    if (productSize > BOUNDS.ONEOF_PRODUCT_LIMIT) {
      let ids = chainIds;
      const asm = BOUNDS.bounded(
        ctx, REASONS.UNSOLVABLE_MATH, 'ONEOF_PRODUCT_LIMIT',
        'OneOf Cartesian product (' + productSize + ') exceeded ONEOF_PRODUCT_LIMIT (' +
          BOUNDS.ONEOF_PRODUCT_LIMIT + ') for operator "' + op + '"',
        loc,
        { op, productSize, limit: BOUNDS.ONEOF_PRODUCT_LIMIT }
      );
      if (asm) ids = chainIds.concat([asm.id]);
      if (!plusIsString && (op === '+' || op === '-' || op === '*') &&
          aFinite.every(x => typeof x === 'number' && !Number.isNaN(x)) &&
          bFinite.every(x => typeof x === 'number' && !Number.isNaN(x))) {
        const aLo = Math.min(...aFinite), aHi = Math.max(...aFinite);
        const bLo = Math.min(...bFinite), bHi = Math.max(...bFinite);
        const iv = computeIntervalBinOp(op, aLo, aHi, bLo, bHi);
        if (iv && !(labels && labels.size > 0)) {
          const allInt = aFinite.every(Number.isInteger) && bFinite.every(Number.isInteger);
          let out = D.interval(iv.lo, iv.hi, loc, undefined, allInt);
          if (ids && ids.length > 0) out = D.withAssumptionIds(out, ids);
          return attach(out);
        }
      }
      const resType = plusIsString ? 'String' : (isBoolCmp ? 'Boolean' : (isNumericOp ? 'Number' : null));
      return attach(D.opaque(ids, resType, loc, labels));
    }
    const results = [];
    let anyUnhandled = false;
    for (const va of aFinite) {
      for (const vb of bFinite) {
        const r = evalJsBinOp(op, va, vb);
        if (r !== undefined) results.push(r);
        else if (!primBigIntThrow(op, va, vb)) anyUnhandled = true;
      }
    }
    if (!anyUnhandled && results.length > 0) {
      return mkFolded(results);
    }
  }
  // Concrete × finite primitive set → broadcast.
  if (a && a.kind === D.V.CONCRETE && bFinite) {
    const results = [];
    let anyUnhandled = false;
    for (const vb of bFinite) {
      const r = evalJsBinOp(op, a.value, vb);
      if (r !== undefined) results.push(r);
      else if (!primBigIntThrow(op, a.value, vb)) anyUnhandled = true;
    }
    if (!anyUnhandled && results.length > 0) {
      return mkFolded(results);
    }
  }
  if (b && b.kind === D.V.CONCRETE && aFinite) {
    const results = [];
    let anyUnhandled = false;
    for (const va of aFinite) {
      const r = evalJsBinOp(op, va, b.value);
      if (r !== undefined) results.push(r);
      else if (!primBigIntThrow(op, va, b.value)) anyUnhandled = true;
    }
    if (!anyUnhandled && results.length > 0) {
      return mkFolded(results);
    }
  }
  // Finite-primitive broadcast across Disjuncts of Concrete / OneOf primitives
  // (e.g. `OneOf(['html ', 'text ']) + Disjunct[OneOf(['html', 'text']), undefined]`
  // or `Concrete × Disjunct`), bounded by `BOUNDS.ONEOF_PRODUCT_LIMIT`.
  if ((a && b) && (a.kind === D.V.DISJUNCT || b.kind === D.V.DISJUNCT)) {
    const extractFinitePrims = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      if (v.kind === D.V.CONCRETE) {
        if (v.value !== null && typeof v.value === 'object') return null;
        return [v.value];
      }
      if (v.kind === D.V.OPAQUE && v.typeName === 'Boolean' &&
          !(v.typeNames && v.typeNames.size > 1) && (!isBoolCmp || !v.formula)) {
        return BOOL_DOMAIN;
      }
      if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
        if (v.values.length > BOUNDS.ONEOF_PRODUCT_LIMIT) return null;
        for (let i = 0; i < v.values.length; i++) {
          if (v.values[i] !== null && typeof v.values[i] === 'object') return null;
        }
        return v.values;
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
        const out = [];
        for (let i = 0; i < v.variants.length; i++) {
          const vv = v.variants[i];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind === D.V.CONCRETE) {
            if (vv.value !== null && typeof vv.value === 'object') return null;
            out.push(vv.value);
          } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
            for (let j = 0; j < vv.values.length; j++) {
              if (vv.values[j] !== null && typeof vv.values[j] === 'object') return null;
              out.push(vv.values[j]);
            }
          } else {
            return null;
          }
          if (out.length > BOUNDS.ONEOF_PRODUCT_LIMIT) return null;
        }
        return out.length > 0 ? out : null;
      }
      return null;
    };
    const aPrims = extractFinitePrims(a);
    const bPrims = aPrims ? extractFinitePrims(b) : null;
    if (aPrims && bPrims && aPrims.length * bPrims.length <= BOUNDS.ONEOF_PRODUCT_LIMIT) {
      const results = [];
      let anyUnhandled = false;
      for (let i = 0; i < aPrims.length; i++) {
        for (let j = 0; j < bPrims.length; j++) {
          const r = evalJsBinOp(op, aPrims[i], bPrims[j]);
          if (r !== undefined) results.push(r);
          else if (!primBigIntThrow(op, aPrims[i], bPrims[j])) anyUnhandled = true;
        }
      }
      if (!anyUnhandled && results.length > 0) {
        return mkFolded(results);
      }
    }
  }
  // Interval arithmetic. Covers the loop-counter case:
  // `i + 1` where `i : Interval(lo, hi)` becomes
  // `Interval(lo+1, hi+1)`, so the refined interval on the
  // next back-edge is a precise shift of the previous one.
  // Without this, the binop fell to Top and the loop
  // counter's lattice value collapsed, triggering
  // imprecise-index downstream even for concrete-bound
  // loops.
  if (op === '*' && a && b && !tainted && !(ctx && ctx.tamper && ctx.tamper.builtinProtoTouched) &&
      ((a.kind === D.V.CONCRETE && a.value === 1 && b.kind === D.V.OPAQUE && b.validDateNow) ||
       (b.kind === D.V.CONCRETE && b.value === 1 && a.kind === D.V.OPAQUE && a.validDateNow))) {
    return attach(D.interval(0, 8640000000000000, loc, undefined, true));
  }
  if (a && b && (a.kind === D.V.INTERVAL || a.kind === D.V.CONCRETE) &&
      (b.kind === D.V.INTERVAL || b.kind === D.V.CONCRETE)) {
    const aIsNumericLike = (a.kind === D.V.CONCRETE && typeof a.value === 'number') ||
                           a.kind === D.V.INTERVAL;
    const bIsNumericLike = (b.kind === D.V.CONCRETE && typeof b.value === 'number') ||
                           b.kind === D.V.INTERVAL;
    if (aIsNumericLike && bIsNumericLike) {
      const aLo = a.kind === D.V.INTERVAL ? a.lo : a.value;
      const aHi = a.kind === D.V.INTERVAL ? a.hi : a.value;
      const bLo = b.kind === D.V.INTERVAL ? b.lo : b.value;
      const bHi = b.kind === D.V.INTERVAL ? b.hi : b.value;
      const aIsInt = a.kind === D.V.INTERVAL ? (a.isInt !== false) : Number.isInteger(a.value);
      const bIsInt = b.kind === D.V.INTERVAL ? (b.isInt !== false) : Number.isInteger(b.value);
      const bothInt = aIsInt && bIsInt;
      const intervalResult = computeIntervalBinOp(op, aLo, aHi, bLo, bHi);
      if (intervalResult) {
        const resultLo = intervalResult.lo;
        const resultHi = intervalResult.hi;
        let out;
        if (resultLo === resultHi && Number.isFinite(resultLo)) {
          out = D.concrete(resultLo, 'number', loc, labels);
        } else {
          out = D.interval(resultLo, resultHi, loc, labels, bothInt);
        }
        if (chainIds && chainIds.length > 0) out = D.withAssumptionIds(out, chainIds);
        return attach(out);
      }
      if (isNumericOp || op === '+') {
        return attach(D.opaque(chainIds, 'Number', loc, labels));
      }
    }
  }
  // Relational comparison (`<`, `<=`, `>`, `>=`) on exact numeric bounds
  // (`Concrete`, `OneOf`, `Interval`, or `Disjunct` of numeric variants):
  // folds definite outcomes like `Interval(1, +Inf) < (1 | Interval(0, 1)) === false`.
  if ((op === '<' || op === '<=' || op === '>' || op === '>=') && a && b) {
    const numBounds = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return null;
      let lo = Infinity;
      let hi = -Infinity;
      for (let i = 0; i < vs.length; i++) {
        const vv = vs[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind === D.V.CONCRETE && typeof vv.value === 'number' && !Number.isNaN(vv.value)) {
          if (vv.value < lo) lo = vv.value;
          if (vv.value > hi) hi = vv.value;
        } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
          for (let j = 0; j < vv.values.length; j++) {
            const x = vv.values[j];
            if (typeof x !== 'number' || Number.isNaN(x)) return null;
            if (x < lo) lo = x;
            if (x > hi) hi = x;
          }
        } else if (vv.kind === D.V.INTERVAL) {
          if (vv.lo < lo) lo = vv.lo;
          if (vv.hi > hi) hi = vv.hi;
        } else {
          return null;
        }
      }
      return lo <= hi ? { lo, hi } : null;
    };
    const ab = numBounds(a);
    const bb = numBounds(b);
    if (ab && bb) {
      let ans = null;
      if (op === '<') {
        if (ab.hi < bb.lo) ans = true;
        else if (ab.lo >= bb.hi) ans = false;
      } else if (op === '<=') {
        if (ab.hi <= bb.lo) ans = true;
        else if (ab.lo > bb.hi) ans = false;
      } else if (op === '>') {
        if (ab.lo > bb.hi) ans = true;
        else if (ab.hi <= bb.lo) ans = false;
      } else if (op === '>=') {
        if (ab.lo >= bb.hi) ans = true;
        else if (ab.hi < bb.lo) ans = false;
      }
      if (ans !== null) return attach(D.concrete(ans, 'boolean', loc));
    }
  }
  // Distribute `+` pointwise when one side is a Concrete string/number and the
  // other side is a Disjunct (`"https://api.example.com/search?" + ("q=<*>" | "q")`
  // or `(Interval(0, Infinity) | Opaque('Number')) + 1`), preserving per-variant
  // Concrete strings, `strPattern`s, and numeric Intervals in O(|variants|).
  if (op === '+' && a && b &&
      (plusIsString ||
       (a.kind === D.V.CONCRETE && typeof a.value === 'number') ||
       (b.kind === D.V.CONCRETE && typeof b.value === 'number')) &&
      ((a.kind === D.V.CONCRETE && b.kind === D.V.DISJUNCT) ||
       (b.kind === D.V.CONCRETE && a.kind === D.V.DISJUNCT))) {
    const disj = a.kind === D.V.DISJUNCT ? a : b;
    const isLeftDisj = a.kind === D.V.DISJUNCT;
    let acc = null;
    for (let vi = 0; vi < disj.variants.length; vi++) {
      const vv = disj.variants[vi];
      const part = isLeftDisj ? computeBinOp('+', vv, b, loc, db, ctx) : computeBinOp('+', a, vv, loc, db, ctx);
      acc = acc ? D.join(acc, part) : part;
    }
    if (acc) return acc;
  }
  // Distribute `+` pointwise when one side is a small finite primitive OneOf
  // (e.g. `(location.protocol === 'https:' ? 'wss:' : 'ws:') + '//' + location.host`)
  // and the other side is non-concrete, preserving exact per-variant prefixes
  // and SMT formulas instead of collapsing to an over-broad common affix.
  if (op === '+' && plusIsString && a && b &&
      ((a.kind === D.V.ONE_OF && b.kind !== D.V.CONCRETE) ||
       (b.kind === D.V.ONE_OF && a.kind !== D.V.CONCRETE))) {
    const one = a.kind === D.V.ONE_OF ? a : b;
    const other = a.kind === D.V.ONE_OF ? b : a;
    const isLeftOne = a.kind === D.V.ONE_OF;
    const otherVars = D.disjunctVariants(other);
    if (Array.isArray(one.values) && one.values.length >= 2 && one.values.length <= 4 &&
        otherVars.length > 0 && one.values.length * otherVars.length <= 8 &&
        one.values.every(ov => typeof ov === 'string' || typeof ov === 'number' || typeof ov === 'boolean')) {
      let acc = null;
      for (let oi = 0; oi < one.values.length; oi++) {
        const ov = one.values[oi];
        let cv = D.concrete(ov, typeof ov, loc, one.labels);
        if (one.assumptionIds && one.assumptionIds.length > 0) {
          cv = D.withAssumptionIds(cv, one.assumptionIds);
        }
        const part = isLeftOne ? computeBinOp('+', cv, other, loc, db, ctx) : computeBinOp('+', other, cv, loc, db, ctx);
        acc = acc ? D.join(acc, part) : part;
      }
      if (acc) return acc;
    }
  }
  // Helper: preserve static string prefix/suffix when concatenating a
  // concrete string (or existing strPattern) with an Opaque value so
  // URL-origin extraction (csp-derive) and URL patterns (fetch-trace)
  // stay precise even when the interpolated operand has no SMT formula.
  const attachStrPattern = (val) => {
    if (!plusIsString || !val || val.kind !== D.V.OPAQUE) return val;
    const primStr = (v) => (v && v.kind === D.V.CONCRETE &&
      (typeof v.value === 'string' || typeof v.value === 'number' || typeof v.value === 'boolean'))
      ? String(v.value) : null;
    const lcp2 = (x, y) => {
      let i = 0;
      const n = Math.min(x.length, y.length);
      while (i < n && x.charCodeAt(i) === y.charCodeAt(i)) i++;
      return x.slice(0, i);
    };
    const lcs2 = (x, y) => {
      let i = 0;
      const n = Math.min(x.length, y.length);
      while (i < n && x.charCodeAt(x.length - 1 - i) === y.charCodeAt(y.length - 1 - i)) i++;
      return i > 0 ? x.slice(x.length - i) : '';
    };
    const commonAffix = (v, isPrefix) => {
      if (!v || v.kind === D.V.BOTTOM) return '';
      const vars = D.disjunctVariants(v);
      let acc = null;
      for (let vi = 0; vi < vars.length; vi++) {
        const vv = vars[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        let part = '';
        const ps = primStr(vv);
        if (ps !== null) {
          part = ps;
        } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
          let pAcc = null;
          for (let oi = 0; oi < vv.values.length; oi++) {
            const ov = vv.values[oi];
            if (typeof ov !== 'string' && typeof ov !== 'number' && typeof ov !== 'boolean') {
              pAcc = '';
              break;
            }
            const os = String(ov);
            pAcc = pAcc === null ? os : (isPrefix ? lcp2(pAcc, os) : lcs2(pAcc, os));
            if (!pAcc) break;
          }
          part = pAcc || '';
        } else if (vv.kind === D.V.OPAQUE && vv.strPattern) {
          part = isPrefix ? (vv.strPattern.prefix || '') : (vv.strPattern.suffix || '');
        }
        if (!part) return '';
        acc = acc === null ? part : (isPrefix ? lcp2(acc, part) : lcs2(acc, part));
        if (!acc) return '';
      }
      return acc || '';
    };
    const intersectOrderedSegs = (acc, segs) => {
      if (!acc || acc.length === 0 || !segs || segs.length === 0) return [];
      const out = [];
      let bi = 0;
      let bo = 0;
      for (let ai = 0; ai < acc.length && bi < segs.length; ai++) {
        const segA = acc[ai];
        if (!segA) continue;
        let matched = false;
        for (let j = bi; j < segs.length; j++) {
          const startOff = j === bi ? bo : 0;
          const idx = segs[j].indexOf(segA, startOff);
          if (idx >= 0) {
            out.push(segA);
            bi = j;
            bo = idx + segA.length;
            matched = true;
            break;
          }
        }
        if (matched) continue;
        let ao = 0;
        for (let j = bi; j < segs.length; j++) {
          if (j === bi && bo > 0) continue;
          const segB = segs[j];
          if (!segB) continue;
          const idx = segA.indexOf(segB, ao);
          if (idx >= 0) {
            out.push(segB);
            ao = idx + segB.length;
            bi = j + 1;
            bo = 0;
          }
        }
      }
      return out;
    };
    const commonContains = (v, vPre, vSuf) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      const vars = D.disjunctVariants(v);
      if (vars.length === 0) return null;
      const preLen = vPre ? vPre.length : 0;
      const sufLen = vSuf ? vSuf.length : 0;
      let firstLcp = null;
      let firstLcsuf = null;
      const allSegs = [];
      let seedIdx = 0;
      for (let i = 0; i < vars.length; i++) {
        const vv = vars[i];
        let segs = null;
        const ps = primStr(vv);
        if (ps !== null) {
          const inner = ps.slice(preLen, sufLen > 0 ? ps.length - sufLen : ps.length);
          if (inner.length > 0) segs = [inner];
        } else if (vv && vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
          let lcpOne = null;
          let lcsOne = null;
          let minInnerLen = Number.POSITIVE_INFINITY;
          for (let oi = 0; oi < vv.values.length; oi++) {
            const ov = vv.values[oi];
            if (typeof ov !== 'string' && typeof ov !== 'number' && typeof ov !== 'boolean') {
              lcpOne = '';
              lcsOne = '';
              break;
            }
            const os = String(ov);
            const inner = os.slice(preLen, sufLen > 0 ? os.length - sufLen : os.length);
            if (inner.length < minInnerLen) minInnerLen = inner.length;
            lcpOne = lcpOne === null ? inner : lcp2(lcpOne, inner);
            lcsOne = lcsOne === null ? inner : lcs2(lcsOne, inner);
            if (!lcpOne && !lcsOne) break;
          }
          if (lcpOne && lcsOne) {
            if (lcpOne.length + lcsOne.length <= minInnerLen) segs = [lcpOne, lcsOne];
            else segs = [lcsOne.length >= lcpOne.length ? lcsOne : lcpOne];
          } else if (lcpOne) {
            segs = [lcpOne];
          } else if (lcsOne) {
            segs = [lcsOne];
          }
        } else {
          const sp = vv && (vv.strPattern || (vv.kind === D.V.STR_PATTERN ? vv.pattern : null));
          if (sp) {
            const s = [];
            if (sp.prefix && sp.prefix.length > preLen) s.push(sp.prefix.slice(preLen));
            if (sp.contains && sp.contains.length > 0) {
              const list = Array.isArray(sp.contains) ? sp.contains : Array.from(sp.contains);
              for (let ci = 0; ci < list.length; ci++) {
                if (list[ci]) s.push(list[ci]);
              }
            }
            if (sp.suffix && sp.suffix.length > sufLen && (s.length === 0 || sp.exactWrap)) {
              s.push(sufLen > 0 ? sp.suffix.slice(0, sp.suffix.length - sufLen) : sp.suffix);
            }
            if (s.length > 0) segs = s;
          }
        }
        if (!segs || segs.length === 0) return null;
        allSegs.push(segs);
        if (segs[0].length < allSegs[seedIdx][0].length) seedIdx = i;
        firstLcp = firstLcp === null ? segs[0] : lcp2(firstLcp, segs[0]);
        firstLcsuf = firstLcsuf === null ? segs[0] : lcs2(firstLcsuf, segs[0]);
      }
      let accExact = allSegs[seedIdx];
      for (let i = 0; i < allSegs.length && accExact.length > 0; i++) {
        if (i === seedIdx) continue;
        accExact = intersectOrderedSegs(accExact, allSegs[i]);
      }
      if (accExact && accExact.length > 0) {
        if (firstLcp && firstLcp.length > 0 && !accExact[0].startsWith(firstLcp)) {
          let nonOverlapping = true;
          for (let i = 0; i < allSegs.length; i++) {
            const segs = allSegs[i];
            if (segs[0].indexOf(accExact[0], firstLcp.length) >= 0) continue;
            let inTail = false;
            for (let k = 1; k < segs.length; k++) {
              if (segs[k].indexOf(accExact[0]) >= 0) { inTail = true; break; }
            }
            if (!inTail) { nonOverlapping = false; break; }
          }
          if (nonOverlapping) return [firstLcp].concat(accExact);
        }
        return accExact;
      }
      if (firstLcp && firstLcsuf) {
        let nonOverlapping = true;
        for (let i = 0; i < allSegs.length; i++) {
          if (allSegs[i][0].length < firstLcp.length + firstLcsuf.length) {
            nonOverlapping = false;
            break;
          }
        }
        if (nonOverlapping) return [firstLcp, firstLcsuf];
        return firstLcsuf.length >= firstLcp.length ? [firstLcsuf] : [firstLcp];
      }
      if (firstLcp) return [firstLcp];
      if (firstLcsuf) return [firstLcsuf];
      return null;
    };
    const minAffixLen = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      const vars = D.disjunctVariants(v);
      if (vars.length === 0) return null;
      let minLen = Number.POSITIVE_INFINITY;
      for (let vi = 0; vi < vars.length; vi++) {
        const vv = vars[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        const ps = primStr(vv);
        if (ps !== null) {
          if (ps.length < minLen) minLen = ps.length;
        } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
          for (let oi = 0; oi < vv.values.length; oi++) {
            const ov = vv.values[oi];
            if (typeof ov !== 'string' && typeof ov !== 'number' && typeof ov !== 'boolean') return null;
            const len = String(ov).length;
            if (len < minLen) minLen = len;
          }
        } else {
          const sp = vv && (vv.strPattern || (vv.kind === D.V.STR_PATTERN ? vv.pattern : null));
          if (sp && Array.isArray(sp.exactParts)) {
            let sum = 0;
            for (let pi = 0; pi < sp.exactParts.length; pi++) {
              if (typeof sp.exactParts[pi] === 'string') sum += sp.exactParts[pi].length;
            }
            if (sum < minLen) minLen = sum;
          } else if (sp && (sp.exactWrap || (sp.contains && sp.contains.length > 0))) {
            let sum = (sp.prefix ? sp.prefix.length : 0) + (sp.suffix ? sp.suffix.length : 0);
            if (sum < minLen) minLen = sum;
          } else {
            return null;
          }
        }
      }
      return Number.isFinite(minLen) ? minLen : null;
    };
    const trimOverlapSuffix = (v, vPre, vSuf) => {
      if (!vSuf || !vPre) return vSuf;
      const mLen = minAffixLen(v);
      if (mLen === null) return '';
      const avail = mLen - vPre.length;
      if (avail <= 0) return '';
      return avail >= vSuf.length ? vSuf : vSuf.slice(vSuf.length - avail);
    };
    const trimOverlapPrefix = (v, vPre, vSuf) => {
      if (!vPre || !vSuf) return vPre;
      const mLen = minAffixLen(v);
      if (mLen === null) return '';
      const avail = mLen - vSuf.length;
      if (avail <= 0) return '';
      return avail >= vPre.length ? vPre : vPre.slice(0, avail);
    };
    const aConc = primStr(a);
    const bConc = primStr(b);
    const aPre = commonAffix(a, true);
    const aSuf = commonAffix(a, false);
    const bPre = commonAffix(b, true);
    const bSuf = commonAffix(b, false);
    const aCont = aConc === null ? commonContains(a, aPre, aSuf) : null;
    const bCont = bConc === null ? commonContains(b, bPre, bSuf) : null;
    const pre = aConc !== null ? (aConc + bPre) : aPre;
    const suf = bConc !== null ? (aSuf + bConc) : bSuf;
    let contains = null;
    if (aConc !== null) {
      contains = bCont ? Object.freeze(bCont.slice()) : null;
    } else if (bConc !== null) {
      contains = aCont ? Object.freeze(aCont.slice()) : null;
    } else {
      const aSufMid = trimOverlapSuffix(a, aPre, aSuf);
      const bPreMid = trimOverlapPrefix(b, bPre, bSuf);
      const mid = aSufMid + bPreMid;
      if (aCont || mid || bCont) {
        const merged = [];
        const seen = new Set();
        const pushSeg = (s) => {
          if (s && !seen.has(s)) { seen.add(s); merged.push(s); }
        };
        if (aCont) for (let i = 0; i < aCont.length; i++) pushSeg(aCont[i]);
        if (mid) pushSeg(mid);
        if (bCont) for (let i = 0; i < bCont.length; i++) pushSeg(bCont[i]);
        if (merged.length > 0) contains = Object.freeze(merged);
      }
    }
    const isSingleHoleOperand = (v) => {
      if (!v || v.kind !== D.V.OPAQUE) return false;
      if (v.strPattern && v.strPattern.exactWrap) return true;
      if (v.labels && v.labels.size > 0) {
        if (v.strPattern) return false;
        return !!(v.sanitizedFor && v.sanitizedFor.has('atom'));
      }
      // Untainted opaque proven free of HTML/quote delimiters (`!< !> !" !'`)
      // or carrying no built HTML summary is a safe single trusted hole.
      if (!v.sanitizedFor) return !v.strPattern;
      for (const tok of v.sanitizedFor) {
        if (typeof tok === 'string' && tok.startsWith('H:end:')) {
          return tok === 'H:end:data' &&
            v.sanitizedFor.has('!<') && v.sanitizedFor.has('!>') &&
            v.sanitizedFor.has('!"') && v.sanitizedFor.has("!'");
        }
      }
      return !v.strPattern;
    };
    const exactWrap = !!(!contains && (pre || suf) && (
      (aConc !== null && bConc === null && isSingleHoleOperand(b)) ||
      (bConc !== null && aConc === null && isSingleHoleOperand(a))
    ));
    const exactPartsAndSymsOf = (v, vConc) => {
      if (vConc !== null) {
        return vConc.length > 0 ? { parts: [vConc], syms: [null] } : { parts: [], syms: [] };
      }
      if (!v) return null;
      if (v.kind === D.V.INTERVAL) {
        // ECMA-262 §21.4.1.1: non-negative integer timestamp interval [0, 8.64e15]
        // from `Date.now()` / `1 * new Date()` / `+new Date()` always formats as
        // pure ASCII digits `/^[0-9]+$/` and receives a fresh symbolic hole token.
        if (v.isInt !== false && v.lo === 0 && v.hi === 8640000000000000 &&
            !(v.labels && v.labels.size > 0) && ctx && ctx.alloc) {
          const sym = 'd' + (++ctx.alloc.nextExactHoleId);
          return { parts: [null], syms: [sym] };
        }
        return { parts: [null], syms: [null] };
      }
      if (v.kind === D.V.OPAQUE) {
        if (v.strPattern && Array.isArray(v.strPattern.exactParts)) {
          const ps = v.strPattern.exactParts;
          const ss = Array.isArray(v.strPattern.exactHoleSyms) && v.strPattern.exactHoleSyms.length === ps.length
            ? v.strPattern.exactHoleSyms
            : null;
          return { parts: ps, syms: ss };
        }
        if (!v.strPattern) return { parts: [null], syms: [null] };
      }
      return null;
    };
    let exactParts = null;
    let exactHoleSyms = null;
    {
      const apObj = exactPartsAndSymsOf(a, aConc);
      const bpObj = exactPartsAndSymsOf(b, bConc);
      if (apObj && bpObj && (pre || suf || contains)) {
        const comb = [];
        const combSyms = [];
        const pushPart = (p, s) => {
          if (p === '') return;
          if (typeof p === 'string') {
            if (comb.length > 0 && typeof comb[comb.length - 1] === 'string') {
              comb[comb.length - 1] += p;
            } else {
              comb.push(p);
              combSyms.push(null);
            }
          } else if (comb.length === 0 || comb[comb.length - 1] !== null) {
            comb.push(null);
            combSyms.push(typeof s === 'string' ? s : null);
          } else {
            combSyms[combSyms.length - 1] = null;
          }
        };
        const ap = apObj.parts;
        const asy = apObj.syms;
        for (let i = 0; i < ap.length; i++) pushPart(ap[i], asy ? asy[i] : null);
        const bp = bpObj.parts;
        const bsy = bpObj.syms;
        for (let i = 0; i < bp.length; i++) pushPart(bp[i], bsy ? bsy[i] : null);
        if (comb.length > 0) {
          exactParts = Object.freeze(comb);
          if (!(val.labels && val.labels.size > 0)) {
            let hasAnySym = false;
            let allHolesHaveSym = true;
            for (let i = 0; i < comb.length; i++) {
              if (comb[i] === null) {
                if (typeof combSyms[i] === 'string') hasAnySym = true;
                else { allHolesHaveSym = false; break; }
              }
            }
            if (hasAnySym && allHolesHaveSym) {
              exactHoleSyms = Object.freeze(combSyms);
            }
          }
        }
      }
    }
    const isFresh = !(val.labels && val.labels.size > 0) &&
      !!((a && (a.freshRandom || a.freshExpando)) || (b && (b.freshRandom || b.freshExpando)));
    const kdOf = (v) => {
      if (!v || v.kind !== D.V.OPAQUE) return null;
      if (v.keyDerive) return v.keyDerive;
      if (v.singletonKeyId) {
        return { baseId: v.singletonKeyId, extraMin: 0, exactLen: true, pre: '', suf: '' };
      }
      return null;
    };
    const minStrLenOf = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return 0;
      const vars = D.disjunctVariants(v);
      if (vars.length === 0) return 0;
      let minL = Infinity;
      for (let vi = 0; vi < vars.length; vi++) {
        const vv = vars[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        let l = 0;
        if (vv.kind === D.V.CONCRETE) {
          if (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function' && typeof vv.value !== 'symbol')) {
            l = String(vv.value).length;
          }
        } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
          let ol = Infinity;
          for (let oi = 0; oi < vv.values.length; oi++) {
            const ov = vv.values[oi];
            if (ov === null || (typeof ov !== 'object' && typeof ov !== 'function' && typeof ov !== 'symbol')) {
              const sLen = String(ov).length;
              if (sLen < ol) ol = sLen;
            } else {
              ol = 0;
              break;
            }
          }
          l = Number.isFinite(ol) ? ol : 0;
        } else if (vv.kind === D.V.INTERVAL) {
          l = 1;
        } else if (vv.kind === D.V.STR_PATTERN) {
          l = (vv.prefix ? vv.prefix.length : 0) + (vv.suffix ? vv.suffix.length : 0);
        } else if (vv.kind === D.V.OPAQUE) {
          if (vv.typeName === 'Number' || vv.typeName === 'Boolean' || vv.typeName === 'BigInt') {
            l = 1;
          } else if (vv.strPattern && typeof vv.strPattern === 'object') {
            const sp = vv.strPattern;
            const pLen = (sp.prefix ? sp.prefix.length : 0) + (sp.suffix ? sp.suffix.length : 0);
            l = typeof sp.minLength === 'number' ? Math.max(pLen, sp.minLength) : pLen;
          }
        }
        if (l < minL) minL = l;
        if (minL === 0) return 0;
      }
      return Number.isFinite(minL) ? minL : 0;
    };
    let nextKeyDerive = null;
    if (!(val.labels && val.labels.size > 0)) {
      const da = kdOf(a);
      const db = kdOf(b);
      if (da && !db) {
        if (bConc !== null) {
          nextKeyDerive = Object.freeze({
            baseId: da.baseId,
            extraMin: da.extraMin + bConc.length,
            exactLen: da.exactLen,
            pre: da.pre,
            suf: da.suf !== null ? (da.suf + bConc) : null,
          });
        } else {
          const bMin = minStrLenOf(b);
          if (bMin > 0 || da.extraMin > 0) {
            nextKeyDerive = Object.freeze({
              baseId: da.baseId,
              extraMin: da.extraMin + bMin,
              exactLen: false,
              pre: da.pre,
              suf: null,
            });
          }
        }
      } else if (db && !da) {
        if (aConc !== null) {
          nextKeyDerive = Object.freeze({
            baseId: db.baseId,
            extraMin: db.extraMin + aConc.length,
            exactLen: db.exactLen,
            pre: db.pre !== null ? (aConc + db.pre) : null,
            suf: db.suf,
          });
        } else {
          const aMin = minStrLenOf(a);
          if (aMin > 0 || db.extraMin > 0) {
            nextKeyDerive = Object.freeze({
              baseId: db.baseId,
              extraMin: db.extraMin + aMin,
              exactLen: false,
              pre: null,
              suf: db.suf,
            });
          }
        }
      }
    }
    let nextDomTokens = null;
    const valHasDomTokens = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      if (v.domTokens) return true;
      if (v.kind === D.V.DISJUNCT) {
        const vs = D.disjunctVariants(v);
        for (let i = 0; i < vs.length; i++) if (vs[i] && vs[i].domTokens) return true;
      }
      return false;
    };
    if (valHasDomTokens(a) || valHasDomTokens(b)) {
      const ta = D.domTokensFromValue(a, 'string');
      const tb = ta ? D.domTokensFromValue(b, 'string') : null;
      if (ta && tb) {
        const sideHasAsciiWsBoundary = (v, vConc, isEnd) => {
          const re = isEnd ? /[ \t\n\f\r]$/ : /^[ \t\n\f\r]/;
          if (vConc !== null) return vConc.length === 0 || re.test(vConc);
          const vs = D.disjunctVariants(v);
          let any = false;
          for (let i = 0; i < vs.length; i++) {
            const vv = vs[i];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            any = true;
            if (vv.kind === D.V.CONCRETE) {
              if (typeof vv.value === 'string' && (vv.value.length === 0 || re.test(vv.value))) continue;
              return false;
            }
            if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
              if (vv.values.every(x => typeof x === 'string' && (x.length === 0 || re.test(x)))) continue;
              return false;
            }
            if (vv.kind === D.V.OPAQUE) {
              if (vv.domTokens && vv.domTokens.tokens.size === 0) continue;
              const affix = vv.strPattern && (isEnd ? vv.strPattern.suffix : vv.strPattern.prefix);
              if (typeof affix === 'string' && affix.length > 0 && re.test(affix)) continue;
            }
            return false;
          }
          return any;
        };
        if (sideHasAsciiWsBoundary(a, aConc, true) || sideHasAsciiWsBoundary(b, bConc, false)) {
          nextDomTokens = D.mergeDomTokens(ta, tb);
        }
      }
    }
    let outVal = val;
    if (pre || suf || contains || isFresh || nextKeyDerive || nextDomTokens) {
      const patch = {};
      if (pre || suf || contains) {
        const sp = { prefix: pre, suffix: suf };
        if (exactWrap) sp.exactWrap = true;
        if (contains) sp.contains = contains;
        if (exactParts) sp.exactParts = exactParts;
        if (exactHoleSyms) sp.exactHoleSyms = exactHoleSyms;
        patch.strPattern = Object.freeze(sp);
      }
      if (isFresh) patch.freshExpando = true;
      if (nextKeyDerive) patch.keyDerive = nextKeyDerive;
      if (nextDomTokens) patch.domTokens = nextDomTokens;
      outVal = Object.freeze(Object.assign({}, val, patch));
    }
    // ECMA-262 §13.15.3 + §7.1.17: `prim + ""` / `"" + prim` on a non-object
    // primitive (excluding Symbol, which throws TypeError) is `ToString(prim)`
    // and preserves key-exclusion facts (`!__proto__`, `!constructor`, `!prototype`).
    if ((aConc === '' && b) || (bConc === '' && a)) {
      const other = aConc === '' ? b : a;
      const otherIsPrim = D.disjunctVariants(other).every((vv) => {
        if (!vv || vv.kind === D.V.BOTTOM) return true;
        if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) return true;
        if (vv.kind === D.V.CONCRETE) {
          return vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function' && typeof vv.value !== 'symbol');
        }
        if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
          return vv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function' && typeof x !== 'symbol'));
        }
        if (vv.kind === D.V.OPAQUE) {
          const tn = vv.typeName;
          return tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt';
        }
        return false;
      });
      if (otherIsPrim) {
        const excl = [];
        if (D.valueExcludesKey(other, '!__proto__')) excl.push('!__proto__');
        if (D.valueExcludesKey(other, '!constructor')) excl.push('!constructor');
        if (D.valueExcludesKey(other, '!prototype')) excl.push('!prototype');
        if (excl.length > 0) {
          const curSan = outVal.sanitizedFor ? new Set(outVal.sanitizedFor) : new Set();
          for (let ei = 0; ei < excl.length; ei++) curSan.add(excl[ei]);
          outVal = D.withSanitizedFor(outVal, curSan);
        }
      }
    }
    return outVal;
  };

  const isBigIntVal = (v) => !!(v && (
    (v.kind === D.V.CONCRETE && typeof v.value === 'bigint') ||
    (v.kind === D.V.OPAQUE && v.typeName === 'BigInt') ||
    (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 && v.values.every(x => typeof x === 'bigint'))
  ));
  const isBigIntArith = !plusIsString && (isNumericOp || op === '+') &&
    (isBigIntVal(a) || isBigIntVal(b));
  const isNumPlusSide = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    for (const vv of D.disjunctVariants(v)) {
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.INTERVAL) continue;
      if (vv.kind === D.V.CONCRETE &&
          (typeof vv.value === 'number' || typeof vv.value === 'boolean' || vv.value === null || vv.value === undefined)) {
        continue;
      }
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
          vv.values.every(x => typeof x === 'number' || typeof x === 'boolean' || x === null || x === undefined)) {
        continue;
      }
      if (vv.kind === D.V.OPAQUE && (vv.typeName === 'Number' || vv.typeName === 'Boolean')) continue;
      return false;
    }
    return true;
  };
  const plusIsNumber = op === '+' && !plusIsString && isNumPlusSide(a) && isNumPlusSide(b);
  const plusCannotBeBigInt = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return true;
    for (const vv of D.disjunctVariants(v)) {
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
      if (vv.kind === D.V.CONCRETE) {
        if (typeof vv.value === 'bigint') return false;
        if (vv.value !== null && (typeof vv.value === 'object' || typeof vv.value === 'function')) return false;
        continue;
      }
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
        if (!vv.values.every(x => typeof x !== 'bigint' && (x === null || (typeof x !== 'object' && typeof x !== 'function')))) {
          return false;
        }
        continue;
      }
      if (vv.kind === D.V.OPAQUE) {
        if (vv.jsonDecoded || vv.jsonOrProto) continue;
        const tns = vv.typeName ? D.allTypeNames(vv) : null;
        if (tns && tns.size > 0) {
          let ok = true;
          for (const tn of tns) {
            if (tn !== 'String' && tn !== 'Number' && tn !== 'Boolean' && tn !== 'Symbol') {
              ok = false; break;
            }
          }
          if (ok) continue;
        }
        return false;
      }
      return false;
    }
    return true;
  };
  const fallbackResType = plusIsString ? 'String'
    : (isBoolCmp ? 'Boolean'
      : (isBigIntArith ? 'BigInt'
        : ((isNumericOp || plusIsNumber) ? 'Number' : null)));

  // ECMA-262 §13.15.3: ApplyStringOrNumericBinaryOperator (`+`) always produces
  // String, Number, or BigInt (or throws TypeError on mixed Number/BigInt).
  // When either side is a non-BigInt numeric/boolean/null/undefined value (so
  // BigInt + Number throws TypeError) or neither side can produce BigInt, the
  // normal return value is strictly `String | Number` (inside JSON closure).
  if (op === '+' && !fallbackResType) {
    const noBigInt = isNumPlusSide(a) || isNumPlusSide(b) ||
      (plusCannotBeBigInt(a) && plusCannotBeBigInt(b));
    const types = noBigInt ? ['String', 'Number'] : ['String', 'Number', 'BigInt'];
    const base = D.withTypeNames(D.opaque(chainIds, null, loc, labels), types);
    return attach(base);
  }

  // Opaque on either side propagates with merged chain + labels
  // (tagging string concatenation with `'String'` and comparisons
  // with `'Boolean'` so short-circuit `&&` / `||` merge Phis narrow
  // accurately on Layer 2).
  if ((a && a.kind === D.V.OPAQUE) || (b && b.kind === D.V.OPAQUE)) {
    return attach(attachStrPattern(D.opaque(chainIds, fallbackResType, loc, labels)));
  }
  // Operands are of kinds we don't know how to combine for this
  // operator (e.g. Interval + StrPattern). Result is Top with
  // the merged labels and assumption chain.
  if (plusIsString) {
    return attach(attachStrPattern(D.opaque(chainIds, 'String', loc, labels)));
  }
  if (isBoolCmp) {
    return attach(D.opaque(chainIds, 'Boolean', loc, labels));
  }
  if (isBigIntArith) {
    return attach(D.opaque(chainIds, 'BigInt', loc, labels));
  }
  if (isNumericOp || plusIsNumber) {
    return attach(D.opaque(chainIds, 'Number', loc, labels));
  }
  return attach(D.top(loc, labels, chainIds.length > 0 ? chainIds : null));
}

// computeIntervalBinOp — interval arithmetic. Returns
// { lo, hi } or null if the op isn't interval-compatible.
// Infinity-safe: ∞ ± x = ∞ and ∞ - ∞ (or any NaN operand /
// result) returns null so the caller falls back cleanly to
// `Opaque('Number')` instead of constructing `[NaN, NaN]`.
function computeIntervalBinOp(op, aLo, aHi, bLo, bHi) {
  if (Number.isNaN(aLo) || Number.isNaN(aHi) || Number.isNaN(bLo) || Number.isNaN(bHi)) {
    return null;
  }
  if (op === '+') {
    const lo = aLo + bLo;
    const hi = aHi + bHi;
    if (Number.isNaN(lo) || Number.isNaN(hi)) return null;
    return { lo, hi };
  }
  if (op === '-') {
    const lo = aLo - bHi;
    const hi = aHi - bLo;
    if (Number.isNaN(lo) || Number.isNaN(hi)) return null;
    return { lo, hi };
  }
  if (op === '*') {
    // Multiplication flips sign based on operand signs; we
    // take the min/max of the four corner products. Avoids
    // the need for a separate sign analysis for the common
    // loop case.
    const corners = [aLo * bLo, aLo * bHi, aHi * bLo, aHi * bHi];
    let lo = Infinity, hi = -Infinity;
    for (const c of corners) {
      if (Number.isNaN(c)) return null;
      if (c < lo) lo = c;
      if (c > hi) hi = c;
    }
    return { lo, hi };
  }
  // Comparison ops not modelled here — the caller's
  // existing paths handle concrete/oneOf comparisons; for
  // intervals a comparison against a literal is a Boolean
  // lattice value that collapses to Top unless refinement
  // has already narrowed it.
  return null;
}

// --- Build an SMT formula for a binary op result -------------------------
//
// Given two operand Values and a JS operator, produce the SMT
// formula representing the result. The formula composes the
// operand formulas via the appropriate SMT-LIB primitive:
//
//   '+'  on string operands → str.++
//   '+'  on numeric operands → +
//   '-', '*', '/', '%'        → arith
//   '==', '===', '<', etc.    → cmp
//   logical / bitwise         → not yet (returns null)
//
// Returns null when no operand has a formula or when the op
// doesn't have an SMT translation. Callers handle null by
// leaving the result without a formula (which makes it opaque
// to the SMT layer — consumers fall back to label-based
// reasoning).
// Strictly iterative check: true iff `f` denotes a guaranteed finite JS
// integer (concrete int, string length/indexOf, or integer arithmetic/ite over
// guaranteed integers) — never a JS float (`0.5`), `NaN`, `Infinity`, or string.
function isGuaranteedIntFormula(f) {
  if (!f || f.incompatible || f.isBool || f.stringResult) return false;
  if (f.value) return f.value.kind === 'int';
  const root = f.ast;
  if (!root) return false;
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) return false;
    if (n.int !== undefined) continue;
    if (n.op === 'str.len' || n.op === 'str.indexof' || n.op === 'js.lastIndexOf') continue;
    if ((n.op === '+' || n.op === '-' || n.op === '*') && Array.isArray(n.args) && n.args.length > 0) {
      for (let i = 0; i < n.args.length; i++) stack.push(n.args[i]);
      continue;
    }
    if (n.op === 'ite' && Array.isArray(n.args) && n.args.length === 3) {
      stack.push(n.args[1]);
      stack.push(n.args[2]);
      continue;
    }
    return false;
  }
  return true;
}

function isGuaranteedIntValue(v, f) {
  if (v && v.kind === D.V.CONCRETE && typeof v.value === 'number' && Number.isSafeInteger(v.value)) {
    return true;
  }
  return isGuaranteedIntFormula(f);
}

function isGuaranteedStrValue(v, f) {
  return isStringLikeValue(v) || !!(f && SMT._internals.isStringSide(f));
}

function isGuaranteedBoolValue(v, f) {
  if (f && f.isBool) return true;
  if (v && v.kind === D.V.CONCRETE && typeof v.value === 'boolean') return true;
  if (v && v.kind === D.V.OPAQUE && v.typeName === 'Boolean') return true;
  return false;
}

function isGuaranteedNonNaN(v, f) {
  if (isGuaranteedStrValue(v, f) || isGuaranteedBoolValue(v, f) || isGuaranteedIntValue(v, f)) {
    return true;
  }
  if (f && f.value && !(f.value.kind === 'num' && Number.isNaN(f.value.val))) return true;
  return false;
}

function sameExactPrimitiveType(a, fa, b, fb) {
  if (isGuaranteedStrValue(a, fa) && isGuaranteedStrValue(b, fb)) return true;
  if (isGuaranteedBoolValue(a, fa) && isGuaranteedBoolValue(b, fb)) return true;
  if (isGuaranteedIntValue(a, fa) && isGuaranteedIntValue(b, fb)) return true;
  return false;
}

function buildBinOpFormula(op, a, b) {
  const isLooseEq = (op === '==' || op === '!=');
  const isStrictEq = (op === '===' || op === '!==');
  if (isStrictEq || isLooseEq) {
    // Null, undefined, and non-finite numbers (NaN/Infinity) have no exact
    // String/Int/Bool SMT sort; comparing a symbolic operand against them
    // (including `??` lowering `x == null`) must NOT emit a sort-incompatible
    // predicate that would poison the downstream path condition.
    const isNonSmtConst = (v) => !!(v && v.kind === D.V.CONCRETE && (
      v.value === null || v.value === undefined ||
      (typeof v.value === 'number' && !Number.isFinite(v.value))
    ));
    if ((isNonSmtConst(a) && !(b && b.kind === D.V.CONCRETE)) ||
        (isNonSmtConst(b) && !(a && a.kind === D.V.CONCRETE))) {
      return null;
    }
    // Two nullable String Disjuncts sharing the exact same non-nullish source
    // symbol (e.g. `localStorage.getItem('k') !== localStorage.getItem('k')`
    // within the same generation): both sides are equal (both null or both the
    // same string), never NaN.
    if (a && a.kind === D.V.DISJUNCT && b && b.kind === D.V.DISJUNCT) {
      const nonNullOf = (d) => {
        const non = [];
        for (const v of d.variants) {
          if (v && v.kind === D.V.CONCRETE && v.value === null) continue;
          non.push(v);
        }
        return non.length === 1 ? non[0] : null;
      };
      const na = nonNullOf(a);
      const nb = nonNullOf(b);
      if (na && nb && na.typeName === 'String' && nb.typeName === 'String') {
        const fna = formulaOf(na);
        const fnb = formulaOf(nb);
        if (fna && fnb && !fna.incompatible && !fnb.incompatible && fna.expr === fnb.expr) {
          return SMT.mkCmp(op, fna, fnb);
        }
      }
    }
    const disjSide = (a && a.kind === D.V.DISJUNCT && !(b && b.kind === D.V.DISJUNCT))
      ? { disj: a, other: b, swap: false }
      : (b && b.kind === D.V.DISJUNCT && !(a && a.kind === D.V.DISJUNCT))
        ? { disj: b, other: a, swap: true }
        : null;
    if (disjSide) {
      const fo = formulaOf(disjSide.other);
      if (fo && !fo.incompatible) {
        let acc = null;
        let ok = true;
        let allSameBoolConst = true;
        let firstBoolConst = null;
        for (const v of disjSide.disj.variants) {
          const fv = formulaOf(v);
          if (!fv || fv.incompatible) { ok = false; break; }
          if (isLooseEq && !sameExactPrimitiveType(v, fv, disjSide.other, fo)) { ok = false; break; }
          if (isStrictEq && !isGuaranteedNonNaN(v, fv) && !isGuaranteedNonNaN(disjSide.other, fo)) { ok = false; break; }
          const cmp = disjSide.swap ? SMT.mkCmp(op, fo, fv) : SMT.mkCmp(op, fv, fo);
          if (!cmp || cmp.incompatible) { ok = false; break; }
          if (cmp.value && cmp.value.kind === 'bool') {
            if (firstBoolConst === null) firstBoolConst = cmp.value.val;
            else if (firstBoolConst !== cmp.value.val) allSameBoolConst = false;
          } else {
            allSameBoolConst = false;
          }
          acc = acc ? SMT.mkOr(acc, cmp) : cmp;
        }
        if (ok && acc && !acc.incompatible &&
            !(acc.value && acc.value.kind === 'bool' && !allSameBoolConst)) {
          return acc;
        }
      }
    }
  }
  const fa = formulaOf(a);
  const fb = formulaOf(b);
  if (!fa && !fb) return null;
  // If one side has no formula, we can't translate the op
  // soundly. Return null and let the value-side handling carry
  // labels alone.
  if (!fa || !fb) return null;
  // String concat: + when at least one side is a string
  // formula. mkConcat handles the const-fold internally.
  if (op === '+') {
    const aStr = (fa.value && fa.value.kind === 'str') ||
      (fa.symName && fa.sorts && fa.sorts[fa.symName] === 'String') ||
      fa.stringResult;
    const bStr = (fb.value && fb.value.kind === 'str') ||
      (fb.symName && fb.sorts && fb.sorts[fb.symName] === 'String') ||
      fb.stringResult;
    if (aStr || bStr) return SMT.mkConcat(fa, fb);
    if (!isGuaranteedIntValue(a, fa) || !isGuaranteedIntValue(b, fb)) return null;
    return SMT.mkArith('+', fa, fb);
  }
  if (op === '-' || op === '*') {
    if (!isGuaranteedIntValue(a, fa) || !isGuaranteedIntValue(b, fb)) return null;
    return SMT.mkArith(op, fa, fb);
  }
  // JS `/` is IEEE-754 float division (5/2 === 2.5 != div 5 2 === 2)
  // and JS `%` is truncated remainder (-7%3 === -1 != mod -7 3 === 2).
  // Omit symbolic translation rather than risk unsound refutations.
  if (op === '/' || op === '%') {
    return null;
  }
  if (isLooseEq) {
    // JS loose `==`/`!=` performs cross-type coercion (`5 == "5"`, `"" == 0`,
    // `false == 0`, `true == 1`). Emit SMT `=` ONLY when both sides are
    // provably the same primitive type.
    if (!sameExactPrimitiveType(a, fa, b, fb)) return null;
    return SMT.mkCmp(op, fa, fb);
  }
  if (isStrictEq) {
    // `NaN !== NaN` is true in JS; require at least one side to be provably
    // non-NaN before emitting reflexive SMT equality.
    if (!isGuaranteedNonNaN(a, fa) && !isGuaranteedNonNaN(b, fb)) return null;
    const cmp = SMT.mkCmp(op, fa, fb);
    return (cmp && !cmp.incompatible) ? cmp : null;
  }
  if (op === '<' || op === '<=' || op === '>' || op === '>=') {
    // SMT `Int` ordering assumes integers with trichotomy (`!(x < 0) => x >= 0`),
    // which fails on JS floats (`0 < 0.5 < 1`), `NaN`, and non-numeric strings.
    if (!isGuaranteedIntValue(a, fa) || !isGuaranteedIntValue(b, fb)) return null;
    return SMT.mkCmp(op, fa, fb);
  }
  // JS `&&` / `||` return one of their operands (not necessarily a
  // Bool). When both operands share the same non-Bool SMT sort
  // (e.g. `location.hash || "fallback"`), preserve exact value
  // semantics with `ite`. When operand sorts differ (e.g.
  // `if (state.active && b.data.code)` mixing Bool and String),
  // fall back to boolean `mkAnd`/`mkOr` so branch guards remain
  // compatible while downstream cross-sort comparisons still catch
  // mismatches safely.
  if (op === '&&') {
    if (fa.isBool && fb.isBool) return SMT.mkAnd(fa, fb);
    if (SMT._internals.sortOf(fa) === SMT._internals.sortOf(fb)) {
      return SMT.mkIte(fa, fb, fa);
    }
    return SMT.mkAnd(fa, fb);
  }
  if (op === '||') {
    if (fa.isBool && fb.isBool) return SMT.mkOr(fa, fb);
    if (SMT._internals.sortOf(fa) === SMT._internals.sortOf(fb)) {
      return SMT.mkIte(fa, fa, fb);
    }
    return SMT.mkOr(fa, fb);
  }
  // Bitwise / shift / nullish — no SMT translation yet.
  return null;
}

// Evaluate a JavaScript binary op on two concrete primitive
// values. Returns the exact JS result as a primitive, or
// `undefined` if the operation is either not handled or would
// throw a runtime TypeError (e.g. arithmetic across BigInt and
// Number). Never throws itself — all guards are explicit checks.
//
// When this function returns `undefined`, the caller's lattice
// transfer falls through to a more conservative answer. The
// underlying JS exception semantics (TypeError on BigInt mix)
// would be modelled separately when exception flow is
// implemented.
function primBigIntThrow(op, av, bv) {
  const aIsBig = typeof av === 'bigint';
  const bIsBig = typeof bv === 'bigint';
  if (!aIsBig && !bIsBig) return null;
  if (op === '+' && ((aIsBig && typeof bv === 'string') || (bIsBig && typeof av === 'string'))) {
    return null;
  }
  const arithLike = op === '+' || op === '-' || op === '*' || op === '/'
    || op === '%' || op === '**' || op === '&' || op === '|' || op === '^'
    || op === '<<' || op === '>>' || op === '>>>';
  if (arithLike && aIsBig !== bIsBig) return 'TypeError';
  if ((op === '/' || op === '%') && bIsBig && bv === 0n) return 'RangeError';
  if (op === '**' && bIsBig && bv < 0n) return 'RangeError';
  if (op === '>>>' && aIsBig) return 'TypeError';
  return null;
}

function evalJsBinOp(op, a, b) {
  // Each RegExp literal evaluation produces a fresh JS object, whereas the
  // IR stores one shared RegExp constant per literal site. Do not fold
  // equality between two concrete references to the same RegExp literal.
  if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
      a !== null && typeof a === 'object' && a === b) {
    return undefined;
  }
  // Arithmetic and bitwise ops throw TypeError if exactly one operand is
  // a BigInt and the other is not — EXCEPT `+` with a string, which
  // performs string concatenation per ECMA-262 §13.15.3 (`1n + "a" === "1a"`).
  const aIsBig = typeof a === 'bigint';
  const bIsBig = typeof b === 'bigint';
  const mixedBigint = aIsBig !== bIsBig;
  if (op === '+' && ((aIsBig && typeof b === 'string') || (bIsBig && typeof a === 'string'))) {
    return String(a) + String(b);
  }
  const arithLike = op === '+' || op === '-' || op === '*' || op === '/'
    || op === '%' || op === '**' || op === '&' || op === '|' || op === '^'
    || op === '<<' || op === '>>' || op === '>>>';
  if (arithLike && mixedBigint) return undefined;
  switch (op) {
    case '+': return a + b;
    case '-': return a - b;
    case '*': return a * b;
    case '/':
      // Integer division by zero on BigInt throws RangeError.
      if (aIsBig && b === 0n) return undefined;
      return a / b;
    case '%':
      if (aIsBig && b === 0n) return undefined;
      return a % b;
    case '**':
      // Negative BigInt exponents throw RangeError; avoid runaway allocations.
      if (bIsBig && (b < 0n || b > 1024n)) return undefined;
      return a ** b;
    case '==': return a == b;   // eslint-disable-line eqeqeq
    case '!=': return a != b;   // eslint-disable-line eqeqeq
    case '===': return a === b;
    case '!==': return a !== b;
    case '<': return a < b;
    case '<=': return a <= b;
    case '>': return a > b;
    case '>=': return a >= b;
    case '&': return aIsBig ? (a & b) : ((a & b) | 0);
    case '|': return aIsBig ? (a | b) : ((a | b) | 0);
    case '^': return aIsBig ? (a ^ b) : ((a ^ b) | 0);
    case '<<':
      if (aIsBig && (b < -1024n || b > 1024n)) return undefined;
      return a << b;
    case '>>':
      if (aIsBig && (b < -1024n || b > 1024n)) return undefined;
      return a >> b;
    case '>>>':
      // BigInt doesn't support unsigned right shift — throws TypeError.
      if (aIsBig) return undefined;
      return a >>> b;
    case '&&': return a && b;
    case '||': return a || b;
    case '??': return a != null ? a : b;  // eslint-disable-line eqeqeq
    case 'in': return undefined;          // requires heap lookup
    case 'instanceof': return undefined;  // requires type system
    default: return undefined;
  }
}

// Classify whether a binary operation definitely throws or may throw
// a runtime JS exception (TypeError / RangeError). Returns null when
// the operation cannot throw, or `{ kind: 'definite'|'may', errorType }`.
function binOpThrowInfoSingle(op, a, b) {
  if (!a || !b || a.kind === D.V.BOTTOM || b.kind === D.V.BOTTOM) return null;
  if (op === 'in') {
    if (b.kind === D.V.CONCRETE) {
      // Concrete RegExp literals are objects (`typeof /re/ === 'object'`), not primitives.
      if (b.value !== null && typeof b.value === 'object') return null;
      return { kind: 'definite', errorType: 'TypeError' };
    }
    if (b.kind === D.V.INTERVAL || b.kind === D.V.STR_PATTERN) {
      return { kind: 'definite', errorType: 'TypeError' };
    }
    if (b.kind === D.V.ONE_OF && Array.isArray(b.values) && b.values.length > 0) {
      let anyPrim = false;
      let allPrim = true;
      for (let i = 0; i < b.values.length; i++) {
        const v = b.values[i];
        if (v !== null && typeof v === 'object') allPrim = false;
        else anyPrim = true;
      }
      if (anyPrim) return { kind: allPrim ? 'definite' : 'may', errorType: 'TypeError' };
      return null;
    }
    if (b.kind === D.V.OPAQUE || b.kind === D.V.TOP) {
      const tn = b.typeName;
      if (tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol') {
        return { kind: 'definite', errorType: 'TypeError' };
      }
      if (!tn) return { kind: 'may', errorType: 'TypeError' };
    }
    return null;
  }
  if (op === 'instanceof') {
    if (b.kind === D.V.CONCRETE || b.kind === D.V.INTERVAL || b.kind === D.V.STR_PATTERN || b.kind === D.V.ONE_OF) {
      return { kind: 'definite', errorType: 'TypeError' };
    }
    if (b.kind === D.V.OPAQUE || b.kind === D.V.TOP) {
      const tn = b.typeName;
      if (tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol') {
        return { kind: 'definite', errorType: 'TypeError' };
      }
      if (!tn) return { kind: 'may', errorType: 'TypeError' };
    }
    return null;
  }
  const aVals = a.kind === D.V.CONCRETE ? [a.value]
    : (a.kind === D.V.ONE_OF && Array.isArray(a.values) ? a.values : null);
  const bVals = b.kind === D.V.CONCRETE ? [b.value]
    : (b.kind === D.V.ONE_OF && Array.isArray(b.values) ? b.values : null);
  if (aVals && bVals && aVals.length > 0 && bVals.length > 0 &&
      aVals.length * bVals.length <= BOUNDS.ONEOF_PRODUCT_LIMIT) {
    let allThrow = true;
    let firstErr = null;
    for (let i = 0; i < aVals.length; i++) {
      for (let j = 0; j < bVals.length; j++) {
        const err = primBigIntThrow(op, aVals[i], bVals[j]);
        if (err) {
          if (!firstErr) firstErr = err;
        } else {
          allThrow = false;
        }
      }
    }
    if (firstErr) return { kind: allThrow ? 'definite' : 'may', errorType: firstErr };
  }
  const isBigOpaque = (v) => v.kind === D.V.OPAQUE && v.typeName === 'BigInt';
  const isNumOpaque = (v) => v.kind === D.V.INTERVAL ||
    (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean')) ||
    (v.kind === D.V.CONCRETE && (typeof v.value === 'number' || typeof v.value === 'boolean'));
  const arithLike = op === '+' || op === '-' || op === '*' || op === '/'
    || op === '%' || op === '**' || op === '&' || op === '|' || op === '^'
    || op === '<<' || op === '>>' || op === '>>>';
  if (arithLike) {
    if ((isBigOpaque(a) && isNumOpaque(b)) || (isBigOpaque(b) && isNumOpaque(a))) {
      return { kind: 'definite', errorType: 'TypeError' };
    }
    if (op === '>>>' && isBigOpaque(a)) {
      return { kind: 'definite', errorType: 'TypeError' };
    }
  }
  return null;
}

function binOpThrowInfo(op, a, b) {
  if (!a || !b || a.kind === D.V.BOTTOM || b.kind === D.V.BOTTOM) return null;
  if (op === 'in' || op === 'instanceof') {
    const bVars = D.disjunctVariants(b);
    if (bVars.length === 0) return null;
    let allThrow = true;
    let firstErr = null;
    for (let i = 0; i < bVars.length; i++) {
      const ti = binOpThrowInfoSingle(op, a, bVars[i]);
      if (ti) {
        if (!firstErr) firstErr = ti.errorType;
        if (ti.kind !== 'definite') allThrow = false;
      } else {
        allThrow = false;
      }
    }
    if (firstErr) return { kind: allThrow ? 'definite' : 'may', errorType: firstErr };
    return null;
  }
  const aVars = D.disjunctVariants(a);
  const bVars = D.disjunctVariants(b);
  if (aVars.length === 0 || bVars.length === 0) return null;
  if (aVars.length === 1 && bVars.length === 1) {
    return binOpThrowInfoSingle(op, aVars[0], bVars[0]);
  }
  let allThrow = true;
  let firstErr = null;
  for (let i = 0; i < aVars.length; i++) {
    for (let j = 0; j < bVars.length; j++) {
      const ti = binOpThrowInfoSingle(op, aVars[i], bVars[j]);
      if (ti) {
        if (!firstErr) firstErr = ti.errorType;
        if (ti.kind !== 'definite') allThrow = false;
      } else {
        allThrow = false;
      }
    }
  }
  if (firstErr) return { kind: allThrow ? 'definite' : 'may', errorType: firstErr };
  return null;
}

// applySmtCallOp — build an SMT formula for a call's return value
// from a TypeDB method descriptor's `smtOp` hint and the caller-
// side formulas. Returns a Formula or null. Pure — no side
// effects on ctx.
//
// Known string-theory ops are mapped to the corresponding
// `src/smt.js` helper. `unmodelled:*` descriptors are explicit
// "we know this op exists but haven't translated it" markers —
// they return null at this layer; the call site decides whether
// to raise an `unsolvable-math` assumption based on whether the
// precision drop matters (i.e. whether the receiver or args
// carried formulas that would have been composable).
// Helper: resolve a JS `slice`/`substr` index against `lenF`.
// Positive/zero concrete integers pass through; negative concrete
// integers map to `max(0, len + bound)` via SMT `ite`. Symbolic or
// non-integer bounds return null so we never mis-refute.
function resolveJsSliceIndex(boundF, lenF, defaultF) {
  if (!boundF) return defaultF;
  if (boundF.value && boundF.value.kind === 'int') {
    if (boundF.value.val >= 0) return boundF;
    const shifted = SMT.mkArith('+', lenF, boundF);
    const neg = SMT.mkCmp('<', shifted, SMT.mkConst(0));
    return SMT.mkIte(neg, SMT.mkConst(0), shifted);
  }
  return null;
}

function applySmtCallOp(op, recv, args) {
  if (!op) return null;
  switch (op) {
    case 'identity':
      return recv || null;
    case 'identityArg0':
      return (args && args[0]) || null;
    case 'length':
      return SMT.mkLength(recv);
    case 'toLowerCase':
      return SMT.mkToLower(recv);
    case 'toUpperCase':
      return SMT.mkToUpper(recv);
    case 'jsToLowerCase':
    case 'jsToUpperCase':
    case 'jsTrim':
    case 'jsTrimStart':
    case 'jsTrimEnd': {
      if (!recv || !recv.stringResult) return null;
      const fnName = op === 'jsToLowerCase' ? 'js.toLowerCase'
        : (op === 'jsToUpperCase' ? 'js.toUpperCase'
          : (op === 'jsTrim' ? 'js.trim'
            : (op === 'jsTrimStart' ? 'js.trimStart' : 'js.trimEnd')));
      return SMT.mkApp(fnName, [recv], { stringResult: true });
    }
    case 'charAt':
      return SMT.mkAt(recv, args[0] || SMT.mkConst(0));
    case 'at':
      // `String.prototype.at(i)` returns `undefined` when `i < -len || i >= len`,
      // whereas SMT `str.at` returns `""` and `resolveJsSliceIndex` clamps `< -len`
      // to `0`. Omit the bare string formula so OOB checks are never refuted.
      return null;
    case 'substr': {
      if (!recv || !args[0]) return null;
      const lenF = SMT.mkLength(recv);
      if (!lenF || lenF.incompatible) return null;
      const startF = resolveJsSliceIndex(args[0], lenF, SMT.mkConst(0));
      if (!startF) return null;
      let subLen;
      if (!args[1]) {
        subLen = SMT.mkArith('-', lenF, startF);
      } else if (args[1].value && args[1].value.kind === 'int') {
        subLen = args[1].value.val <= 0 ? SMT.mkConst(0) : args[1];
      } else {
        return null;
      }
      return SMT.mkSubstr(recv, startF, subLen);
    }
    case 'slice': {
      if (!recv) return null;
      const lenF = SMT.mkLength(recv);
      if (!lenF || lenF.incompatible) return null;
      const startF = resolveJsSliceIndex(args[0], lenF, SMT.mkConst(0));
      const endF = resolveJsSliceIndex(args[1], lenF, lenF);
      if (!startF || !endF) return null;
      const subLen = SMT.mkArith('-', endF, startF);
      return SMT.mkSubstr(recv, startF, subLen);
    }
    case 'substring': {
      // JS `substring(a, b)` clamps negatives to 0 and swaps a/b if a > b.
      if (!recv) return null;
      const lenF = SMT.mkLength(recv);
      if (!lenF || lenF.incompatible) return null;
      let aVal = 0;
      if (args[0]) {
        if (!args[0].value || args[0].value.kind !== 'int') return null;
        aVal = Math.max(0, args[0].value.val);
      }
      if (!args[1]) {
        const startF = SMT.mkConst(aVal);
        return SMT.mkSubstr(recv, startF, SMT.mkArith('-', lenF, startF));
      }
      if (!args[1].value || args[1].value.kind !== 'int') return null;
      const bVal = Math.max(0, args[1].value.val);
      const lo = Math.min(aVal, bVal);
      const hi = Math.max(aVal, bVal);
      return SMT.mkSubstr(recv, SMT.mkConst(lo), SMT.mkConst(hi - lo));
    }
    case 'concat': {
      let out = recv;
      for (let i = 0; i < args.length; i++) {
        if (!out || !args[i]) return null;
        out = SMT.mkConcat(out, args[i]);
      }
      return out;
    }
    case 'replace':
    case 'replaceAll': {
      if (!recv || !args[0] || !args[1]) return null;
      // RegExp first arg or `$` replacement patterns (`$&`, `$$`, `$1`, ...)
      // differ from Z3 literal string replace.
      if (args[0].incompatible || args[1].incompatible) return null;
      if (!args[1].value || args[1].value.kind !== 'str' ||
          args[1].value.val.indexOf('$') !== -1) {
        return null;
      }
      if (op === 'replace') {
        // An untyped bare symbol could be a global RegExp (`/a/g`) whose
        // replacement behavior differs from single-occurrence `str.replace`.
        if (!SMT._internals.isStringSide(args[0])) return null;
      }
      if (op === 'replaceAll') {
        // Z3 `str.replace_all(s, "", r)` returns `s`, whereas JS inserts `r`
        // between every code unit when needle is `""`. Require a concrete
        // non-empty needle so a symbolic empty needle cannot refute.
        if (!args[0].value || args[0].value.kind !== 'str' || args[0].value.val === '') {
          return null;
        }
      }
      return op === 'replace'
        ? SMT.mkReplace(recv, args[0], args[1])
        : SMT.mkReplaceAll(recv, args[0], args[1]);
    }
    case 'indexOf': {
      if (!recv || !args[0]) return null;
      if (args.length > 1 && args[1]) {
        if (!args[1].value || args[1].value.kind !== 'int') return null;
      }
      return SMT.mkIndexOf(recv, args[0], args[1]);
    }
    case 'lastIndexOf': {
      if (!recv || !args[0]) return null;
      if (args.length > 1 && args[1]) return null;
      return SMT.mkLastIndexOf(recv, args[0]);
    }
    case 'includes': {
      if (!recv || !args[0]) return null;
      if (args.length <= 1 || !args[1]) {
        return SMT.mkContains(recv, args[0]);
      }
      if (!args[1].value || args[1].value.kind !== 'int') return null;
      const p = Math.max(0, args[1].value.val);
      if (p === 0) return SMT.mkContains(recv, args[0]);
      const lenF = SMT.mkLength(recv);
      if (!lenF || lenF.incompatible) return null;
      const tail = SMT.mkSubstr(recv, SMT.mkConst(p), SMT.mkArith('-', lenF, SMT.mkConst(p)));
      return SMT.mkContains(tail, args[0]);
    }
    case 'startsWith': {
      if (!recv || !args[0]) return null;
      if (args.length <= 1 || !args[1]) {
        return SMT.mkPrefixOf(args[0], recv);
      }
      if (!args[1].value || args[1].value.kind !== 'int') return null;
      const p = Math.max(0, args[1].value.val);
      if (p === 0) return SMT.mkPrefixOf(args[0], recv);
      const lenF = SMT.mkLength(recv);
      if (!lenF || lenF.incompatible) return null;
      const tail = SMT.mkSubstr(recv, SMT.mkConst(p), SMT.mkArith('-', lenF, SMT.mkConst(p)));
      return SMT.mkPrefixOf(args[0], tail);
    }
    case 'endsWith': {
      if (!recv || !args[0]) return null;
      if (args.length <= 1 || !args[1]) {
        return SMT.mkSuffixOf(args[0], recv);
      }
      if (!args[1].value || args[1].value.kind !== 'int') return null;
      const p = Math.max(0, args[1].value.val);
      const head = SMT.mkSubstr(recv, SMT.mkConst(0), SMT.mkConst(p));
      return SMT.mkSuffixOf(args[0], head);
    }
    default:
      // 'unmodelled:*' and unknown ops fall through.
      return null;
  }
}

module.exports = {
  formulaOf,
  isStringLikeValue,
  nullishness,
  computeBinOp,
  buildBinOpFormula,
  evalJsBinOp,
  binOpThrowInfo,
  applySmtCallOp,
};
