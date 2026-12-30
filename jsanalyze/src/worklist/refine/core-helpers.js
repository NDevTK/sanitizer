// worklist/refine/core-helpers.js — branch-refinement constants, truthiness
// narrowing, Object.prototype.toString tag resolution, and type predicates.
//
// Layer 0 (acyclic leaf). Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../../ir.js");
const D = require("../../domain.js");
const TDB = require("../../typedb.js");
const SMT = require("../../smt.js");

const { OBJECT_PROTO_KEYS } = D;

const FALSY_PRIMITIVES = Object.freeze([false, 0, -0, 0n, '', null, undefined, NaN]);

const FALSY_PRIMITIVES_NONNULL = Object.freeze([false, 0, -0, 0n, '', undefined, NaN]);

// ECMA-262 §25.5.1: JSON.parse can never produce BigInt (0n), undefined, or NaN.
const FALSY_JSON_PRIMITIVES = Object.freeze([false, 0, -0, '', null]);

const FALSY_JSON_NONNULL = Object.freeze([false, 0, -0, '']);

// jsonOrProto admits JSON values + undefined + standard prototype numbers (NaN), never BigInt (0n).
const FALSY_JSON_PROTO_PRIMITIVES = Object.freeze([false, 0, -0, '', null, undefined, NaN]);

const FALSY_JSON_PROTO_NONNULL = Object.freeze([false, 0, -0, '', undefined, NaN]);

const FALSY_NUMBERS = Object.freeze([0, -0, NaN]);

const SPECIAL_KEY_NAMES = Object.freeze(['__proto__', 'constructor', 'prototype']);

const SPECIAL_KEY_FACT_SETS = new Map([
  ['__proto__', D.freezeSet(['!__proto__'])],
  ['constructor', D.freezeSet(['!constructor'])],
  ['prototype', D.freezeSet(['!prototype'])],
]);

const SPECIAL_STR_KEY_FACT_SETS = new Map([
  ['__proto__', D.freezeSet(['!str:__proto__'])],
  ['constructor', D.freezeSet(['!str:constructor'])],
  ['prototype', D.freezeSet(['!str:prototype'])],
]);

function specialKeyFactsFromExcluded(excluded) {
  if (!Array.isArray(excluded) || excluded.length === 0) return null;
  let facts = null;
  for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
    const k = SPECIAL_KEY_NAMES[i];
    if (excluded.indexOf(k) !== -1) {
      if (!facts) facts = [];
      facts.push('!' + k);
    }
  }
  return facts ? D.freezeSet(facts) : null;
}

const NON_ARRAY_OPAQUE_TYPES = new Set([
  'String', 'Number', 'Boolean', 'Symbol', 'BigInt', 'Function',
  'GlobalObjectCtor', 'GlobalArrayCtor', 'GlobalFunctionCtor', 'GlobalStringCtor',
  'GlobalNumber', 'GlobalBoolean', 'GlobalBigInt', 'GlobalRegExpCtor', 'GlobalDateCtor',
  'GlobalMapCtor', 'GlobalSetCtor', 'GlobalPromiseCtor', 'GlobalErrorCtor',
  'RegExp', 'Date', 'Map', 'Set', 'WeakMap', 'WeakSet', 'Promise', 'Error',
  'URL', 'URLSearchParams', 'FormData', 'Headers', 'Request', 'Response', 'Blob',
]);

function isGlobalCtorTypeName(tn) {
  return typeof tn === 'string' && (
    (tn.startsWith('Global') && tn.endsWith('Ctor')) ||
    tn === 'GlobalNumber' || tn === 'GlobalBoolean' || tn === 'GlobalBigInt'
  );
}

function isDefiniteArray(state, v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.KEY_LIST) return true;
  if (v.kind === D.V.OBJECT && v.objId) {
    if (v.objId === 'builtin:Array.prototype') return true;
    if (state && state.heap) {
      const cell = D.overlayGet(state.heap, v.objId);
      return !!(cell && cell.kind === 'Array');
    }
  }
  return v.kind === D.V.OPAQUE && v.typeName === 'Array' && !(v.typeNames && v.typeNames.size > 1);
}

function isDefiniteNonArray(state, v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
      v.kind === D.V.STR_PATTERN || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) {
    return true;
  }
  if (v.kind === D.V.OBJECT && v.objId) {
    if (v.objId === 'builtin:Array.prototype') return false;
    // ECMA-262 §23.1.2.2: every intrinsic prototype except %Array.prototype%
    // is a non-Array object even before its heap cell is materialized.
    if (typeof v.objId === 'string' && v.objId.startsWith('builtin:')) return true;
    if (state && state.heap) {
      const cell = D.overlayGet(state.heap, v.objId);
      if (cell && cell.kind !== 'Array' && cell.kind !== 'Proxy') return true;
    }
  }
  if (v.kind === D.V.OPAQUE) {
    if (v.notArray) return true;
    if (v.typeNames && v.typeNames.size > 0) {
      let allNonArr = true;
      for (const tn of v.typeNames) {
        if (!NON_ARRAY_OPAQUE_TYPES.has(tn) && !isGlobalCtorTypeName(tn)) {
          allNonArr = false;
          break;
        }
      }
      if (allNonArr) return true;
    } else if (v.typeName &&
        (NON_ARRAY_OPAQUE_TYPES.has(v.typeName) || isGlobalCtorTypeName(v.typeName))) {
      return true;
    }
  }
  return false;
}

function hasCustomToStringTag(cell) {
  if (!cell || !cell.symbols) return false;
  return Object.prototype.hasOwnProperty.call(cell.symbols, 'toStringTag') ||
    Object.prototype.hasOwnProperty.call(cell.symbols, 'Symbol.toStringTag');
}

const _refineModFnIndex = new WeakMap();

function lookupModuleFn(ctx, fnId) {
  const mod = ctx && ctx.module;
  if (!mod || !fnId) return null;
  let idx = _refineModFnIndex.get(mod);
  if (!idx) {
    idx = new Map();
    if (Array.isArray(mod.functions)) {
      for (let i = 0; i < mod.functions.length; i++) {
        const f = mod.functions[i];
        if (f && f.id) idx.set(f.id, f);
      }
    }
    if (mod.top && mod.top.id) idx.set(mod.top.id, mod.top);
    _refineModFnIndex.set(mod, idx);
  }
  return idx.get(fnId) || null;
}

function exactObjectToStringTag(state, v, ctx) {
  if (!v || v.kind === D.V.BOTTOM) return null;
  if (state && state.heap) {
    const objProto = D.overlayGet(state.heap, 'builtin:Object.prototype');
    if (hasCustomToStringTag(objProto)) return null;
  }
  if (v.kind === D.V.CONCRETE) {
    if (v.value === null) return '[object Null]';
    if (v.value === undefined) return '[object Undefined]';
    const t = typeof v.value;
    if (t === 'string') return '[object String]';
    if (t === 'number') return '[object Number]';
    if (t === 'boolean') return '[object Boolean]';
    if (t === 'bigint') return '[object BigInt]';
    if (t === 'symbol') return '[object Symbol]';
    return null;
  }
  if (v.kind === D.V.INTERVAL) {
    return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Number.prototype')))
      ? null : '[object Number]';
  }
  if (v.kind === D.V.STR_PATTERN) {
    return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:String.prototype')))
      ? null : '[object String]';
  }
  if (v.kind === D.V.BOUND_METHOD) {
    return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Function.prototype')))
      ? null : '[object Function]';
  }
  if (v.kind === D.V.CLOSURE) {
    if (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Function.prototype'))) {
      return null;
    }
    if (v.objId && state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, v.objId))) {
      return null;
    }
    const fn = lookupModuleFn(ctx, v.functionId || v.fnId);
    if (fn) {
      if (fn.isAsync && fn.isGenerator) return '[object AsyncGeneratorFunction]';
      if (fn.isAsync) return '[object AsyncFunction]';
      if (fn.isGenerator) return '[object GeneratorFunction]';
    }
    return '[object Function]';
  }
  if (v.kind === D.V.OBJECT && v.objId && state && state.heap) {
    const cell = D.overlayGet(state.heap, v.objId);
    if (v.objId === 'builtin:Array.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Array]';
    }
    if (v.objId === 'builtin:Object.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Object]';
    }
    if (v.objId === 'builtin:Function.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Function]';
    }
    if (v.objId === 'builtin:Number.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Number]';
    }
    if (v.objId === 'builtin:String.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object String]';
    }
    if (v.objId === 'builtin:Boolean.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Boolean]';
    }
    if (v.objId === 'builtin:BigInt.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object BigInt]';
    }
    if (v.objId === 'builtin:Symbol.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Symbol]';
    }
    if (v.objId === 'builtin:Map.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Map]';
    }
    if (v.objId === 'builtin:Set.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Set]';
    }
    if (v.objId === 'builtin:WeakMap.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object WeakMap]';
    }
    if (v.objId === 'builtin:WeakSet.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object WeakSet]';
    }
    if (v.objId === 'builtin:Promise.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object Promise]';
    }
    if (v.objId === 'builtin:DataView.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object DataView]';
    }
    if (v.objId === 'builtin:ArrayBuffer.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object ArrayBuffer]';
    }
    if (v.objId === 'builtin:SharedArrayBuffer.prototype') {
      return (cell && hasCustomToStringTag(cell)) ? null : '[object SharedArrayBuffer]';
    }
    if (!cell || cell.kind === 'Proxy' || D.cellMeta(cell, 'opaqueSource')) return null;
    if (hasCustomToStringTag(cell)) return null;
    if (cell.protoUnknown || cell.protos) return null;
    const isDefaultPrimBox = (cell.kind === 'Number' || cell.kind === 'String' || cell.kind === 'Boolean') &&
      cell.proto === ('builtin:' + cell.kind + '.prototype');
    if (cell.proto !== undefined && cell.proto !== null &&
        cell.proto !== 'builtin:Object.prototype' &&
        !(cell.kind === 'Array' && cell.proto === 'builtin:Array.prototype') &&
        !isDefaultPrimBox) {
      return null;
    }
    if (cell.kind === 'Array') {
      return hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Array.prototype')) ? null : '[object Array]';
    }
    if (cell.kind === 'Number' || cell.kind === 'String' || cell.kind === 'Boolean') {
      return hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:' + cell.kind + '.prototype'))
        ? null : ('[object ' + cell.kind + ']');
    }
    if (cell.kind === 'Object' || cell.kind === 'object') return '[object Object]';
    if (cell.kind === 'RegExp') return '[object RegExp]';
    if (cell.kind === 'Date') return '[object Date]';
    if (cell.kind === 'Map') return '[object Map]';
    if (cell.kind === 'Set') return '[object Set]';
    if (cell.kind === 'Arguments') return '[object Arguments]';
    if (cell.kind === 'Error') return '[object Error]';
    return null;
  }
  if (v.kind === D.V.OPAQUE && v.typeName && !(v.typeNames && v.typeNames.size > 1)) {
    if (v.typeName === 'String') {
      return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:String.prototype')))
        ? null : '[object String]';
    }
    if (v.typeName === 'Number') {
      return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Number.prototype')))
        ? null : '[object Number]';
    }
    if (v.typeName === 'Boolean') {
      return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Boolean.prototype')))
        ? null : '[object Boolean]';
    }
    if (ctx && ctx.opaque.toStringTagMutated) return null;
    if (v.typeName === 'Function' || isGlobalCtorTypeName(v.typeName) ||
        (ctx && ctx.typeDB && ctx.typeDB.types && ctx.typeDB.types[v.typeName] &&
         (ctx.typeDB.types[v.typeName].call || ctx.typeDB.types[v.typeName].construct))) {
      return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Function.prototype')))
        ? null : '[object Function]';
    }
    if (v.typeName === 'Array') {
      return (state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Array.prototype')))
        ? null : '[object Array]';
    }
    if (v.typeName === 'Object' && v.jsonDecoded && v.notArray) return '[object Object]';
    if (v.typeName === 'RegExp') return '[object RegExp]';
    if (v.typeName === 'Date') return '[object Date]';
    if (v.typeName === 'Map') return '[object Map]';
    if (v.typeName === 'Set') return '[object Set]';
  }
  return null;
}

function narrowSingleByTruthiness(v, taken) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  const tr = D.truthiness(v);
  if (tr !== null) return tr === taken ? v : D.bottom();
  const preserveMeta = (base, formulaOverride) => {
    let out = base;
    if (v.assumptionIds && v.assumptionIds.length > 0 && (!out.assumptionIds || out.assumptionIds.length === 0)) {
      out = Object.freeze(Object.assign({}, out, { assumptionIds: v.assumptionIds }));
    }
    if (v.sanitizedFor && v.sanitizedFor.size > 0) {
      out = D.withSanitizedFor(out, v.sanitizedFor);
    }
    if (formulaOverride) {
      out = D.withFormula(out, formulaOverride);
    } else if (v.formula && !(out.kind === D.V.CONCRETE && (out.value === null || out.value === undefined))) {
      out = D.withFormula(out, v.formula);
    }
    return out;
  };
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
    const kept = [];
    for (let i = 0; i < v.values.length; i++) {
      const pv = v.values[i];
      const isTruthy = !(pv === null || pv === undefined || pv === 0 || pv === 0n || pv === '' || pv === false || Number.isNaN(pv));
      if (isTruthy === taken) kept.push(pv);
    }
    if (kept.length === v.values.length) return v;
    if (kept.length === 0) return D.bottom();
    const base = kept.length === 1
      ? D.concrete(kept[0], undefined, v.provenance, v.labels)
      : D.oneOf(kept, v.typeName, v.provenance, v.labels);
    return preserveMeta(base, kept.length === 1 ? SMT.mkConst(kept[0]) : null);
  }
  if (v.kind === D.V.INTERVAL) {
    if (!taken) {
      if (v.lo <= 0 && v.hi >= 0) {
        return preserveMeta(D.oneOf([0, -0], 'number', v.provenance, v.labels), SMT.mkConst(0));
      }
      return D.bottom();
    }
    if (v.isInt !== false) {
      if (v.lo === 0 && v.hi >= 1) {
        return preserveMeta(D.interval(1, v.hi, v.provenance, v.labels, true), null);
      }
      if (v.hi === 0 && v.lo <= -1) {
        return preserveMeta(D.interval(v.lo, -1, v.provenance, v.labels, true), null);
      }
    }
    return v;
  }
  if (!taken && v.kind === D.V.TOP) {
    return preserveMeta(D.oneOf(FALSY_PRIMITIVES, null, v.provenance, v.labels), null);
  }
  if (v.kind === D.V.OPAQUE) {
    const singleType = !(v.typeNames && v.typeNames.size > 1);
    if (singleType && v.typeName === 'Boolean') {
      return preserveMeta(
        D.concrete(taken, 'boolean', v.provenance, v.labels, v.assumptionIds),
        SMT.mkConst(taken)
      );
    }
    if (!taken) {
      if (singleType && v.typeName === 'String') {
        return preserveMeta(
          D.concrete('', 'string', v.provenance, v.labels, v.assumptionIds),
          SMT.mkConst('')
        );
      }
      if (singleType && v.typeName === 'Number') {
        return preserveMeta(D.oneOf(FALSY_NUMBERS, 'number', v.provenance, v.labels), null);
      }
      if (singleType && v.typeName === 'BigInt') {
        return preserveMeta(D.concrete(0n, 'bigint', v.provenance, v.labels, v.assumptionIds), null);
      }
      if (!v.typeName && !v.domCell && !v.boundCall && !v.entityId) {
        if (v.objectOrNull) {
          if (v.notNull) return D.bottom();
          return preserveMeta(D.concrete(null, 'null', v.provenance, v.labels), SMT.mkConst(null));
        }
        if (v.typeNames && v.typeNames.size > 0) {
          const filtered = [];
          if (v.typeNames.has('Boolean') || v.typeNames.has('boolean')) filtered.push(false);
          if (v.typeNames.has('Number') || v.typeNames.has('number')) {
            filtered.push(0, -0);
            if (!v.jsonDecoded) filtered.push(NaN);
          }
          if (v.typeNames.has('BigInt') || v.typeNames.has('bigint')) filtered.push(0n);
          if (v.typeNames.has('String') || v.typeNames.has('string')) filtered.push('');
          if (v.typeNames.has('null') && !v.notNull) filtered.push(null);
          if (v.typeNames.has('undefined')) filtered.push(undefined);
          if (filtered.length === 0) return D.bottom();
          if (filtered.length === 1) {
            const fx = filtered[0];
            const ft = fx === null ? 'null' : typeof fx;
            return preserveMeta(D.concrete(fx, ft, v.provenance, v.labels, v.assumptionIds), typeof fx === 'bigint' ? null : SMT.mkConst(fx));
          }
          return preserveMeta(D.oneOf(Object.freeze(filtered), null, v.provenance, v.labels), null);
        }
        const falsySet = v.jsonDecoded
          ? (v.notNull ? FALSY_JSON_NONNULL : FALSY_JSON_PRIMITIVES)
          : (v.jsonOrProto
            ? (v.notNull ? FALSY_JSON_PROTO_NONNULL : FALSY_JSON_PROTO_PRIMITIVES)
            : (v.notNull ? FALSY_PRIMITIVES_NONNULL : FALSY_PRIMITIVES));
        return preserveMeta(D.oneOf(falsySet, null, v.provenance, v.labels), null);
      }
    } else if (!v.typeName) {
      if (v.objectOrNull) {
        // ECMA-262 §13.5.3 + §7.1.2: `typeof v === "object"` AND truthy proves non-null Object.
        const copy = Object.assign({}, v, { typeName: 'Object' });
        delete copy.objectOrNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
        return Object.freeze(copy);
      }
      if (!v.notNull) {
        // ECMA-262 §7.1.2: ToBoolean(null) is false, so any truthy value is !== null.
        return Object.freeze(Object.assign({}, v, { notNull: true }));
      }
    }
  }
  return v;
}

function narrowValByTruthiness(v, taken) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  if (v.kind !== D.V.DISJUNCT) return narrowSingleByTruthiness(v, taken);
  const vars = v.variants;
  if (!Array.isArray(vars)) return v;
  const kept = [];
  let changed = false;
  for (let i = 0; i < vars.length; i++) {
    const nv = narrowSingleByTruthiness(vars[i], taken);
    if (nv !== vars[i]) changed = true;
    if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
  }
  if (!changed) return v;
  return kept.length === 0 ? D.bottom() : D.disjunct(kept, v.provenance);
}

// The TypeDB type name a constructor expression denotes, resolved from
// the constructor VALUE — never from the spelling of the expression:
//
//   * a function / class / object defined by the analysed program
//     (`UI.Element`, a local `function Element(){}`, a class with a
//     static `[Symbol.hasInstance]`) is not a platform type: null, and
//     no refinement is drawn from the test;
//   * a value the TypeDB identifies as a builtin constructor;
//   * an unshadowed global binding read directly (`Element`) or off the
//     global object (`window.Element`).
function resolveCtorName(state, defs, ctorReg, db) {
  const ctorVal = D.getReg(state, ctorReg);
  if (!ctorVal) return null;
  const variants = D.disjunctVariants(ctorVal);
  if (variants.length !== 1) return null;
  const cv = variants[0];
  if (!cv || cv.kind === D.V.CLOSURE || cv.kind === D.V.OBJECT || cv.kind === D.V.BOUND_METHOD ||
      cv.kind === D.V.CONCRETE || cv.kind === D.V.BOTTOM) {
    return null;
  }
  const builtin = TDB.builtinNameOf(db, cv);
  if (builtin) return builtin;
  const ctorDef = defs.get(ctorReg);
  if (!ctorDef) return null;
  if (ctorDef.op === OP.GET_GLOBAL) return ctorDef.name;
  if (ctorDef.op === OP.GET_PROP && typeof ctorDef.propName === 'string') {
    const recv = D.getReg(state, ctorDef.object);
    if (recv && recv.kind === D.V.OPAQUE && recv.typeName === 'Window') return ctorDef.propName;
  }
  return null;
}

function isPrimitive(v) {
  if (v === null || v === undefined) return true;
  const t = typeof v;
  return t === 'string' || t === 'number' || t === 'boolean';
}

// True iff `refined` contains a register that's been narrowed
// to Bottom relative to `original`. A single bottom is enough
// to mark the successor as unreachable.
function refinementContradicts(original, refined) {
  if (original === refined) return false;
  const oRegs = original.regs;
  const rRegs = refined.regs;
  if (oRegs === rRegs || !rRegs) return false;
  if (oRegs && rRegs.parent === oRegs && rRegs._trie !== undefined && rRegs._trie === oRegs._trie) {
    const own = rRegs.own;
    if (own && own.size > 0) {
      for (const [reg, value] of own) {
        if (value && value.kind === D.V.BOTTOM) {
          const orig = D.getReg(original, reg);
          if (!orig || orig.kind !== D.V.BOTTOM) return true;
        }
      }
    }
    return false;
  }
  const tRef = D.overlayToTrie(rRegs);
  const tOrig = D.overlayToTrie(oRegs);
  if (tRef === tOrig) return false;
  let contradicted = false;
  D.trieForEachLeftDiff(tRef, tOrig, (_reg, value, orig) => {
    if (value && value.kind === D.V.BOTTOM && (!orig || orig.kind !== D.V.BOTTOM)) {
      contradicted = true;
      return false;
    }
    return true;
  });
  return contradicted;
}

module.exports = {
  OBJECT_PROTO_KEYS,
  SPECIAL_KEY_FACT_SETS,
  SPECIAL_KEY_NAMES,
  SPECIAL_STR_KEY_FACT_SETS,
  exactObjectToStringTag,
  hasCustomToStringTag,
  isDefiniteArray,
  isDefiniteNonArray,
  isGlobalCtorTypeName,
  isPrimitive,
  lookupModuleFn,
  narrowValByTruthiness,
  refinementContradicts,
  resolveCtorName,
  specialKeyFactsFromExcluded,
};
