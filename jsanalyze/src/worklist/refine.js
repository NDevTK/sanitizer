// worklist/refine.js — branch-condition refinement, short-circuit splitting,
// type/equality/range/allowlist narrowing, and sanitizer-guard recognition.
//
// Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../ir.js");
const D = require("../domain.js");
const TDB = require("../typedb.js");
const SMT = require("../smt.js");
const RX = require("../regex.js");
const TF = require("../taint-facts.js");
const GEN = require("../generations.js");

const { OBJECT_PROTO_KEYS } = D;
const OBJECT_PROTO_KEY_SET = new Set(OBJECT_PROTO_KEYS);
const ARRAY_PROTO_KEY_SET = new Set(Object.getOwnPropertyNames(Array.prototype));
// B5: refine the state across a branch edge. If `condReg` is
// the result of a refinable BinOp (=== / !== / == / !=), narrow
// the operand registers in the returned state so a contradiction
// reduces them to Bottom. `taken` distinguishes the true vs
// false successor.
//
// Refinement rules:
//   x === lit  on true:  x ← refineEq(x, lit)
//   x === lit  on false: x ← refineNeq(x, lit)
//   x !== lit  on true:  x ← refineNeq(x, lit)
//   x !== lit  on false: x ← refineEq(x, lit)
//
// "lit" is detected as a Concrete operand whose value type is
// a primitive (string / number / boolean / null / undefined).
// "x" is the OTHER operand register. If neither operand is a
// concrete literal, no refinement is performed.
//
// Returns a fresh State (the input is untouched) so the caller
// can pass refined states to each successor independently.
//
// Short-circuit conditions (`a && b || c`) are refined operand by
// operand. The decomposition is driven by an explicit stack — no
// recursion and no nesting cap, so a chain of any length is refined in
// full: `refineStep` either returns the refined state or a split request
// (refine lhs then rhs sequentially, or refine both and join), and this
// driver schedules the pieces.
//
// The operand registers of a short-circuit PHI are path-specific: at
// the join, `lhs` of `a && b` holds the value it had on the short edge
// (falsy) joined with whatever survived liveness on the rhs path —
// possibly nothing, since `lhs` is dead once the rhs block is entered.
// Its joined value is therefore NOT a sound description of `lhs` on
// the paths that reached the join through the rhs, so a truthiness
// narrowing of an operand register (`sub`) never reduces it to Bottom;
// infeasibility of the whole condition is already decided by narrowing
// the PHI register itself.
function syncSiblingPhis(st, baseState, phis, blocks, defs, db) {
  if (!st || !baseState || !phis || phis.length === 0 || !blocks) return st;
  for (let idx = phis.length - 1; idx >= 0; idx--) {
    const item = phis[idx];
    if (!item) continue;
    const blk = blocks.get(item.phiBlockId);
    if (!blk || !blk.instructions) continue;
    for (let pi = 0; pi < blk.instructions.length; pi++) {
      const ins = blk.instructions[pi];
      if (ins.op !== OP.PHI) break;
      if (ins.dest === item.skipDest || !Array.isArray(ins.incoming)) continue;
      let incReg = null;
      for (let ii = 0; ii < ins.incoming.length; ii++) {
        if (ins.incoming[ii].pred === item.predId) { incReg = ins.incoming[ii].value; break; }
      }
      if (incReg == null || incReg === ins.dest) continue;
      const baseIncVal = D.getReg(baseState, incReg);
      const incVal = D.getReg(st, incReg);
      if (!incVal || incVal.kind === D.V.BOTTOM || incVal === baseIncVal) continue;
      const curPhiVal = D.getReg(st, ins.dest);
      if (!curPhiVal || curPhiVal.kind === D.V.BOTTOM) continue;
      if (D.leq(incVal, curPhiVal, db) && !D.leq(curPhiVal, incVal, db)) {
        st = D.refineReg(st, ins.dest, incVal);
        st = refineClosureCellIfRead(st, defs, ins.dest, incVal);
      }
    }
  }
  return st;
}

function refineForBranch(state, condReg, defs, taken, db, fromBlock, blocks, curBlockId, ctx) {
  const prevFrom = defs ? defs._refineFromBlock : undefined;
  const prevCur = defs ? defs._refineCurBlockId : undefined;
  const prevBlocks = defs ? defs._refineBlocks : undefined;
  const operands = [state];
  const ops = [{ k: 'eval', reg: condReg, taken, from: fromBlock, cur: curBlockId, sub: false }];
  try {
    while (ops.length > 0) {
      const op = ops.pop();
      if (op.k === 'eval') {
        const s = operands.pop();
        const provenPhis = [];
        if (defs) {
          defs._refineFromBlock = op.from;
          defs._refineCurBlockId = op.cur;
          defs._refineBlocks = blocks;
        }
        const r = refineStep(s, op.reg, defs, op.taken, db, op.from, blocks, op.cur, ctx, op.sub, provenPhis);
        if (!r || r.__refineSplit !== true) {
          operands.push(provenPhis.length > 0 ? syncSiblingPhis(r, s, provenPhis, blocks, defs, db) : r);
          continue;
        }
        if (r.syncPhi) provenPhis.push(r.syncPhi);
        if (provenPhis.length > 0) {
          ops.push({ k: 'syncPhi', base: s, phis: provenPhis });
        }
        if (r.mode === 'seq') {
          operands.push(r.state);
          ops.push({ k: 'eval', reg: r.rhsReg, taken: r.taken, from: null, cur: r.rhsBlock, sub: true });
          ops.push({ k: 'eval', reg: r.lhsReg, taken: r.taken, from: null, cur: r.lhsBlock, sub: true });
        } else {
          operands.push(r.state);
          ops.push({ k: 'join', base: r.state });
          ops.push({ k: 'evalWith', base: r.state, reg: r.rhsReg, taken: r.taken, cur: r.rhsBlock });
          ops.push({ k: 'eval', reg: r.lhsReg, taken: r.taken, from: null, cur: r.lhsBlock, sub: true });
        }
      } else if (op.k === 'syncPhi') {
        const st = operands.pop();
        operands.push(syncSiblingPhis(st, op.base, op.phis, blocks, defs, db));
      } else if (op.k === 'evalWith') {
        operands.push(op.base);
        ops.push({ k: 'eval', reg: op.reg, taken: op.taken, from: null, cur: op.cur, sub: true });
      } else {
        const s1 = operands.pop();
        const s0 = operands.pop();
        if (s0 === op.base && s1 === op.base) {
          operands.push(op.base);
        } else {
          const d0 = refinementContradicts(op.base, s0);
          const d1 = refinementContradicts(op.base, s1);
          if (d0 && !d1) operands.push(s1);
          else if (d1 && !d0) operands.push(s0);
          else operands.push(D.joinStates(s0, s1, db));
        }
      }
    }
    return operands.pop();
  } finally {
    if (defs) {
      defs._refineFromBlock = prevFrom;
      defs._refineCurBlockId = prevCur;
      defs._refineBlocks = prevBlocks;
    }
  }
}

function refineSplit(mode, state, taken, lhsReg, lhsBlock, rhsReg, rhsBlock, syncPhi) {
  return { __refineSplit: true, mode, state, taken, lhsReg, lhsBlock, rhsReg, rhsBlock, syncPhi: syncPhi || null };
}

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
    if (ctx && ctx._opaqueToStringTagMutated) return null;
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
    if (v.typeName === 'Boolean') {
      return preserveMeta(
        D.concrete(taken, 'boolean', v.provenance, v.labels, v.assumptionIds),
        SMT.mkConst(taken)
      );
    }
    if (!taken) {
      if (v.typeName === 'String') {
        return preserveMeta(
          D.concrete('', 'string', v.provenance, v.labels, v.assumptionIds),
          SMT.mkConst('')
        );
      }
      if (v.typeName === 'Number') {
        return preserveMeta(D.oneOf(FALSY_NUMBERS, 'number', v.provenance, v.labels), null);
      }
      if (v.typeName === 'BigInt') {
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

function resolvePropReadDef(state, defs, blocks, reg) {
  let cur = reg;
  const seen = new Set();
  while (cur != null && !seen.has(cur)) {
    seen.add(cur);
    const d = defs.get(cur);
    if (!d) return null;
    if (d.op === OP.GET_PROP && typeof d.propName === 'string') return d;
    if (d.op === OP.PHI && Array.isArray(d.incoming)) {
      // Unwrap loop-invariant PHIs (`[entry: reg, back: cur]`).
      let nonSelf = null;
      let multiNonSelf = false;
      for (let i = 0; i < d.incoming.length; i++) {
        const v = d.incoming[i].value;
        if (v === cur) continue;
        if (nonSelf === null) nonSelf = v;
        else if (nonSelf !== v) { multiNonSelf = true; break; }
      }
      if (nonSelf !== null && !multiNonSelf) {
        cur = nonSelf;
        continue;
      }
      // Unwrap short-circuit `lhs && obj.prop` PHIs (e.g. `var t = !!e && e.length`)
      // when `lhs` is provably truthy in `state`, so the false short-circuit edge
      // cannot have produced `cur`.
      if (blocks && d.incoming.length === 2) {
        let matchedRhs = null;
        for (let idx = 0; idx < 2; idx++) {
          const shortInc = d.incoming[idx];
          const rhsInc = d.incoming[1 - idx];
          const predBlock = blocks.get(shortInc.pred);
          if (!predBlock || !predBlock.terminator || predBlock.terminator.op !== OP.BRANCH) continue;
          if (predBlock.terminator.cond !== shortInc.value) continue;
          if (predBlock.terminator.trueTarget !== rhsInc.pred) continue;
          const rhsBlock = blocks.get(rhsInc.pred);
          if (!rhsBlock || !rhsBlock.terminator || rhsBlock.terminator.op !== OP.JUMP) continue;
          if (rhsBlock.terminator.target !== predBlock.terminator.falseTarget) continue;
          let lhsTruthy = D.truthiness(D.getReg(state, shortInc.value)) === true;
          if (!lhsTruthy) {
            const ld1 = defs.get(shortInc.value);
            const ld2 = (ld1 && ld1.op === OP.UN_OP && ld1.operator === '!') ? defs.get(ld1.operand) : null;
            if (ld2 && ld2.op === OP.UN_OP && ld2.operator === '!') {
              lhsTruthy = D.truthiness(D.getReg(state, ld2.operand)) === true;
            }
          }
          if (lhsTruthy) {
            matchedRhs = rhsInc.value;
            break;
          }
        }
        if (matchedRhs != null) {
          cur = matchedRhs;
          continue;
        }
      }
    }
    return null;
  }
  return null;
}

function readExactVariantProp(state, cell, propName) {
  const isNumericProp = /^\d+$/.test(propName);
  const checkStdProtoClean = (protoId) => {
    const pc = D.overlayGetField(state.heap, protoId, propName);
    if (!pc) return true;
    return !((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, propName)) ||
      (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, propName)) ||
      D.cellMeta(pc, 'any') || D.cellMeta(pc, 'computedWrite') ||
      D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource'));
  };
  let c = cell;
  const seen = new Set();
  let acc = null;
  while (c) {
    if (seen.has(c)) return null;
    seen.add(c);
    if (!c.fields || c.kind === 'Proxy') return null;
    if (c.getters && Object.prototype.hasOwnProperty.call(c.getters, propName)) return null;
    if (D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'widened')) {
      return null;
    }
    const isIndexContainer = c.kind === 'Array' || c.kind === 'TypedArray';
    // ECMA-262 §10.4.2 / §10.4.5: `meta.any` on an Array or TypedArray summarizes
    // integer-indexed elements only, never non-numeric string properties.
    if (D.cellMeta(c, 'any') && (!isIndexContainer || isNumericProp || propName === 'length')) {
      return null;
    }
    // ECMA-262 §10.1.8.1: a definite own data property shadows [[Prototype]],
    // regardless of `protoUnknown` / `protos` / `builtinBase`.
    if (Object.prototype.hasOwnProperty.call(c.fields, propName)) {
      const fv = c.fields[propName];
      const isMaybeAbsent = !!(c.maybeAbsentFields && c.maybeAbsentFields.has(propName));
      acc = acc ? D.join(acc, fv) : fv;
      if (!isMaybeAbsent) return acc;
    }
    if (c.protoUnknown || c.protos || c.builtinBase) return null;
    if (isIndexContainer && (isNumericProp || propName === 'length')) return null;
    if (c.kind === 'TypedArray' && (propName === 'byteLength' || propName === 'byteOffset' ||
        propName === 'buffer' || propName === 'BYTES_PER_ELEMENT')) {
      return null;
    }
    if (!c.proto || c.proto === 'builtin:Object.prototype' || c.proto === 'builtin:Array.prototype') {
      if (!c.proto && c.nullProto) {
        const undef = D.concrete(undefined, undefined, null);
        return acc ? D.join(acc, undef) : undef;
      }
      const walksArrayProto = c.proto === 'builtin:Array.prototype' || (!c.proto && c.kind === 'Array');
      if (!c.proto && c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array') return null;
      if (walksArrayProto) {
        if (ARRAY_PROTO_KEY_SET.has(propName)) return null;
        if (!checkStdProtoClean('builtin:Array.prototype')) return null;
      }
      if (OBJECT_PROTO_KEY_SET.has(propName)) return null;
      if (!checkStdProtoClean('builtin:Object.prototype')) return null;
      const undef = D.concrete(undefined, undefined, null);
      return acc ? D.join(acc, undef) : undef;
    }
    c = D.overlayGetField(state.heap, c.proto, propName);
    if (!c) return null;
  }
  return null;
}

function narrowDisjunctByProp(state, defs, blocks, varReg, keepFieldFn) {
  if (!state.heap) return state;
  const propDef = resolvePropReadDef(state, defs, blocks, varReg);
  if (!propDef) return state;
  const recvVal = D.getReg(state, propDef.object);
  if (!recvVal || recvVal.kind !== D.V.DISJUNCT || !Array.isArray(recvVal.variants)) return state;
  const kept = [];
  for (let vi = 0; vi < recvVal.variants.length; vi++) {
    const vv = recvVal.variants[vi];
    if (vv && vv.kind === D.V.OBJECT && vv.objId) {
      const cell = D.overlayGetField(state.heap, vv.objId, propDef.propName);
      const fv = cell ? readExactVariantProp(state, cell, propDef.propName) : null;
      if (fv && !keepFieldFn(fv)) continue;
    }
    kept.push(vv);
  }
  if (kept.length > 0 && kept.length < recvVal.variants.length) {
    const narrowedRecv = D.disjunct(kept, recvVal.provenance);
    state = D.refineReg(state, propDef.object, narrowedRecv);
    state = refineClosureCellIfRead(state, defs, propDef.object, narrowedRecv);
  }
  return state;
}

const READONLY_ARR_USE_CACHE = new WeakMap();

function instrMentionsReg(ins, reg) {
  if (!ins) return false;
  if (ins.object === reg || ins.callee === reg || ins.thisArg === reg ||
      ins.key === reg || ins.value === reg || ins.src === reg ||
      ins.left === reg || ins.right === reg || ins.operand === reg ||
      ins.cond === reg || ins.target === reg || ins.proto === reg ||
      ins.discriminant === reg || ins.iterable === reg || ins.iter === reg ||
      ins.awaitArg === reg || ins.arg === reg) {
    return true;
  }
  if (Array.isArray(ins.args) && ins.args.indexOf(reg) !== -1) return true;
  if (Array.isArray(ins.elements) && ins.elements.indexOf(reg) !== -1) return true;
  if (Array.isArray(ins.captures)) {
    for (let i = 0; i < ins.captures.length; i++) {
      const c = ins.captures[i];
      if (c === reg || (c && (c.reg === reg || c.value === reg))) return true;
    }
  }
  if (Array.isArray(ins.incoming)) {
    for (let i = 0; i < ins.incoming.length; i++) {
      const inc = ins.incoming[i];
      if (inc && inc.value === reg) return true;
    }
  }
  if (Array.isArray(ins.props)) {
    for (let i = 0; i < ins.props.length; i++) {
      const p = ins.props[i];
      if (p && (p.value === reg || p.keyReg === reg || p.key === reg)) return true;
    }
  }
  return false;
}

function isRegReadOnlyArrayUse(blocks, arrReg) {
  if (!(blocks instanceof Map) || arrReg == null) return false;
  let cache = READONLY_ARR_USE_CACHE.get(blocks);
  if (!cache) {
    cache = new Map();
    READONLY_ARR_USE_CACHE.set(blocks, cache);
  }
  const hit = cache.get(arrReg);
  if (hit !== undefined) return hit;
  let ok = true;
  const seen = new Set([arrReg]);
  const work = [arrReg];
  while (work.length > 0 && ok) {
    const cur = work.pop();
    for (const blk of blocks.values()) {
      if (!blk) continue;
      if (Array.isArray(blk.instructions)) {
        for (let i = 0; i < blk.instructions.length; i++) {
          const ins = blk.instructions[i];
          if (!ins || ins.dest === cur) continue;
          if (ins.op === OP.GET_PROP && ins.object === cur && ins.propName === 'length') continue;
          if (ins.op === OP.GET_INDEX && ins.object === cur && ins.key !== cur) continue;
          if (ins.op === OP.UN_OP && (ins.operator === '!' || ins.operator === 'typeof') && ins.operand === cur) continue;
          if (ins.op === OP.COPY && ins.src === cur && ins.dest != null) {
            if (!seen.has(ins.dest)) { seen.add(ins.dest); work.push(ins.dest); }
            continue;
          }
          if (ins.op === OP.PHI && Array.isArray(ins.incoming) && ins.dest != null) {
            let inPhi = false;
            for (let pi = 0; pi < ins.incoming.length; pi++) {
              if (ins.incoming[pi] && ins.incoming[pi].value === cur) { inPhi = true; break; }
            }
            if (inPhi) {
              if (!seen.has(ins.dest)) { seen.add(ins.dest); work.push(ins.dest); }
              continue;
            }
          }
          if (instrMentionsReg(ins, cur)) { ok = false; break; }
        }
      }
      if (!ok) break;
      const term = blk.terminator;
      if (term) {
        if (!(term.op === OP.BRANCH && term.cond === cur) && instrMentionsReg(term, cur)) {
          ok = false;
          break;
        }
      }
    }
  }
  cache.set(arrReg, ok);
  return ok;
}

// ECMA-262 §20.1.2.17 / §20.1.2.22 / §20.1.2.5 (`Object.keys/values/entries`):
// when an unmutated result array `l = Object.keys(x)` is proven non-empty
// (`d < l.length` with `d >= 0`, `l.length > 0`, `if (l.length)`), `x` cannot
// be any value whose `Object.keys(v)` is provably `[]` (null/undefined,
// numbers/booleans/symbols/BigInts, `""`, or unmaterialized standard built-in
// constructors/prototypes/bound methods with zero own enumerable properties).
function refineObjectKeysArgNonEmpty(st, defs, arrReg, blocks, db, ctx) {
  if (!st || !defs || arrReg == null || !(blocks instanceof Map)) return st;
  let curArrReg = arrReg;
  const seenArr = new Set();
  while (curArrReg != null && !seenArr.has(curArrReg)) {
    seenArr.add(curArrReg);
    const ad = defs.get(curArrReg);
    if (ad && ad.op === OP.COPY && ad.src != null) { curArrReg = ad.src; continue; }
    break;
  }
  const arrDef = defs.get(curArrReg);
  if (!arrDef || arrDef.op !== OP.CALL || !Array.isArray(arrDef.args) || arrDef.args.length < 1 ||
      (arrDef.spreadIndices && arrDef.spreadIndices.length > 0)) {
    return st;
  }
  const calleeV = D.getReg(st, arrDef.callee);
  if (!calleeV || calleeV.kind !== D.V.BOUND_METHOD || calleeV.ownerType !== 'GlobalObjectCtor' ||
      (calleeV.methodName !== 'keys' && calleeV.methodName !== 'values' && calleeV.methodName !== 'entries')) {
    return st;
  }
  if (!isRegReadOnlyArrayUse(blocks, curArrReg)) return st;
  const srcReg = arrDef.args[0];
  if (srcReg == null) return st;
  const srcVal = D.getReg(st, srcReg);
  if (!srcVal || srcVal.kind === D.V.BOTTOM) return st;
  const noOpaqueMut = !(ctx && ctx._opaqueMetaMutated);
  const isZeroEnumPrim = (x) =>
    x === null || x === undefined || typeof x === 'number' || typeof x === 'boolean' ||
    typeof x === 'symbol' || typeof x === 'bigint' || x === '';
  const isZeroEnumVariant = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return true;
    if (v.kind === D.V.CONCRETE) return isZeroEnumPrim(v.value);
    if (v.kind === D.V.INTERVAL) return true;
    if (v.kind === D.V.OPAQUE) {
      if (v.typeName === 'Number' || v.typeName === 'Boolean' ||
          v.typeName === 'Symbol' || v.typeName === 'BigInt') {
        return true;
      }
      if (noOpaqueMut && v.typeName && v.typeName.startsWith('Global') && !v.domCell) {
        const bn = db ? TDB.builtinNameOf(db, v) : null;
        if (typeof bn === 'string' && (!st.heap || !D.overlayGet(st.heap, 'dom:global:' + bn))) {
          return true;
        }
      }
      return false;
    }
    if (v.kind === D.V.BOUND_METHOD) {
      if (!noOpaqueMut) return false;
      const bKey = 'dom:bound:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '');
      return !st.heap || !D.overlayGet(st.heap, bKey);
    }
    if (v.kind === D.V.OBJECT && typeof v.objId === 'string' &&
        v.objId.startsWith('builtin:') && v.objId.endsWith('.prototype')) {
      return noOpaqueMut && (!st.heap || !D.overlayGet(st.heap, v.objId));
    }
    return false;
  };
  let narrowed = srcVal;
  if (srcVal.kind === D.V.DISJUNCT && Array.isArray(srcVal.variants)) {
    const kept = [];
    let changed = false;
    for (let vi = 0; vi < srcVal.variants.length; vi++) {
      const vv = srcVal.variants[vi];
      if (vv && vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
        const kv = vv.values.filter((x) => !isZeroEnumPrim(x));
        if (kv.length === 0) { changed = true; continue; }
        if (kv.length < vv.values.length) {
          changed = true;
          kept.push(kv.length === 1 ? D.concrete(kv[0], typeof kv[0], vv.provenance, vv.labels) : D.oneOf(kv, vv.provenance, vv.labels));
          continue;
        }
      } else if (isZeroEnumVariant(vv)) {
        changed = true;
        continue;
      }
      kept.push(vv);
    }
    if (changed) {
      narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, srcVal.provenance);
    }
  } else if (srcVal.kind === D.V.ONE_OF && Array.isArray(srcVal.values)) {
    const kv = srcVal.values.filter((x) => !isZeroEnumPrim(x));
    if (kv.length < srcVal.values.length) {
      narrowed = kv.length === 0
        ? D.bottom()
        : (kv.length === 1 ? D.concrete(kv[0], typeof kv[0], srcVal.provenance, srcVal.labels) : D.oneOf(kv, srcVal.provenance, srcVal.labels));
    }
  } else if (isZeroEnumVariant(srcVal)) {
    narrowed = D.bottom();
  }
  if (narrowed !== srcVal) {
    st = D.refineReg(st, srcReg, narrowed);
    st = refineClosureCellIfRead(st, defs, srcReg, narrowed);
  }
  return st;
}

// ECMA-262 §B.2.2.1 (`Object.prototype.__proto__`) & §20.1.3.1
// (`Object.prototype.constructor`): on any non-Proxy, non-builtin plain
// object/Array inheriting strictly from `Object.prototype` (or `Array.prototype`)
// without own `__proto__`/`constructor` properties and without prototype
// tampering, reading `obj['__proto__']` yields a truthy `[[Prototype]]` Object
// and reading `obj['constructor']` yields truthy `%Object%`/`%Array%`.
// Therefore proving `obj[key]` is falsy (`!obj[key]`), `=== undefined`,
// `== null`, or `typeof obj[key] === 'undefined'` proves primitive `key` is
// `!__proto__` and `!constructor`.
function refineKeyNotInheritedSpecial(state, defs, objReg, keyReg, ctx, strictUndefinedOnly) {
  if (objReg == null || keyReg == null || !state || !state.heap) return state;
  const objVal = D.getReg(state, objReg);
  const keyVal = D.getReg(state, keyReg);
  if (!objVal || objVal.kind === D.V.BOTTOM || !keyVal || keyVal.kind === D.V.BOTTOM) return state;
  const keyVars = D.disjunctVariants(keyVal);
  if (keyVars.length === 0) return state;
  for (let ki = 0; ki < keyVars.length; ki++) {
    const kv = keyVars[ki];
    if (!kv || kv.kind === D.V.BOTTOM) continue;
    if (kv.kind === D.V.CONCRETE) {
      if (kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function')) continue;
      return state;
    }
    if (kv.kind === D.V.ONE_OF) {
      if (Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
      return state;
    }
    if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) continue;
    if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
        kv.typeName === 'Number' || kv.typeName === 'number' ||
        kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
        kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
        kv.typeName === 'BigInt' || kv.typeName === 'bigint')) continue;
    return state;
  }
  const objVars = D.disjunctVariants(objVal);
  if (objVars.length === 0) return state;
  let protoInheritedOk = true;
  let ctorInheritedOk = true;
  if (ctx && ctx._tamperedMethodNames) {
    if (ctx._tamperedMethodNames.has('__proto__')) protoInheritedOk = false;
    if (ctx._tamperedMethodNames.has('constructor')) ctorInheritedOk = false;
  }
  const valueMayBeUndefined = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(v);
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.TOP) return true;
      if (vv.kind === D.V.CONCRETE) {
        if (vv.value === undefined) return true;
        continue;
      }
      if (vv.kind === D.V.ONE_OF) {
        if (!Array.isArray(vv.values) || vv.values.some(x => x === undefined)) return true;
        continue;
      }
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
          vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD) {
        continue;
      }
      if (vv.kind === D.V.OPAQUE) {
        if (vv.objectOrNull) continue;
        const tns = (vv.typeName || (vv.typeNames && vv.typeNames.size > 0)) ? D.allTypeNames(vv) : null;
        if (tns && tns.size > 0) {
          let anyUndef = false;
          for (const tn of tns) {
            if (tn === 'undefined') { anyUndef = true; break; }
          }
          if (!anyUndef) continue;
        }
        return true;
      }
      return true;
    }
    return false;
  };
  const valPassesCheck = (v) => strictUndefinedOnly ? !valueMayBeUndefined(v) : (D.truthiness(v) === true);
  const cwAllowsKey = (c, propName, fact) => {
    const cw = D.cellMeta(c, 'computedWrite');
    if (!cw || cw.kind === D.V.BOTTOM) return true;
    if (valPassesCheck(cw)) return true;
    const cwKey = D.cellMeta(c, 'computedWriteKey');
    return D.keyValueExcludesProp(cwKey, propName, fact);
  };
  const checkProtoCell = (protoId) => {
    const pc = D.overlayGet(state.heap, protoId);
    if (!pc) return;
    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
        D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasDeletedProp')) {
      protoInheritedOk = false;
      ctorInheritedOk = false;
      return;
    }
    if (!cwAllowsKey(pc, '__proto__', '!__proto__')) protoInheritedOk = false;
    if (!cwAllowsKey(pc, 'constructor', '!constructor')) ctorInheritedOk = false;
    if ((pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, '__proto__')) ||
        (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, '__proto__') &&
          !valPassesCheck(pc.fields['__proto__']))) {
      protoInheritedOk = false;
    }
    if ((pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'constructor')) ||
        (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'constructor') &&
          !valPassesCheck(pc.fields['constructor']))) {
      ctorInheritedOk = false;
    }
  };
  checkProtoCell('builtin:Object.prototype');
  let excludeProto = true;
  let excludeCtor = true;
  let excludePrototype = true;
  let sawArrayProtoInherited = false;
  let sawArrayCtorInherited = false;
  let sawFnProtoInherited = false;
  let sawFnCtorInherited = false;
  let sawPrimProtoInherited = false;
  let sawPrimCtorInherited = false;
  let hasBuiltinProtoOrCtor = false;
  let allInheritFnProto = true;
  const ownDefPassesCheck = (cell, k, fact) => {
    if (!cell || cell.kind === 'Proxy' || !cell.fields) return false;
    if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') ||
        D.cellMeta(cell, 'hasDeletedProp')) return false;
    if (!cwAllowsKey(cell, k, fact)) return false;
    if (!Object.prototype.hasOwnProperty.call(cell.fields, k)) return false;
    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) return false;
    if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, k)) return false;
    return valPassesCheck(cell.fields[k]);
  };
  const untrackedFnOverrides = (k, fact) => {
    const uc = D.overlayGet(state.heap, 'dom:__untracked_writes__');
    if (!uc || !uc.fields) return false;
    const keys = ['Function', '*'];
    for (let ui = 0; ui < keys.length; ui++) {
      const wt = keys[ui];
      if (!Object.prototype.hasOwnProperty.call(uc.fields, wt)) continue;
      if (valPassesCheck(uc.fields[wt])) continue;
      const uKey = D.cellMeta(uc, 'key:' + wt);
      if (!D.keyValueExcludesProp(uKey, k, fact)) return true;
    }
    return false;
  };
  const stdCtorsOverride = (k, fact) => {
    for (const tn in D.DYN_IDX_STD_CTORS) {
      const gc = D.overlayGet(state.heap, 'dom:global:' + D.DYN_IDX_STD_CTORS[tn]);
      if (!gc) continue;
      if (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
          D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
          D.cellProtos(gc).length > 0 ||
          (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, k)) ||
          (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, k) && !valPassesCheck(gc.fields[k])) ||
          !cwAllowsKey(gc, k, fact)) {
        return true;
      }
    }
    return false;
  };
  const boundMethodCellOverrides = (ov, k, fact) => {
    const bKey = 'dom:bound:' + (ov.ownerType || '') + ':' + (ov.namespaceName || '') + ':' + (ov.methodName || '');
    const bc = D.overlayGet(state.heap, bKey);
    if (bc && (D.cellMeta(bc, 'any') || D.cellMeta(bc, 'widened') ||
        D.cellMeta(bc, 'opaqueSource') || D.cellMeta(bc, 'hasDeletedProp') || bc.protoUnknown ||
        D.cellProtos(bc).length > 0 ||
        (bc.getters && Object.prototype.hasOwnProperty.call(bc.getters, k)) ||
        (bc.fields && Object.prototype.hasOwnProperty.call(bc.fields, k) && !valPassesCheck(bc.fields[k])) ||
        !cwAllowsKey(bc, k, fact))) {
      return true;
    }
    return untrackedFnOverrides(k, fact);
  };
  const isJsonProtoFn = (ov) => !!(ov && ov.kind === D.V.OPAQUE && ov.jsonOrProto &&
    ov.typeName === 'Function' && !ov.domCell && !(ov.typeNames && ov.typeNames.size > 1) &&
    !(ctx && ctx._opaqueMetaMutated));
  for (let oi = 0; oi < objVars.length && (excludeProto || excludeCtor || excludePrototype); oi++) {
    const ov = objVars[oi];
    if (!ov || ov.kind === D.V.BOTTOM) continue;
    if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
        Object.prototype.hasOwnProperty.call(D.DYN_IDX_STD_CTORS, ov.typeName)) {
      hasBuiltinProtoOrCtor = true;
      const gCellId = 'dom:global:' + D.DYN_IDX_STD_CTORS[ov.typeName];
      const gc = D.overlayGet(state.heap, gCellId);
      const gcHasBad = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
        D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
        D.cellProtos(gc).length > 0));
      if (gcHasBad) {
        excludeProto = false; excludeCtor = false; excludePrototype = false; allInheritFnProto = false; break;
      }
      const gcOverrides = (k, fact) => !!(gc && (
        (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, k)) ||
        (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, k) && !valPassesCheck(gc.fields[k])) ||
        !cwAllowsKey(gc, k, fact)
      ));
      if (!protoInheritedOk || gcOverrides('__proto__', '!__proto__') || untrackedFnOverrides('__proto__', '!__proto__')) excludeProto = false;
      else sawFnProtoInherited = true;
      if (!ctorInheritedOk || gcOverrides('constructor', '!constructor') || untrackedFnOverrides('constructor', '!constructor')) excludeCtor = false;
      else sawFnCtorInherited = true;
      if ((ctx && ctx._tamperedMethodNames && ctx._tamperedMethodNames.has('prototype')) ||
          gcOverrides('prototype', '!prototype') || untrackedFnOverrides('prototype', '!prototype')) {
        excludePrototype = false;
      }
      continue;
    }
    if (ov.kind === D.V.BOUND_METHOD) {
      hasBuiltinProtoOrCtor = true;
      excludePrototype = false;
      if (!protoInheritedOk || boundMethodCellOverrides(ov, '__proto__', '!__proto__')) excludeProto = false;
      else sawFnProtoInherited = true;
      if (!ctorInheritedOk || boundMethodCellOverrides(ov, 'constructor', '!constructor')) excludeCtor = false;
      else sawFnCtorInherited = true;
      continue;
    }
    if (isJsonProtoFn(ov)) {
      hasBuiltinProtoOrCtor = true;
      excludePrototype = false;
      if (!protoInheritedOk || untrackedFnOverrides('__proto__', '!__proto__') || stdCtorsOverride('__proto__', '!__proto__')) excludeProto = false;
      else sawFnProtoInherited = true;
      if (!ctorInheritedOk || untrackedFnOverrides('constructor', '!constructor') || stdCtorsOverride('constructor', '!constructor')) excludeCtor = false;
      else sawFnCtorInherited = true;
      continue;
    }
    // ECMA-262 §25.5.1: JSON.parse never creates an own property with value
    // `undefined`, and null/undefined receivers throw TypeError on property
    // access before `=== undefined` is evaluated. Thus on an unmutated JSON
    // value, `ov['__proto__']` and `ov['constructor']` can never be `undefined`
    // while the corresponding built-in prototypes are intact.
    if (strictUndefinedOnly && ov.kind === D.V.OPAQUE && ov.jsonDecoded && !ov.domCell &&
        !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)) &&
        (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Array' ||
          ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean')) {
      allInheritFnProto = false;
      if (!protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      excludePrototype = false;
      if (ov.typeName === 'Array' || (!ov.notArray && (!ov.typeName || ov.typeName === 'Object' || ov.objectOrNull))) {
        sawArrayProtoInherited = true;
        sawArrayCtorInherited = true;
      }
      if (!ov.typeName && !ov.objectOrNull) {
        sawPrimProtoInherited = true;
        sawPrimCtorInherited = true;
      } else if (ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean') {
        checkProtoCell('builtin:' + ov.typeName + '.prototype');
        if (!protoInheritedOk) excludeProto = false;
        if (!ctorInheritedOk) excludeCtor = false;
      }
      continue;
    }
    if (ov.kind !== D.V.OBJECT || !ov.objId) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; allInheritFnProto = false; break;
    }
    if (ov.objId === 'builtin:Object.prototype') {
      hasBuiltinProtoOrCtor = true;
      allInheritFnProto = false;
      // `Object.prototype.__proto__` is `null` (not `undefined`, but falsy),
      // while `Object.prototype.constructor` is truthy `%Object%`.
      if (!strictUndefinedOnly || !protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      excludePrototype = false;
      continue;
    }
    if (ov.objId === 'builtin:Array.prototype') {
      hasBuiltinProtoOrCtor = true;
      allInheritFnProto = false;
      if (!protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      sawArrayProtoInherited = true;
      sawArrayCtorInherited = true;
      excludePrototype = false;
      continue;
    }
    if (ov.objId === 'builtin:Function.prototype') {
      hasBuiltinProtoOrCtor = true;
      if (!protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      sawFnProtoInherited = true;
      sawFnCtorInherited = true;
      excludePrototype = false;
      continue;
    }
    if (ov.objId.startsWith('builtin:')) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; allInheritFnProto = false; break;
    }
    allInheritFnProto = false;
    const cell = D.overlayGet(state.heap, ov.objId);
    if (!cell || cell.kind === 'Proxy' ||
        (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; break;
    }
    if (excludePrototype && !ownDefPassesCheck(cell, 'prototype', '!prototype')) {
      excludePrototype = false;
    }
    const protos = D.cellProtos(cell);
    const isArr = cell.kind === 'Array';
    const inheritsObjProto = !cell.nullProto && !cell.protoUnknown &&
      !protos.some(p => p === null) &&
      (protos.length === 0 ||
        (isArr
          ? protos.every(p => p === 'builtin:Array.prototype' || p === 'builtin:Object.prototype')
          : protos.every(p => p === 'builtin:Object.prototype'))) &&
      !D.cellMeta(cell, 'opaqueSource') && (isArr || !D.cellMeta(cell, 'any'));
    if (excludeProto && !ownDefPassesCheck(cell, '__proto__', '!__proto__')) {
      const shadowed = (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, '__proto__')) ||
        (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, '__proto__') &&
          !valPassesCheck(cell.fields['__proto__']));
      if (!protoInheritedOk || !inheritsObjProto || shadowed || !cwAllowsKey(cell, '__proto__', '!__proto__')) {
        excludeProto = false;
      } else if (isArr) {
        sawArrayProtoInherited = true;
      }
    }
    if (excludeCtor && !ownDefPassesCheck(cell, 'constructor', '!constructor')) {
      const shadowed = (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, 'constructor')) ||
        (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, 'constructor') &&
          !valPassesCheck(cell.fields['constructor']));
      if (!ctorInheritedOk || !inheritsObjProto || shadowed || !cwAllowsKey(cell, 'constructor', '!constructor')) {
        excludeCtor = false;
      } else if (isArr) {
        sawArrayCtorInherited = true;
      }
    }
  }
  if (sawArrayProtoInherited || sawArrayCtorInherited) {
    checkProtoCell('builtin:Array.prototype');
    if (sawArrayProtoInherited && !protoInheritedOk) excludeProto = false;
    if (sawArrayCtorInherited && !ctorInheritedOk) excludeCtor = false;
  }
  if (sawFnProtoInherited || sawFnCtorInherited) {
    checkProtoCell('builtin:Function.prototype');
    if (sawFnProtoInherited && !protoInheritedOk) excludeProto = false;
    if (sawFnCtorInherited && !ctorInheritedOk) excludeCtor = false;
  }
  if (sawPrimProtoInherited || sawPrimCtorInherited) {
    checkProtoCell('builtin:String.prototype');
    checkProtoCell('builtin:Number.prototype');
    checkProtoCell('builtin:Boolean.prototype');
    if (sawPrimProtoInherited && !protoInheritedOk) excludeProto = false;
    if (sawPrimCtorInherited && !ctorInheritedOk) excludeCtor = false;
  }
  const facts = [];
  if (excludeProto) facts.push('!__proto__');
  if (excludeCtor) facts.push('!constructor');
  if (excludePrototype) facts.push('!prototype');
  // ECMA-262 §20.1.3 / §20.2.3: when `obj[k] === undefined` (or falsy) is
  // evaluated on a value set that includes an intrinsic prototype or global
  // constructor, also exclude intact built-in prototype method names so
  // subsequent `defaults`-style writes (`obj[k] = v`) onto `Object.prototype`
  // or `Function.prototype` do not falsely clobber `toString` / `valueOf` /
  // `hasOwnProperty` / `call` / `apply` / `bind`.
  if (hasBuiltinProtoOrCtor) {
    const protoCellIntactFor = (protoId, m) => {
      const pc = D.overlayGet(state.heap, protoId);
      if (!pc) return true;
      if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
          D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasDeletedProp')) {
        return false;
      }
      if (!cwAllowsKey(pc, m, '!' + m)) return false;
      if (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, m)) return false;
      if (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, m) && !valPassesCheck(pc.fields[m])) return false;
      return true;
    };
    const objVarsAllHaveBuiltinMethod = (m, requireFnProto) => {
      if (ctx && ctx._tamperedMethodNames && ctx._tamperedMethodNames.has(m)) return false;
      if (!protoCellIntactFor('builtin:Object.prototype', m)) return false;
      if (requireFnProto && !protoCellIntactFor('builtin:Function.prototype', m)) return false;
      for (let oi = 0; oi < objVars.length; oi++) {
        const ov = objVars[oi];
        if (!ov || ov.kind === D.V.BOTTOM) continue;
        if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
            Object.prototype.hasOwnProperty.call(D.DYN_IDX_STD_CTORS, ov.typeName)) {
          const gCellId = 'dom:global:' + D.DYN_IDX_STD_CTORS[ov.typeName];
          const gc = D.overlayGet(state.heap, gCellId);
          if (gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
              D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
              D.cellProtos(gc).length > 0 ||
              (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, m)) ||
              (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, m) && !valPassesCheck(gc.fields[m])) ||
              !cwAllowsKey(gc, m, '!' + m))) {
            return false;
          }
          if (untrackedFnOverrides(m, '!' + m)) return false;
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (ov.kind === D.V.BOUND_METHOD) {
          if (boundMethodCellOverrides(ov, m, '!' + m)) return false;
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (isJsonProtoFn(ov)) {
          if (untrackedFnOverrides(m, '!' + m) || stdCtorsOverride(m, '!' + m)) return false;
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (requireFnProto) {
          if (ov.kind === D.V.OBJECT && ov.objId === 'builtin:Function.prototype') continue;
          return false;
        }
        if (strictUndefinedOnly && ov.kind === D.V.OPAQUE && ov.jsonDecoded && !ov.domCell &&
            !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)) &&
            (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Array' ||
              ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean')) {
          if (ov.typeName === 'Array' || (!ov.notArray && (!ov.typeName || ov.typeName === 'Object' || ov.objectOrNull))) {
            if (!protoCellIntactFor('builtin:Array.prototype', m)) return false;
          }
          if (!ov.typeName && !ov.objectOrNull) {
            if (!protoCellIntactFor('builtin:String.prototype', m) ||
                !protoCellIntactFor('builtin:Number.prototype', m) ||
                !protoCellIntactFor('builtin:Boolean.prototype', m)) return false;
          } else if (ov.typeName === 'String' || ov.typeName === 'Number' || ov.typeName === 'Boolean') {
            if (!protoCellIntactFor('builtin:' + ov.typeName + '.prototype', m)) return false;
          }
          continue;
        }
        if (ov.kind !== D.V.OBJECT || !ov.objId) return false;
        if (ov.objId === 'builtin:Object.prototype') continue;
        if (ov.objId === 'builtin:Array.prototype') {
          if (!protoCellIntactFor('builtin:Array.prototype', m)) return false;
          continue;
        }
        if (ov.objId === 'builtin:Function.prototype') {
          if (!protoCellIntactFor('builtin:Function.prototype', m)) return false;
          continue;
        }
        if (ov.objId.startsWith('builtin:')) return false;
        const cell = D.overlayGet(state.heap, ov.objId);
        if (!cell || cell.kind === 'Proxy' ||
            (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) {
          return false;
        }
        if (ownDefPassesCheck(cell, m, '!' + m)) continue;
        const protos = D.cellProtos(cell);
        const isArr = cell.kind === 'Array';
        const inheritsObjProto = !cell.nullProto && !cell.protoUnknown &&
          !protos.some(p => p === null) &&
          (protos.length === 0 ||
            (isArr
              ? protos.every(p => p === 'builtin:Array.prototype' || p === 'builtin:Object.prototype')
              : protos.every(p => p === 'builtin:Object.prototype'))) &&
          !D.cellMeta(cell, 'opaqueSource') && (isArr || !D.cellMeta(cell, 'any'));
        const shadowed = (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, m)) ||
          (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, m) && !valPassesCheck(cell.fields[m]));
        if (!inheritsObjProto || shadowed || !cwAllowsKey(cell, m, '!' + m)) return false;
        if (isArr && !protoCellIntactFor('builtin:Array.prototype', m)) return false;
      }
      return true;
    };
    const objProtoMethods = ['toString', 'valueOf', 'hasOwnProperty', 'isPrototypeOf', 'propertyIsEnumerable', 'toLocaleString'];
    for (let mi = 0; mi < objProtoMethods.length; mi++) {
      const m = objProtoMethods[mi];
      if (objVarsAllHaveBuiltinMethod(m, false)) facts.push('!' + m);
    }
    if (allInheritFnProto) {
      const fnProtoMethods = ['call', 'apply', 'bind'];
      for (let mi = 0; mi < fnProtoMethods.length; mi++) {
        const m = fnProtoMethods[mi];
        if (objVarsAllHaveBuiltinMethod(m, true)) facts.push('!' + m);
      }
    }
  }
  if (facts.length === 0) return state;
  return addGuardFacts(state, defs, keyReg, D.freezeSet(facts));
}

const STRICT_EQ_PRIM_TNS = new Set([
  'String', 'string', 'Number', 'number', 'Boolean', 'boolean',
  'Symbol', 'symbol', 'BigInt', 'bigint', 'undefined', 'null',
]);
const STRICT_EQ_NON_CALLABLE_OBJ_TNS = new Set([
  'Array', 'RegExp', 'Date', 'Map', 'Set', 'WeakMap', 'WeakSet',
  'Error', 'Promise', 'ArrayBuffer', 'DataView',
]);
const STRICT_EQ_DEF_OBJ_TNS = new Set([
  'Object', 'Array', 'Function', 'RegExp', 'Date', 'Map', 'Set',
  'WeakMap', 'WeakSet', 'Error', 'Promise', 'ArrayBuffer', 'DataView',
]);

// ECMA-262 §7.2.15 IsStrictlyEqual: return true ONLY when every concrete pair
// `(x, y)` in `γ(av) × γ(bv)` is provably not strictly equal (`x !== y`).
function strictEqVariantsDisjoint(av, bv, state, ctx) {
  if (!av || av.kind === D.V.BOTTOM || !bv || bv.kind === D.V.BOTTOM) return true;
  if (av.kind === D.V.TOP || bv.kind === D.V.TOP) return false;
  const primTagOf = (v) => {
    if (v.kind === D.V.CONCRETE) {
      if (v.value === null) return 'null';
      return (typeof v.value !== 'object' && typeof v.value !== 'function') ? typeof v.value : null;
    }
    if (v.kind === D.V.INTERVAL) return 'number';
    if (v.kind === D.V.STR_PATTERN) return 'string';
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      const t0 = v.values[0] === null ? 'null' : typeof v.values[0];
      if (t0 === 'object' || t0 === 'function') return null;
      for (let i = 1; i < v.values.length; i++) {
        const ti = v.values[i] === null ? 'null' : typeof v.values[i];
        if (ti !== t0) return null;
      }
      return t0;
    }
    if (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) && v.typeName) {
      const tn = v.typeName;
      if (tn === 'String' || tn === 'string') return 'string';
      if (tn === 'Number' || tn === 'number') return 'number';
      if (tn === 'Boolean' || tn === 'boolean') return 'boolean';
      if (tn === 'Symbol' || tn === 'symbol') return 'symbol';
      if (tn === 'BigInt' || tn === 'bigint') return 'bigint';
      if (tn === 'undefined') return 'undefined';
      if (tn === 'null') return 'null';
    }
    return null;
  };
  const isDefPrim = (v) => {
    if (primTagOf(v) !== null) return true;
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      return v.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
    }
    if (v.kind === D.V.OPAQUE && v.typeNames && v.typeNames.size > 0) {
      for (const tn of v.typeNames) {
        if (!STRICT_EQ_PRIM_TNS.has(tn)) return false;
      }
      return true;
    }
    return false;
  };
  const isDefObj = (v) => !!(
    v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST ||
    (v.kind === D.V.OPAQUE && (
      v.domCell || v.boundCall || v._promiseBox ||
      (!v.typeName && !!(v.objectOrNull && v.notNull)) ||
      (v.typeName && !(v.typeNames && v.typeNames.size > 1) &&
        (STRICT_EQ_DEF_OBJ_TNS.has(v.typeName) || isGlobalCtorTypeName(v.typeName))) ||
      (v.typeNames && v.typeNames.size > 0 &&
        [...v.typeNames].every(tn => STRICT_EQ_DEF_OBJ_TNS.has(tn) || isGlobalCtorTypeName(tn)))
    ))
  );
  if ((isDefPrim(av) && isDefObj(bv)) || (isDefPrim(bv) && isDefObj(av))) return true;
  const pa = primTagOf(av);
  const pb = primTagOf(bv);
  if (pa && pb && pa !== pb) return true;
  if (av.kind === D.V.CONCRETE && bv.kind === D.V.CONCRETE) {
    if (av.value !== bv.value) return true;
  } else if (av.kind === D.V.CONCRETE && bv.kind === D.V.ONE_OF && Array.isArray(bv.values)) {
    if (!bv.values.some(x => av.value === x)) return true;
  } else if (bv.kind === D.V.CONCRETE && av.kind === D.V.ONE_OF && Array.isArray(av.values)) {
    if (!av.values.some(x => bv.value === x)) return true;
  } else if (av.kind === D.V.ONE_OF && bv.kind === D.V.ONE_OF &&
      Array.isArray(av.values) && Array.isArray(bv.values)) {
    let anyEq = false;
    for (let i = 0; i < av.values.length && !anyEq; i++) {
      for (let j = 0; j < bv.values.length; j++) {
        if (av.values[i] === bv.values[j]) { anyEq = true; break; }
      }
    }
    if (!anyEq) return true;
  }
  const cellOf = (v) => (v.kind === D.V.OBJECT && v.objId && state && state.heap)
    ? D.overlayGetStruct(state.heap, v.objId) : null;
  if (av.kind === D.V.OBJECT && bv.kind === D.V.OBJECT && av.objId && bv.objId && av.objId !== bv.objId &&
      !D.isDomCellKey(av.objId) && !D.isDomCellKey(bv.objId)) {
    const ca = cellOf(av);
    const cb = cellOf(bv);
    if (!(ca && ca.kind === 'Proxy') && !(cb && cb.kind === 'Proxy')) return true;
  }
  const isDefCallable = (v) => !!(
    v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
    (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) &&
      (v.typeName === 'Function' || v.boundCall || isGlobalCtorTypeName(v.typeName)))
  );
  const isDefNonCallableObj = (v) => {
    if (v.kind === D.V.OBJECT) {
      if (v.objId && v.objId.startsWith('builtin:')) return v.objId !== 'builtin:Function.prototype';
      const c = cellOf(v);
      return !!(c && c.kind !== 'Function' && c.kind !== 'Proxy' && !c.callable);
    }
    if (v.kind === D.V.OPAQUE) {
      if (v.jsonDecoded && (v.typeName === 'Object' || v.typeName === 'Array' || (!v.typeName && v.objectOrNull && v.notNull))) {
        return true;
      }
      if (!(v.typeNames && v.typeNames.size > 1) && v.typeName && STRICT_EQ_NON_CALLABLE_OBJ_TNS.has(v.typeName)) {
        return true;
      }
    }
    return false;
  };
  if ((isDefCallable(av) && isDefNonCallableObj(bv)) || (isDefCallable(bv) && isDefNonCallableObj(av))) {
    return true;
  }
  if (av.kind === D.V.CLOSURE && bv.kind === D.V.CLOSURE && av.fnCell && bv.fnCell && av.fnCell !== bv.fnCell) {
    return true;
  }
  if ((av.kind === D.V.CLOSURE && bv.kind === D.V.BOUND_METHOD) ||
      (bv.kind === D.V.CLOSURE && av.kind === D.V.BOUND_METHOD)) {
    return true;
  }
  if (av.kind === D.V.OPAQUE && !(av.typeNames && av.typeNames.size > 1) && isGlobalCtorTypeName(av.typeName) &&
      bv.kind === D.V.OPAQUE && !(bv.typeNames && bv.typeNames.size > 1) && isGlobalCtorTypeName(bv.typeName) &&
      av.typeName !== bv.typeName) {
    return true;
  }
  const jsonTreeClean = !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated || ctx._opaqueJsonTreeMutated));
  if (jsonTreeClean) {
    const isEscapedIntoJson = (oid) => !!(oid && ctx &&
      ctx._jsonEscapedObjIds && ctx._jsonEscapedObjIds.has(oid));
    const isJsonDisjFromNonJsonObj = (v) => !!(
      (v.kind === D.V.OBJECT && !isEscapedIntoJson(v.objId)) ||
      v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
      (v.kind === D.V.OPAQUE && (
        v.domCell || v.boundCall || v._promiseBox ||
        (!(v.typeNames && v.typeNames.size > 1) && v.typeName && (
          v.typeName === 'Function' || v.typeName === 'Symbol' || v.typeName === 'BigInt' ||
          STRICT_EQ_NON_CALLABLE_OBJ_TNS.has(v.typeName) && v.typeName !== 'Array' ||
          isGlobalCtorTypeName(v.typeName)
        ))
      ))
    );
    if ((av.kind === D.V.OPAQUE && av.jsonDecoded && isJsonDisjFromNonJsonObj(bv)) ||
        (bv.kind === D.V.OPAQUE && bv.jsonDecoded && isJsonDisjFromNonJsonObj(av))) {
      return true;
    }
    if (av.kind === D.V.OPAQUE && av.jsonDecoded && av.jsonDepth &&
        bv.kind === D.V.OPAQUE && bv.jsonDecoded && bv.jsonDepth &&
        (av.jsonDepth.hi < bv.jsonDepth.lo || bv.jsonDepth.hi < av.jsonDepth.lo)) {
      const isDefJsonObj = (v) => !!(
        v.typeName === 'Object' || v.typeName === 'Array' ||
        (!v.typeName && !!(v.objectOrNull && v.notNull))
      );
      if (isDefJsonObj(av) || isDefJsonObj(bv)) return true;
    }
  }
  const isDefArray = (v) => !!(
    (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) && v.typeName === 'Array') ||
    (v.kind === D.V.OBJECT && cellOf(v) && cellOf(v).kind === 'Array')
  );
  if ((isDefArray(av) && bv.kind === D.V.OPAQUE && bv.notArray) ||
      (isDefArray(bv) && av.kind === D.V.OPAQUE && av.notArray)) {
    return true;
  }
  return false;
}

// ECMA-262 §10.1.8 / Annex B §B.2.2.1: when `obj[key]` has been narrowed to
// `refinedVal`, exclude `"__proto__"` (resp. `"constructor"`) from `keyReg`
// whenever every possible value of `ov["__proto__"]` (resp. `ov["constructor"]`)
// across every receiver variant `ov` of `obj` is strictly disjoint from every
// variant of `refinedVal`.
function refineKeyByExcludedSpecialRead(state, defs, objReg, keyReg, refinedVal, ctx) {
  if (!state || !state.heap || objReg == null || keyReg == null || !refinedVal || refinedVal.kind === D.V.BOTTOM) {
    return state;
  }
  const keyVal = D.getReg(state, keyReg);
  if (!keyVal || keyVal.kind === D.V.BOTTOM || keyVal.kind === D.V.CONCRETE || keyVal.kind === D.V.ONE_OF) {
    return state;
  }
  const alreadyNoProto = !!(keyVal.sanitizedFor && keyVal.sanitizedFor.has('!__proto__'));
  const alreadyNoCtor = !!(keyVal.sanitizedFor && keyVal.sanitizedFor.has('!constructor'));
  if (alreadyNoProto && alreadyNoCtor) return state;
  const objVal = D.getReg(state, objReg);
  if (!objVal || objVal.kind === D.V.BOTTOM) return state;
  const objVars = D.disjunctVariants(objVal);
  const refVars = D.disjunctVariants(refinedVal);
  if (objVars.length === 0 || refVars.length === 0) return state;
  let excludeProto = !alreadyNoProto;
  let excludeCtor = !alreadyNoCtor;
  if (ctx && ctx._tamperedMethodNames) {
    if (ctx._tamperedMethodNames.has('__proto__')) excludeProto = false;
    if (ctx._tamperedMethodNames.has('constructor')) excludeCtor = false;
  }
  if (!excludeProto && !excludeCtor) return state;
  const cwExcludesFact = (c, fact) => {
    const cw = D.cellMeta(c, 'computedWrite');
    if (!cw || cw.kind === D.V.BOTTOM) return true;
    const cwKey = D.cellMeta(c, 'computedWriteKey');
    const cwKeyVars = cwKey ? D.disjunctVariants(cwKey) : [];
    return cwKeyVars.length > 0 &&
      cwKeyVars.every(kv => kv && kv.sanitizedFor && kv.sanitizedFor.has(fact));
  };
  let protoInheritedOk = true;
  let ctorInheritedOk = true;
  const checkedProtos = new Set();
  const checkProtoCell = (protoId) => {
    if (checkedProtos.has(protoId)) return;
    checkedProtos.add(protoId);
    const pc = D.overlayGet(state.heap, protoId);
    if (!pc) return;
    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
        D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasDeletedProp')) {
      protoInheritedOk = false;
      ctorInheritedOk = false;
      return;
    }
    if (!cwExcludesFact(pc, '!__proto__')) protoInheritedOk = false;
    if (!cwExcludesFact(pc, '!constructor')) ctorInheritedOk = false;
    if ((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, '__proto__')) ||
        (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, '__proto__'))) {
      protoInheritedOk = false;
    }
    if ((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'constructor')) ||
        (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'constructor'))) {
      ctorInheritedOk = false;
    }
  };
  checkProtoCell('builtin:Object.prototype');
  if (!protoInheritedOk) excludeProto = false;
  if (!ctorInheritedOk) excludeCtor = false;
  if (!excludeProto && !excludeCtor) return state;
  const allDisjointFromRef = (cand) => {
    for (let ri = 0; ri < refVars.length; ri++) {
      if (!strictEqVariantsDisjoint(cand, refVars[ri], state, ctx)) return false;
    }
    return true;
  };
  const BUILTIN_OBJ_PROTO = D.objectRef('builtin:Object.prototype', 'Object', null);
  const BUILTIN_ARR_PROTO = D.objectRef('builtin:Array.prototype', 'Array', null);
  const BUILTIN_FN_PROTO = D.objectRef('builtin:Function.prototype', 'Function', null);
  const CTOR_OBJ = D.opaque([], 'GlobalObjectCtor', null);
  const CTOR_ARR = D.opaque([], 'GlobalArrayCtor', null);
  const CTOR_FN = D.opaque([], 'GlobalFunctionCtor', null);
  const JSON_ANY = Object.freeze(Object.assign({}, D.opaque([], null, null), { jsonDecoded: true }));
  const NULL_VAL = D.concrete(null, 'object', null);
  const jsonClean = !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated || ctx._opaqueJsonTreeMutated));
  for (let oi = 0; oi < objVars.length && (excludeProto || excludeCtor); oi++) {
    const ov = objVars[oi];
    if (!ov || ov.kind === D.V.BOTTOM) continue;
    if (ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
    if (ov.kind === D.V.OPAQUE && ov.jsonDecoded && !ov.domCell && jsonClean &&
        !(ov.typeNames && ov.typeNames.size > 1) &&
        (ov.typeName === 'Object' || ov.typeName === 'Array' || (!ov.typeName && ov.objectOrNull))) {
      if (excludeProto) {
        if (!allDisjointFromRef(JSON_ANY) || !allDisjointFromRef(BUILTIN_OBJ_PROTO)) {
          excludeProto = false;
        } else if (!ov.notArray) {
          checkProtoCell('builtin:Array.prototype');
          if (!protoInheritedOk || !allDisjointFromRef(BUILTIN_ARR_PROTO)) excludeProto = false;
        }
      }
      if (excludeCtor) {
        if (!allDisjointFromRef(JSON_ANY) || !allDisjointFromRef(CTOR_OBJ)) {
          excludeCtor = false;
        } else if (!ov.notArray) {
          checkProtoCell('builtin:Array.prototype');
          if (!ctorInheritedOk || !allDisjointFromRef(CTOR_ARR)) excludeCtor = false;
        }
      }
      continue;
    }
    if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
        Object.prototype.hasOwnProperty.call(D.DYN_IDX_STD_CTORS, ov.typeName)) {
      const gc = D.overlayGet(state.heap, 'dom:global:' + D.DYN_IDX_STD_CTORS[ov.typeName]);
      const gcBad = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
        D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasDeletedProp') || gc.protoUnknown ||
        D.cellProtos(gc).length > 0));
      if (gcBad) { excludeProto = false; excludeCtor = false; break; }
      checkProtoCell('builtin:Function.prototype');
      const gcOv = (k, fact) => !!(gc && (
        (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, k)) ||
        (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, k)) ||
        !cwExcludesFact(gc, fact)
      ));
      if (excludeProto && (!protoInheritedOk || gcOv('__proto__', '!__proto__') || !allDisjointFromRef(BUILTIN_FN_PROTO))) {
        excludeProto = false;
      }
      if (excludeCtor && (!ctorInheritedOk || gcOv('constructor', '!constructor') || !allDisjointFromRef(CTOR_FN))) {
        excludeCtor = false;
      }
      continue;
    }
    if (ov.kind !== D.V.OBJECT || !ov.objId) {
      excludeProto = false; excludeCtor = false; break;
    }
    if (ov.objId === 'builtin:Object.prototype') {
      if (excludeProto && !allDisjointFromRef(NULL_VAL)) excludeProto = false;
      if (excludeCtor && !allDisjointFromRef(CTOR_OBJ)) excludeCtor = false;
      continue;
    }
    if (ov.objId === 'builtin:Array.prototype') {
      checkProtoCell('builtin:Array.prototype');
      if (excludeProto && (!protoInheritedOk || !allDisjointFromRef(BUILTIN_OBJ_PROTO))) excludeProto = false;
      if (excludeCtor && (!ctorInheritedOk || !allDisjointFromRef(CTOR_ARR))) excludeCtor = false;
      continue;
    }
    if (ov.objId === 'builtin:Function.prototype') {
      checkProtoCell('builtin:Function.prototype');
      if (excludeProto && (!protoInheritedOk || !allDisjointFromRef(BUILTIN_OBJ_PROTO))) excludeProto = false;
      if (excludeCtor && (!ctorInheritedOk || !allDisjointFromRef(CTOR_FN))) excludeCtor = false;
      continue;
    }
    if (ov.objId.startsWith('builtin:')) {
      excludeProto = false; excludeCtor = false; break;
    }
    const cell = D.overlayGet(state.heap, ov.objId);
    if (!cell || cell.kind === 'Proxy' ||
        (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) {
      excludeProto = false; excludeCtor = false; break;
    }
    const isArr = cell.kind === 'Array';
    const protos = D.cellProtos(cell);
    const stdProtos = !cell.nullProto && !cell.protoUnknown &&
      !protos.some(p => p === null) &&
      (protos.length === 0 ||
        (isArr
          ? protos.every(p => p === 'builtin:Array.prototype' || p === 'builtin:Object.prototype')
          : protos.every(p => p === 'builtin:Object.prototype'))) &&
      !D.cellMeta(cell, 'opaqueSource') && (isArr || !D.cellMeta(cell, 'any'));
    if (!stdProtos) { excludeProto = false; excludeCtor = false; break; }
    if (isArr) checkProtoCell('builtin:Array.prototype');
    if (excludeProto) {
      const sh = (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, '__proto__')) ||
        (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, '__proto__'));
      const protoCandOk = isArr
        ? (allDisjointFromRef(BUILTIN_ARR_PROTO) && (protos.indexOf('builtin:Object.prototype') === -1 || allDisjointFromRef(BUILTIN_OBJ_PROTO)))
        : allDisjointFromRef(BUILTIN_OBJ_PROTO);
      if (!protoInheritedOk || sh || !cwExcludesFact(cell, '!__proto__') || !protoCandOk) {
        excludeProto = false;
      }
    }
    if (excludeCtor) {
      const sh = (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, 'constructor')) ||
        (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, 'constructor'));
      const ctorCandOk = isArr
        ? (allDisjointFromRef(CTOR_ARR) && (protos.indexOf('builtin:Object.prototype') === -1 || allDisjointFromRef(CTOR_OBJ)))
        : allDisjointFromRef(CTOR_OBJ);
      if (!ctorInheritedOk || sh || !cwExcludesFact(cell, '!constructor') || !ctorCandOk) {
        excludeCtor = false;
      }
    }
  }
  const facts = [];
  if (excludeProto) facts.push('!__proto__');
  if (excludeCtor) facts.push('!constructor');
  if (facts.length === 0) return state;
  return addGuardFacts(state, defs, keyReg, D.freezeSet(facts));
}

function extractStrictNumRange(v) {
  if (!v || v.kind === D.V.BOTTOM) return null;
  if (v.kind === D.V.CONCRETE) {
    if (typeof v.value !== 'number' || Number.isNaN(v.value)) return null;
    return { lo: v.value, hi: v.value, isInt: Number.isInteger(v.value) };
  }
  if (v.kind === D.V.INTERVAL) {
    if (typeof v.lo !== 'number' || typeof v.hi !== 'number') return null;
    return { lo: v.lo, hi: v.hi, isInt: v.isInt !== false };
  }
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    let lo = Infinity;
    let hi = -Infinity;
    let allInt = true;
    for (let i = 0; i < v.values.length; i++) {
      const x = v.values[i];
      if (typeof x !== 'number' || Number.isNaN(x)) return null;
      if (!Number.isInteger(x)) allInt = false;
      if (x < lo) lo = x;
      if (x > hi) hi = x;
    }
    return lo <= hi ? { lo, hi, isInt: allInt } : null;
  }
  return null;
}

function isArrayRegReadOnlyInBlocks(blocks, arrReg) {
  if (!blocks || arrReg == null) return false;
  for (const [, blk] of blocks) {
    if (!blk) continue;
    const insList = blk.instructions;
    if (insList) {
      for (let i = 0; i < insList.length; i++) {
        const ins = insList[i];
        if (!ins) continue;
        if (ins.op === OP.GET_PROP && ins.object === arrReg && ins.propName === 'length') continue;
        if (ins.op === OP.GET_INDEX && ins.object === arrReg && ins.key !== arrReg) continue;
        if (ins.object === arrReg || ins.callee === arrReg || ins.thisArg === arrReg ||
            ins.src === arrReg || ins.operand === arrReg || ins.left === arrReg ||
            ins.right === arrReg || ins.value === arrReg || ins.key === arrReg) {
          return false;
        }
        if (Array.isArray(ins.args) && ins.args.indexOf(arrReg) !== -1) return false;
        if (Array.isArray(ins.elements) && ins.elements.indexOf(arrReg) !== -1) return false;
        if (Array.isArray(ins.incoming)) {
          for (let j = 0; j < ins.incoming.length; j++) {
            if (ins.incoming[j] && ins.incoming[j].value === arrReg) return false;
          }
        }
        if (Array.isArray(ins.properties)) {
          for (let j = 0; j < ins.properties.length; j++) {
            const p = ins.properties[j];
            if (p && (p.value === arrReg || p.key === arrReg)) return false;
          }
        }
      }
    }
    const term = blk.terminator;
    if (term && (term.value === arrReg || term.arg === arrReg)) return false;
  }
  return true;
}

function isStrictDecrementOfPhi(state, defs, reg, phiDest) {
  const work = [reg];
  const seen = new Set();
  let sawDec = false;
  while (work.length > 0) {
    const cur = work.pop();
    if (cur == null || seen.has(cur)) continue;
    seen.add(cur);
    const d = defs.get(cur);
    if (!d) return false;
    if (d.op === OP.COPY) { work.push(d.src); continue; }
    if (d.op === OP.UN_OP && d.operator === '+') {
      const ov = D.getReg(state, d.operand);
      if (!extractStrictNumRange(ov)) return false;
      work.push(d.operand);
      continue;
    }
    if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
      let pushedAny = false;
      for (let i = 0; i < d.incoming.length; i++) {
        const iv = d.incoming[i].value;
        if (iv === cur) continue;
        const val = D.getReg(state, iv);
        // Skip provably dead or BigInt sibling branches when the loop counter is Number.
        if (!val || val.kind === D.V.BOTTOM) continue;
        if ((val.kind === D.V.CONCRETE && typeof val.value === 'bigint') ||
            (val.kind === D.V.OPAQUE && val.typeName === 'BigInt')) {
          continue;
        }
        work.push(iv);
        pushedAny = true;
      }
      if (!pushedAny) return false;
      continue;
    }
    if (d.op === OP.BIN_OP && d.operator === '-') {
      const rv = D.getReg(state, d.right);
      if (!rv || rv.kind !== D.V.CONCRETE || typeof rv.value !== 'number' ||
          !Number.isFinite(rv.value) || rv.value <= 0) {
        return false;
      }
      let lhs = d.left;
      const seenL = new Set();
      while (lhs != null && lhs !== phiDest && !seenL.has(lhs)) {
        seenL.add(lhs);
        const ld = defs.get(lhs);
        if (!ld) break;
        if (ld.op === OP.COPY) { lhs = ld.src; continue; }
        if (ld.op === OP.UN_OP && ld.operator === '+' && extractStrictNumRange(D.getReg(state, ld.operand))) {
          lhs = ld.operand;
          continue;
        }
        break;
      }
      if (lhs !== phiDest) return false;
      sawDec = true;
      continue;
    }
    return false;
  }
  return sawDec;
}

function valMentionsObjId(root, objId, sharedSeen) {
  if (!root || typeof root !== 'object') return false;
  const rk = root.kind;
  if (rk === D.V.OBJECT) return root.objId === objId;
  if (rk === D.V.CONCRETE || rk === D.V.INTERVAL || rk === D.V.STR_PATTERN ||
      rk === D.V.ONE_OF || rk === D.V.BOUND_METHOD || rk === D.V.KEY_LIST ||
      rk === D.V.BOTTOM || rk === D.V.TOP) {
    return false;
  }
  if (rk === D.V.OPAQUE && !root.boundCall && !root.resolutionValue && !root.rejectionValue) {
    return false;
  }
  if (sharedSeen && sharedSeen.has(root)) return false;
  const stk = [root];
  const seen = sharedSeen || new Set();
  while (stk.length > 0) {
    const cur = stk.pop();
    if (!cur || typeof cur !== 'object') continue;
    const ck = cur.kind;
    if (ck === D.V.OBJECT) {
      if (cur.objId === objId) return true;
      continue;
    }
    if (ck === D.V.CONCRETE || ck === D.V.INTERVAL || ck === D.V.STR_PATTERN ||
        ck === D.V.ONE_OF || ck === D.V.BOUND_METHOD || ck === D.V.KEY_LIST ||
        ck === D.V.BOTTOM || ck === D.V.TOP) {
      continue;
    }
    if (seen.has(cur)) continue;
    seen.add(cur);
    if (ck === D.V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
    } else if (ck === D.V.CLOSURE && Array.isArray(cur.captures)) {
      for (let i = 0; i < cur.captures.length; i++) {
        if (cur.captures[i] && cur.captures[i].value) stk.push(cur.captures[i].value);
      }
    }
    if (cur.boundCall) {
      if (cur.boundCall.target) stk.push(cur.boundCall.target);
      if (cur.boundCall.thisArg) stk.push(cur.boundCall.thisArg);
      if (Array.isArray(cur.boundCall.args)) {
        for (let i = 0; i < cur.boundCall.args.length; i++) stk.push(cur.boundCall.args[i]);
      }
    }
    if (cur.resolutionValue) stk.push(cur.resolutionValue);
    if (cur.rejectionValue) stk.push(cur.rejectionValue);
  }
  return false;
}

function isObjIdAliasedInState(state, objId, excludeReg) {
  if (!state || !objId) return true;
  const seen = new Set();
  if (state.regs) {
    for (const [rk, rv] of D.overlayEntries(state.regs)) {
      if (rk === excludeReg) continue;
      if (valMentionsObjId(rv, objId, seen)) return true;
    }
  }
  if (state.heap) {
    const rawHeap = D.overlayWithoutReadLog(state.heap);
    for (const [hk, hc] of D.overlayEntries(rawHeap)) {
      if (!hc || hk === objId) continue;
      let hit = false;
      if (hc.fields) {
        for (const fk in hc.fields) {
          if (valMentionsObjId(hc.fields[fk], objId, seen)) { hit = true; break; }
        }
      }
      if (!hit && hc.meta) {
        for (const mk in hc.meta) {
          if (valMentionsObjId(hc.meta[mk], objId, seen)) { hit = true; break; }
        }
      }
      if (!hit && hc.entries) {
        for (const ek in hc.entries) {
          if (valMentionsObjId(hc.entries[ek], objId, seen)) { hit = true; break; }
        }
      }
      if (!hit && hc.getters) {
        for (const gk in hc.getters) {
          if (valMentionsObjId(hc.getters[gk], objId, seen)) { hit = true; break; }
        }
      }
      if (!hit && hc.setters) {
        for (const sk in hc.setters) {
          if (valMentionsObjId(hc.setters[sk], objId, seen)) { hit = true; break; }
        }
      }
      if (!hit && hc.symbols) {
        for (const sy in hc.symbols) {
          if (valMentionsObjId(hc.symbols[sy], objId, seen)) { hit = true; break; }
        }
      }
      if (hit) {
        // Sound witness: logging only `hk` guarantees any summary cache hit
        // still observes this exact aliasing cell without poisoning `_fullScan`.
        D.overlayGet(state.heap, hk);
        return true;
      }
    }
    // Proving absence of aliases across the entire heap depends on every cell.
    if (state.heap._readLog !== undefined) state.heap._readLog._fullScan = true;
  }
  return false;
}

function isUnitOrZeroIncrementOfPhi(state, defs, reg, phiDest) {
  const work = [reg];
  const seen = new Set();
  let sawAny = false;
  while (work.length > 0) {
    const cur = work.pop();
    if (cur == null || seen.has(cur)) continue;
    seen.add(cur);
    if (cur === phiDest) { sawAny = true; continue; }
    const d = defs.get(cur);
    if (!d) return false;
    if (d.op === OP.COPY) { work.push(d.src); continue; }
    if (d.op === OP.UN_OP && d.operator === '+') {
      if (!extractStrictNumRange(D.getReg(state, d.operand))) return false;
      work.push(d.operand);
      continue;
    }
    if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
      let pushed = false;
      for (let i = 0; i < d.incoming.length; i++) {
        const iv = d.incoming[i].value;
        if (iv === cur) continue;
        const val = D.getReg(state, iv);
        if (!val || val.kind === D.V.BOTTOM) continue;
        if ((val.kind === D.V.CONCRETE && typeof val.value === 'bigint') ||
            (val.kind === D.V.OPAQUE && val.typeName === 'BigInt')) {
          continue;
        }
        work.push(iv);
        pushed = true;
      }
      if (!pushed) return false;
      continue;
    }
    if (d.op === OP.BIN_OP && d.operator === '+') {
      const rv = D.getReg(state, d.right);
      if (!rv || rv.kind !== D.V.CONCRETE || rv.value !== 1) return false;
      let lhs = d.left;
      const seenL = new Set();
      while (lhs != null && lhs !== phiDest && !seenL.has(lhs)) {
        seenL.add(lhs);
        const ld = defs.get(lhs);
        if (!ld) break;
        if (ld.op === OP.COPY) { lhs = ld.src; continue; }
        if (ld.op === OP.UN_OP && ld.operator === '+' && extractStrictNumRange(D.getReg(state, ld.operand))) {
          lhs = ld.operand;
          continue;
        }
        break;
      }
      if (lhs !== phiDest) return false;
      sawAny = true;
      continue;
    }
    return false;
  }
  return sawAny;
}

function withNumericBoundsFacet(val, facetName, objId) {
  if (!val || !objId) return val;
  if (val.kind !== D.V.CONCRETE && val.kind !== D.V.ONE_OF && val.kind !== D.V.INTERVAL) return val;
  const prev = val[facetName];
  if (prev && prev.has(objId)) return val;
  const nextSet = prev && prev.size > 0 ? D.freezeSet([...prev, objId]) : D.freezeSet([objId]);
  return Object.freeze(Object.assign({}, val, { [facetName]: nextSet }));
}

function analyzePairedUpCounters(state, defs, blocks, decPhi, initPred, backPred) {
  const empty = { boost: 0, counters: [] };
  if (!blocks || !decPhi) return empty;
  let hdrBlk = null;
  for (const [, blk] of blocks) {
    if (!blk || !blk.instructions) continue;
    for (let i = 0; i < blk.instructions.length; i++) {
      const ins = blk.instructions[i];
      if (ins.op !== OP.PHI) break;
      if (ins === decPhi) { hdrBlk = blk; break; }
    }
    if (hdrBlk) break;
  }
  if (!hdrBlk) return empty;
  let boost = 0;
  const counters = [];
  for (let i = 0; i < hdrBlk.instructions.length; i++) {
    const ins = hdrBlk.instructions[i];
    if (ins.op !== OP.PHI) break;
    if (ins === decPhi || !Array.isArray(ins.incoming) || ins.incoming.length !== 2) continue;
    let initReg = null;
    let backReg = null;
    for (let j = 0; j < 2; j++) {
      if (ins.incoming[j].pred === initPred) initReg = ins.incoming[j].value;
      else if (ins.incoming[j].pred === backPred) backReg = ins.incoming[j].value;
    }
    if (initReg == null || backReg == null) continue;
    const initVal = D.getReg(state, initReg);
    if (!initVal || initVal.kind !== D.V.CONCRETE || typeof initVal.value !== 'number' ||
        !Number.isInteger(initVal.value)) {
      continue;
    }
    if (!isUnitOrZeroIncrementOfPhi(state, defs, backReg, ins.dest)) continue;
    counters.push({ dest: ins.dest, initVal: initVal.value });
    const curRange = extractStrictNumRange(D.getReg(state, ins.dest));
    if (curRange && Number.isInteger(curRange.lo) && curRange.lo > initVal.value) {
      const b = curRange.lo - initVal.value;
      if (b > boost) boost = b;
    }
  }
  return { boost, counters };
}

function applyDenseArrayLenLowerBound(state, arrV, ac, effLo, nextLen) {
  const nf = Object.assign(Object.create(null), ac.fields);
  nf.length = nextLen;
  const nextCellObj = Object.assign({}, ac, { fields: Object.freeze(nf) });
  if (ac.maybeAbsentFields && ac.maybeAbsentFields.size > 0) {
    let removedAny = false;
    const keptMa = new Set();
    for (const mk of ac.maybeAbsentFields) {
      const ni = Number(mk);
      if (Number.isInteger(ni) && ni >= 0 && ni < effLo && String(ni) === mk) {
        removedAny = true;
      } else {
        keptMa.add(mk);
      }
    }
    if (removedAny) {
      if (keptMa.size > 0) nextCellObj.maybeAbsentFields = D.freezeSet(keptMa);
      else delete nextCellObj.maybeAbsentFields;
    }
  }
  return D.withHeap(state, D.overlaySet(state.heap, arrV.objId, Object.freeze(nextCellObj)));
}

function propagateNarrowedNumericTruthiness(state, defs, blocks, curBlockId, ctx, db, curReg, origVal, narrowedVal) {
  const origRange = extractStrictNumRange(origVal);
  const newRange = extractStrictNumRange(narrowedVal);
  if (!origRange || !newRange) return state;

  // 1. Propagate tighter numeric interval onto pre-branch `curReg ± k` siblings
  //    in `curBlockId` (e.g. `while (i--)` where `new_i = old_i - 1` was
  //    computed right before branching on `old_i`).
  const decUnitSiblings = [];
  if (blocks && curBlockId != null) {
    const blk = blocks.get(curBlockId);
    if (blk && blk.instructions) {
      for (let i = 0; i < blk.instructions.length; i++) {
        const ins = blk.instructions[i];
        if (!ins || ins.op !== OP.BIN_OP || (ins.operator !== '-' && ins.operator !== '+')) continue;
        if (ins.left !== curReg || ins.dest == null) continue;
        const rv = D.getReg(state, ins.right);
        if (!rv || rv.kind !== D.V.CONCRETE || typeof rv.value !== 'number' || !Number.isFinite(rv.value)) continue;
        const curDestVal = D.getReg(state, ins.dest);
        if (!curDestVal || curDestVal.kind === D.V.BOTTOM) continue;
        const k = rv.value;
        if (ins.operator === '-' && k === 1) decUnitSiblings.push(ins.dest);
        const nLo = ins.operator === '-' ? (newRange.lo - k) : (newRange.lo + k);
        const nHi = ins.operator === '-' ? (newRange.hi - k) : (newRange.hi + k);
        if (Number.isNaN(nLo) || Number.isNaN(nHi) || nLo > nHi) continue;
        const nInt = newRange.isInt && Number.isInteger(k);
        let cand = (nLo === nHi && Number.isFinite(nLo))
          ? D.concrete(nLo, 'number', curDestVal.provenance, curDestVal.labels)
          : D.interval(nLo, nHi, curDestVal.provenance, curDestVal.labels, nInt);
        if (curDestVal.assumptionIds && curDestVal.assumptionIds.length > 0) {
          cand = D.withAssumptionIds(cand, curDestVal.assumptionIds);
        }
        if (curDestVal.sanitizedFor && curDestVal.sanitizedFor.size > 0 && cand.labels && cand.labels.size > 0) {
          cand = D.withSanitizedFor(cand, curDestVal.sanitizedFor);
        }
        if (D.leq(cand, curDestVal, db) && !D.leq(curDestVal, cand, db)) {
          state = D.refineReg(state, ins.dest, cand);
          state = refineClosureCellIfRead(state, defs, ins.dest, cand);
        }
      }
    }
  }

  // 2. Propagate relational bounds (`inBoundsOf` / `inBoundsNextOf`) and
  //    positive lower bound (`>= effLo`) onto a dense non-shrunk Array's
  //    `.length` (handles `if (arr.length)` and `while (i--)` loops initialized
  //    from `i = arr.length`, including paired up-counters
  //    `for (a = -1, i = arr.length; i--; ) arr[++a]` where `i + (a - a0) <= arr.length`).
  if (!Number.isInteger(newRange.lo) || newRange.lo <= 0 || !state.heap) return state;
  const resolveEntryInvariantArrToken = (arrReg) => {
    if (arrReg == null || !ctx || !ctx._fnStack || !ctx._fnActStack ||
        ctx._fnStack.length === 0 || ctx._fnStack.length !== ctx._fnActStack.length) {
      return null;
    }
    let cur = arrReg;
    const seenC = new Set();
    while (cur != null && !seenC.has(cur)) {
      seenC.add(cur);
      const cd = defs.get(cur);
      if (cd && cd.op === OP.COPY && cd.src != null) { cur = cd.src; continue; }
      break;
    }
    const rootDef = defs.get(cur);
    let invariant = !rootDef || rootDef.op === OP.PARAM;
    if (!invariant && rootDef && rootDef.op !== OP.PHI && blocks instanceof Map && blocks.size > 0) {
      const entryBlk = blocks.values().next().value;
      const entryHasPred = !!(entryBlk && Array.isArray(entryBlk.preds) && entryBlk.preds.length > 0);
      if (entryBlk && !entryHasPred && Array.isArray(entryBlk.instructions)) {
        for (let ii = 0; ii < entryBlk.instructions.length; ii++) {
          if (entryBlk.instructions[ii] && entryBlk.instructions[ii].dest === cur) {
            invariant = true;
            break;
          }
        }
      }
    }
    if (!invariant) return null;
    const curFn = ctx._fnStack[ctx._fnStack.length - 1];
    const actId = ctx._fnActStack[ctx._fnActStack.length - 1];
    if (!curFn || actId == null) return null;
    return 'sreg:' + curFn.id + '#' + actId + ':' + cur;
  };
  let r = curReg;
  let decPhi = null;
  let decInitPred = null;
  let decBackPred = null;
  const seen = new Set();
  while (r != null && !seen.has(r)) {
    seen.add(r);
    const d = defs.get(r);
    if (!d) return state;
    if (d.op === OP.COPY) { r = d.src; continue; }
    if (d.op === OP.UN_OP && d.operator === '+') {
      const ov = D.getReg(state, d.operand);
      if (!extractStrictNumRange(ov)) return state;
      if (D.leq(narrowedVal, ov, db) && !D.leq(ov, narrowedVal, db)) {
        state = D.refineReg(state, d.operand, narrowedVal);
      }
      r = d.operand;
      continue;
    }
    if (d.op === OP.PHI && !decPhi && Array.isArray(d.incoming) && d.incoming.length === 2) {
      const v0 = d.incoming[0].value;
      const v1 = d.incoming[1].value;
      if (isStrictDecrementOfPhi(state, defs, v1, d.dest)) {
        decPhi = d;
        decInitPred = d.incoming[0].pred;
        decBackPred = d.incoming[1].pred;
        r = v0;
        continue;
      }
      if (isStrictDecrementOfPhi(state, defs, v0, d.dest)) {
        decPhi = d;
        decInitPred = d.incoming[1].pred;
        decBackPred = d.incoming[0].pred;
        r = v1;
        continue;
      }
      // Ternary `e = t ? t.length : 0` / `t == null ? 0 : t.length`:
      // since `newRange.lo >= 1`, any incoming constant `<= 0` is infeasible.
      const isNonPos = (regX) => {
        const vx = D.getReg(state, regX);
        const rx = extractStrictNumRange(vx);
        return !!(rx && Number.isFinite(rx.hi) && rx.hi <= 0);
      };
      if (isNonPos(v0)) { r = v1; continue; }
      if (isNonPos(v1)) { r = v0; continue; }
      return state;
    }
    if (d.op === OP.GET_PROP && d.propName === 'length' && d.object != null) {
      const arrReg = d.object;
      state = refineObjectKeysArgNonEmpty(state, defs, arrReg, blocks, db, ctx);
      const arrV = D.getReg(state, arrReg);
      if (!arrV || arrV.kind === D.V.BOTTOM) return state;
      const singleObj = arrV.kind === D.V.OBJECT && arrV.objId ? arrV : null;
      const singleCell = singleObj ? D.overlayGet(state.heap, singleObj.objId) : null;
      const curShrinkEp = (ctx && ctx._arrShrinkEpoch) || 0;
      const lenReadEp = (ctx && ctx._lenReadShrinkEpoch && d.dest != null) ? ctx._lenReadShrinkEpoch.get(d.dest) : undefined;
      const lenEpFresh = (typeof lenReadEp === 'number' && lenReadEp === curShrinkEp);
      const singleDenseNoHoles = !!(singleCell && singleCell.kind === 'Array' && !singleCell.isSummary &&
        singleCell.fields && singleCell.fields.length &&
        !D.cellMeta(singleCell, 'hasDeletedProp') && !D.cellMeta(singleCell, 'hasHoles'));
      const singleShrunk = !!(singleDenseNoHoles && D.cellMeta(singleCell, 'lengthShrunk'));
      const singleDenseNonSummary = singleDenseNoHoles && !singleShrunk;
      const singleDenseForBounds = singleDenseNonSummary || (singleDenseNoHoles && lenEpFresh);
      const summaryTok = !singleDenseForBounds ? resolveEntryInvariantArrToken(arrReg) : null;
      let summaryNeedsShrinkEpoch = false;
      const hasDenseArrayVar = singleDenseForBounds || (!!summaryTok && D.disjunctVariants(arrV).some((av) => {
        if (!av) return false;
        if (av.kind === D.V.OPAQUE && av.typeName === 'Array' && av.jsonDecoded && !av.domCell &&
            !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArraySparseMutated))) {
          return true;
        }
        if (av.kind !== D.V.OBJECT || !av.objId) return false;
        const acv = D.overlayGet(state.heap, av.objId);
        if (!(acv && acv.kind === 'Array' && acv.fields && acv.fields.length &&
            !D.cellMeta(acv, 'hasDeletedProp') && !D.cellMeta(acv, 'hasHoles'))) return false;
        if (D.cellMeta(acv, 'lengthShrunk')) {
          if (!lenEpFresh) return false;
          summaryNeedsShrinkEpoch = true;
        }
        return true;
      }));
      if (!hasDenseArrayVar) return state;
      const rawBoundsTok = singleDenseForBounds ? singleObj.objId : summaryTok;
      const boundsTok = (rawBoundsTok && (singleShrunk || summaryNeedsShrinkEpoch))
        ? (rawBoundsTok + '@se:' + curShrinkEp)
        : rawBoundsTok;
      const ac = singleDenseNonSummary ? singleCell : null;
      const escaped = !!(ac && ctx && ctx._escapedObjIds && ctx._escapedObjIds.has(singleObj.objId));
      if (!decPhi && ac) {
        if (!D.leq(origVal, ac.fields.length, db) || !D.leq(ac.fields.length, origVal, db)) return state;
      }
      const paired = decPhi
        ? analyzePairedUpCounters(state, defs, blocks, decPhi, decInitPred, decBackPred)
        : { boost: 0, counters: [] };
      if (decPhi && newRange.isInt && boundsTok) {
        for (let si = 0; si < decUnitSiblings.length; si++) {
          const sReg = decUnitSiblings[si];
          const sVal = D.getReg(state, sReg);
          const sr = extractStrictNumRange(sVal);
          if (sr && sr.isInt && sr.lo >= 0) {
            const stamped = withNumericBoundsFacet(sVal, 'inBoundsOf', boundsTok);
            if (stamped !== sVal) {
              state = D.refineReg(state, sReg, stamped);
              state = refineClosureCellIfRead(state, defs, sReg, stamped);
            }
          }
        }
        for (let ci = 0; ci < paired.counters.length; ci++) {
          const c = paired.counters[ci];
          if (c.initVal !== -1 && c.initVal !== 0) continue;
          const cv = D.getReg(state, c.dest);
          const cr = extractStrictNumRange(cv);
          if (cr && cr.isInt && cr.lo >= c.initVal) {
            const facetName = c.initVal === -1 ? 'inBoundsNextOf' : 'inBoundsOf';
            const stamped = withNumericBoundsFacet(cv, facetName, boundsTok);
            if (stamped !== cv) {
              state = D.refineReg(state, c.dest, stamped);
              state = refineClosureCellIfRead(state, defs, c.dest, stamped);
            }
          }
        }
      }
      if (!ac) return state;
      if (!ac.denseBounded && !D.cellMeta(ac, 'any')) return state;
      const effLo = newRange.lo + paired.boost;
      const curLenRange = extractStrictNumRange(ac.fields.length);
      if (!curLenRange || curLenRange.lo >= effLo || effLo > curLenRange.hi) return state;
      if (decPhi && !isArrayRegReadOnlyInBlocks(blocks, arrReg)) return state;
      if (escaped && isObjIdAliasedInState(state, singleObj.objId, arrReg)) return state;
      let nextLen = (effLo === curLenRange.hi && Number.isFinite(curLenRange.hi))
        ? D.concrete(effLo, 'number', ac.fields.length.provenance, ac.fields.length.labels)
        : D.interval(effLo, curLenRange.hi, ac.fields.length.provenance, ac.fields.length.labels, curLenRange.isInt);
      if (ac.fields.length.assumptionIds && ac.fields.length.assumptionIds.length > 0) {
        nextLen = D.withAssumptionIds(nextLen, ac.fields.length.assumptionIds);
      }
      return applyDenseArrayLenLowerBound(state, arrV, ac, effLo, nextLen);
    }
    return state;
  }
  return state;
}

function refineStep(state, condReg, defs, taken, db, fromBlock, blocks, curBlockId, ctx, sub, provenPhis) {
  let curReg = condReg;
  let curTaken = taken;
  // Narrow condition register by truthiness on `if (x)` / `if (!x)` so
  // `x && use(x)` strips falsy values on the taken branch and short-circuit
  // false edges (`a && b && c`) carry a provably-falsy value into the join PHI.
  const condVal = D.getReg(state, condReg);
  if (condVal) {
    const narrowed = narrowValByTruthiness(condVal, curTaken);
    if (narrowed !== condVal && !(sub && narrowed.kind === D.V.BOTTOM)) {
      state = D.refineReg(state, condReg, narrowed);
    }
  }
  const seen = new Set();
  while (curReg != null && !seen.has(curReg)) {
    seen.add(curReg);
    const d = defs.get(curReg);
    if (!d) break;
    if (d.op === OP.PHI) {
      if (fromBlock != null) {
        let inCurBlock = !blocks || curBlockId == null;
        if (!inCurBlock) {
          const cb = blocks.get(curBlockId);
          if (cb && cb.instructions) {
            for (let i = 0; i < cb.instructions.length; i++) {
              const ins = cb.instructions[i];
              if (ins === d) { inCurBlock = true; break; }
              if (ins.op !== OP.PHI) break;
            }
          }
        }
        if (inCurBlock) {
          let matched = null;
          for (const inc of d.incoming || []) {
            if (inc.pred === fromBlock) { matched = inc.value; break; }
          }
          if (matched != null) {
            if (blocks && curBlockId != null) {
              const pb = blocks.get(fromBlock);
              const pt = pb && pb.terminator;
              if (pt && pt.op === OP.BRANCH && pt.cond === matched &&
                  pt.trueTarget !== pt.falseTarget) {
                if ((pt.trueTarget === curBlockId && curTaken === false) ||
                    (pt.falseTarget === curBlockId && curTaken === true)) {
                  return D.refineReg(state, condReg, D.bottom());
                }
              }
              if (provenPhis) {
                provenPhis.push({ phiBlockId: curBlockId, predId: fromBlock, skipDest: d.dest });
              }
            }
            curReg = matched;
            curBlockId = fromBlock;
            fromBlock = null;
            continue;
          }
        }
      }
      // Short-circuit `lhs || rhs` and `lhs && rhs` lower to a 2-incoming PHI
      // in the join block where one predecessor branches on `lhs` directly to
      // that join block (trueTarget -> `||`, falseTarget -> `&&`) and the other
      // supplies `rhs`. Locate the PHI's own defining block (which may precede
      // `curBlockId` when the boolean result was stored in a local variable or
      // flowed through a nested short-circuit expression).
      if (blocks && Array.isArray(d.incoming) && d.incoming.length === 2) {
        let phiBlockId = null;
        if (curBlockId != null) {
          const cb = blocks.get(curBlockId);
          if (cb && cb.instructions) {
            for (let ii = 0; ii < cb.instructions.length; ii++) {
              const ins = cb.instructions[ii];
              if (ins === d) { phiBlockId = curBlockId; break; }
              if (ins.op !== OP.PHI) break;
            }
          }
        }
        if (phiBlockId == null) {
          for (const [bid, blk] of blocks) {
            if (!blk || !blk.instructions) continue;
            for (let ii = 0; ii < blk.instructions.length; ii++) {
              const ins = blk.instructions[ii];
              if (ins === d) { phiBlockId = bid; break; }
              if (ins.op !== OP.PHI) break;
            }
            if (phiBlockId != null) break;
          }
        }
        if (phiBlockId != null) {
          let stepped = false;
          for (let idx = 0; idx < 2; idx++) {
            const shortInc = d.incoming[idx];
            const rhsInc = d.incoming[1 - idx];
            const predBlock = blocks.get(shortInc.pred);
            if (!predBlock || !predBlock.terminator || predBlock.terminator.op !== OP.BRANCH) continue;
            const lhsReg = predBlock.terminator.cond;
            const shortVal = D.getReg(state, shortInc.value);
            const isOr = predBlock.terminator.trueTarget === phiBlockId &&
              (shortInc.value === lhsReg || (shortVal && shortVal.kind === D.V.CONCRETE && Boolean(shortVal.value) === true));
            const isAnd = predBlock.terminator.falseTarget === phiBlockId &&
              (shortInc.value === lhsReg || (shortVal && shortVal.kind === D.V.CONCRETE && Boolean(shortVal.value) === false));
            if (isOr) {
              // `a || b` true: either operand holds (join); false: both fail.
              // If `b` is provably truthy, `a || b` can never be falsy.
              const lhsVal = D.getReg(state, lhsReg);
              const rhsVal = D.getReg(state, rhsInc.value);
              const lhsTr = (lhsVal && lhsVal.kind !== D.V.BOTTOM) ? D.truthiness(lhsVal) : null;
              const rhsTr = (rhsVal && rhsVal.kind !== D.V.BOTTOM) ? D.truthiness(rhsVal) : null;
              if (!curTaken) {
                if (rhsTr === true || lhsTr === true) {
                  return D.refineReg(state, condReg, D.bottom());
                }
              } else {
                if (lhsTr === false && rhsTr === false) {
                  return D.refineReg(state, condReg, D.bottom());
                }
                if (lhsTr === false) {
                  if (provenPhis) provenPhis.push({ phiBlockId, predId: rhsInc.pred, skipDest: d.dest });
                  curReg = rhsInc.value;
                  curBlockId = rhsInc.pred;
                  fromBlock = null;
                  stepped = true;
                  break;
                }
                if (rhsTr === false) {
                  if (provenPhis) provenPhis.push({ phiBlockId, predId: shortInc.pred, skipDest: d.dest });
                  curReg = lhsReg;
                  curBlockId = shortInc.pred;
                  fromBlock = null;
                  stepped = true;
                  break;
                }
              }
              return refineSplit(curTaken ? 'join' : 'seq', state, curTaken,
                lhsReg, shortInc.pred, rhsInc.value, rhsInc.pred,
                curTaken ? null : { phiBlockId, predId: rhsInc.pred, skipDest: d.dest });
            }
            if (isAnd) {
              // `a && b` true: both hold; false: either fails (join).
              // If `b` is provably falsy, `a && b` can never be truthy.
              const lhsVal = D.getReg(state, lhsReg);
              const rhsVal = D.getReg(state, rhsInc.value);
              const lhsTr = (lhsVal && lhsVal.kind !== D.V.BOTTOM) ? D.truthiness(lhsVal) : null;
              const rhsTr = (rhsVal && rhsVal.kind !== D.V.BOTTOM) ? D.truthiness(rhsVal) : null;
              if (curTaken) {
                if (rhsTr === false || lhsTr === false) {
                  return D.refineReg(state, condReg, D.bottom());
                }
              } else {
                if (lhsTr === true && rhsTr === true) {
                  return D.refineReg(state, condReg, D.bottom());
                }
                if (lhsTr === true) {
                  if (provenPhis) provenPhis.push({ phiBlockId, predId: rhsInc.pred, skipDest: d.dest });
                  curReg = rhsInc.value;
                  curBlockId = rhsInc.pred;
                  fromBlock = null;
                  stepped = true;
                  break;
                }
                if (rhsTr === true) {
                  if (provenPhis) provenPhis.push({ phiBlockId, predId: shortInc.pred, skipDest: d.dest });
                  curReg = lhsReg;
                  curBlockId = shortInc.pred;
                  fromBlock = null;
                  stepped = true;
                  break;
                }
              }
              return refineSplit(curTaken ? 'seq' : 'join', state, curTaken,
                lhsReg, shortInc.pred, rhsInc.value, rhsInc.pred,
                curTaken ? { phiBlockId, predId: rhsInc.pred, skipDest: d.dest } : null);
            }
          }
          if (stepped) continue;
        }
      }
      return state;
    }
    if (d.op === OP.UN_OP && d.operator === '!') {
      curReg = d.operand;
      curTaken = !curTaken;
      continue;
    }
    break;
  }
  // Narrow unwrapped condition register by truthiness (e.g. `if (!cond)`
  // unwrapping `!` onto `Opaque('Boolean')`, `Interval`, or `Disjunct`).
  let curVal = D.getReg(state, curReg);
  const origCurVal = curVal;
  if (curReg !== condReg && curVal) {
    const narrowedCur = narrowValByTruthiness(curVal, curTaken);
    if (narrowedCur !== curVal && !(sub && narrowedCur.kind === D.V.BOTTOM)) {
      state = D.refineReg(state, curReg, narrowedCur);
      state = refineClosureCellIfRead(state, defs, curReg, narrowedCur);
      curVal = narrowedCur;
    }
  }
  // When a numeric register is narrowed by truthiness (e.g. `while (i--)`
  // narrowing `old_i` from `Interval(0, +Inf)` to `Interval(1, +Inf)`),
  // propagate the tighter numeric interval onto pre-branch `old_i ± k`
  // siblings in the defining block (so `syncSiblingPhis` narrows the post-
  // decrement register `new_i = old_i - 1` to `Interval(0, +Inf)` instead of
  // widening to `-Infinity`), and onto unescaped dense `Array.length` cells.
  if (curVal && curVal.kind !== D.V.BOTTOM && curVal !== origCurVal) {
    state = propagateNarrowedNumericTruthiness(state, defs, blocks, curBlockId, ctx, db, curReg, origCurVal, curVal);
  } else if (curReg === condReg && condVal && curVal && curVal.kind !== D.V.BOTTOM && curVal !== condVal) {
    state = propagateNarrowedNumericTruthiness(state, defs, blocks, curBlockId, ctx, db, curReg, condVal, curVal);
  } else if (curTaken && curVal && curVal.kind !== D.V.BOTTOM && extractStrictNumRange(curVal)) {
    state = propagateNarrowedNumericTruthiness(state, defs, blocks, curBlockId, ctx, db, curReg, origCurVal || curVal, curVal);
  }
  // Narrow DISJUNCT / ONE_OF condition register by branch truthiness
  // (e.g. `RegExp.exec` returning `Array | null`, or boolean flag `OneOf(false, true)`).
  if (curVal && curVal.kind === D.V.DISJUNCT && Array.isArray(curVal.variants)) {
    const kept = [];
    for (let i = 0; i < curVal.variants.length; i++) {
      const v = curVal.variants[i];
      const vt = D.truthiness(v);
      if (curTaken ? (vt !== false) : (vt !== true)) kept.push(v);
    }
    if (kept.length !== curVal.variants.length) {
      let narrowed = kept.length === 0 ? D.bottom() : kept[0];
      for (let i = 1; i < kept.length; i++) narrowed = D.join(narrowed, kept[i]);
      state = D.refineReg(state, curReg, narrowed);
      state = refineClosureCellIfRead(state, defs, curReg, narrowed);
    }
  } else if (curVal && curVal.kind === D.V.ONE_OF && Array.isArray(curVal.values)) {
    const kept = [];
    for (let i = 0; i < curVal.values.length; i++) {
      const v = curVal.values[i];
      const truthy = Boolean(v);
      if (curTaken ? truthy : !truthy) kept.push(v);
    }
    if (kept.length !== curVal.values.length) {
      let narrowed = kept.length === 0
        ? D.bottom()
        : (kept.length === 1
          ? D.concrete(kept[0], curVal.typeName, curVal.provenance, curVal.labels)
          : D.oneOf(kept, curVal.typeName, curVal.provenance, curVal.labels));
      if (narrowed.kind !== D.V.BOTTOM) {
        if (curVal.formula) narrowed = D.withFormula(narrowed, curVal.formula);
        if (curVal.assumptionIds && curVal.assumptionIds.length > 0) {
          narrowed = D.withAssumptionIds(narrowed, curVal.assumptionIds);
        }
        if (curVal.sanitizedFor && narrowed.labels && narrowed.labels.size > 0) {
          narrowed = D.withSanitizedFor(narrowed, curVal.sanitizedFor);
        }
      }
      state = D.refineReg(state, curReg, narrowed);
      state = refineClosureCellIfRead(state, defs, curReg, narrowed);
    }
  }
  const def = defs.get(curReg);
  if (!def) return state;

  function refineOwnFieldPresenceByTruthiness(curState, objVal, propName, branchTaken) {
    if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId || !curState.heap) return curState;
    if (typeof propName !== 'string') return curState;
    const cell = D.overlayGet(curState.heap, objVal.objId);
    if (!cell || !cell.fields || cell.isSummary || cell.isDomCell) return curState;
    if (cell.kind !== 'Array' && cell.kind !== 'Object' && cell.kind !== 'object') return curState;
    if (cell.proto !== undefined || cell.protos || cell.protoUnknown) return curState;
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) {
      return curState;
    }
    if (OBJECT_PROTO_KEY_SET.has(propName)) return curState;
    if (cell.kind === 'Array' && typeof Array.prototype[propName] !== 'undefined') return curState;
    const objProto = D.overlayGet(curState.heap, 'builtin:Object.prototype');
    if (objProto && objProto.fields && Object.prototype.hasOwnProperty.call(objProto.fields, propName)) return curState;
    if (cell.kind === 'Array') {
      const arrProto = D.overlayGet(curState.heap, 'builtin:Array.prototype');
      if (arrProto && arrProto.fields && Object.prototype.hasOwnProperty.call(arrProto.fields, propName)) return curState;
    }
    if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, propName)) return curState;
    if (!Object.prototype.hasOwnProperty.call(cell.fields, propName)) return curState;
    if (!cell.maybeAbsentFields || !cell.maybeAbsentFields.has(propName)) return curState;
    const fv = cell.fields[propName];
    if (branchTaken) {
      const narrowedFv = narrowValByTruthiness(fv, true);
      if (narrowedFv && narrowedFv.kind === D.V.BOTTOM) return curState;
      let nextCell = D.cellWithMap(cell, 'fields', propName, narrowedFv || fv);
      if (cell.kind === 'Array' && /^(?:0|[1-9]\d*)$/.test(propName)) {
        const idx = Number(propName);
        if (idx < 0xffffffff) {
          const lv = nextCell.fields.length;
          if (lv && lv.kind === D.V.ONE_OF && Array.isArray(lv.values)) {
            const keptLens = lv.values.filter(n => typeof n === 'number' && n > idx);
            if (keptLens.length > 0 && keptLens.length < lv.values.length) {
              const nextLen = keptLens.length === 1
                ? D.concrete(keptLens[0], 'number', lv.provenance)
                : D.oneOf(keptLens, 'number', lv.provenance);
              nextCell = D.cellWithMap(nextCell, 'fields', 'length', nextLen);
            }
          }
        }
      }
      return D.withHeap(curState, D.overlaySet(curState.heap, objVal.objId, nextCell));
    }
    if (D.truthiness(fv) === true) {
      const nextCell = D.cellDeleteMap(cell, 'fields', propName);
      return D.withHeap(curState, D.overlaySet(curState.heap, objVal.objId, nextCell));
    }
    return curState;
  }

  // --- Dictionary truthiness allowlist (`if (OK[k])`) and memoization
  //     exclusion (`if (!cache[k]) cache[k] = ...`): when `cache[k]` is falsy
  //     and `k` is a finite `OneOf`, drop any candidate key whose `cache[s]`
  //     is already definitely truthy so memoization writes don't overwrite
  //     existing exact cache entries. ---
  if (def.op === OP.GET_PROP && typeof def.propName === 'string') {
    state = refineOwnFieldPresenceByTruthiness(state, D.getReg(state, def.object), def.propName, curTaken);
  }
  if (def.op === OP.GET_INDEX && curTaken === true) {
    const objVal = D.getReg(state, def.object);
    const keyVal = D.getReg(state, def.key);
    if (keyVal && keyVal.kind === D.V.CONCRETE) {
      state = refineOwnFieldPresenceByTruthiness(state, objVal, String(keyVal.value), true);
    }
    const allowedKeys = extractExactConcreteObjectKeys(state, objVal, { truthyOnly: true, includeProto: true });
    if (allowedKeys !== null) {
      return refineByConcreteAllowlist(state, defs, def.key, allowedKeys, { coerceToString: true });
    }
    return state;
  }
  if (def.op === OP.GET_INDEX && curTaken === false) {
    const objVal = D.getReg(state, def.object);
    const keyVal = D.getReg(state, def.key);
    if (keyVal && keyVal.kind === D.V.CONCRETE) {
      state = refineOwnFieldPresenceByTruthiness(state, objVal, String(keyVal.value), false);
    }
    state = refineKeyNotInheritedSpecial(state, defs, def.object, def.key, ctx);
    if (objVal && objVal.kind === D.V.OBJECT && objVal.objId && state.heap &&
        keyVal && keyVal.kind === D.V.ONE_OF && Array.isArray(keyVal.values)) {
      const cell = D.overlayGet(state.heap, objVal.objId);
      if (cell && cell.fields && cell.kind !== 'Proxy' &&
          !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'widened') &&
          !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'computedWrite')) {
        const kept = [];
        for (let i = 0; i < keyVal.values.length; i++) {
          const kv = keyVal.values[i];
          const ks = String(kv);
          const isMaybeAbsent = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(ks));
          const hasGetter = !!(cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, ks));
          const fv = Object.prototype.hasOwnProperty.call(cell.fields, ks) ? cell.fields[ks] : undefined;
          if (!isMaybeAbsent && !hasGetter && fv !== undefined && D.truthiness(fv) === true) continue;
          kept.push(kv);
        }
        if (kept.length !== keyVal.values.length) {
          const narrowed = kept.length === 0
            ? D.bottom()
            : (kept.length === 1
              ? D.concrete(kept[0], keyVal.typeName, keyVal.provenance, keyVal.labels)
              : D.oneOf(kept, keyVal.typeName, keyVal.provenance, keyVal.labels));
          state = D.refineReg(state, def.key, narrowed);
          return refineClosureCellIfRead(state, defs, def.key, narrowed);
        }
      }
    }
    return state;
  }

  // --- Guards expressed as method calls -------------------------------
  //
  // Every refinement below first establishes WHAT is being called from
  // the abstract values — a concrete RegExp, a string receiver, an exact
  // Array / Set / Map heap cell — and that the callee is not a function
  // defined by the analysed program (a user object with a method that
  // merely shares the name proves nothing). Unknown receiver → no
  // refinement.
  if (def.op === OP.CALL && curTaken === true && !calleeIsUserFunction(state, def) &&
      !builtinMethodTampered(ctx, state, def)) {
    // 1. Regex validation (`re.test(s)` / `re.exec(s)` / `s.match(re)`):
    let reVal = null;
    let targetReg = null;
    if ((def.methodName === 'test' || def.methodName === 'exec') &&
        def.thisArg != null && def.args && def.args.length >= 1) {
      reVal = D.getReg(state, def.thisArg);
      targetReg = def.args[0];
    } else if (def.methodName === 'match' && def.thisArg != null && def.args && def.args.length >= 1 &&
               isStringReceiver(D.getReg(state, def.thisArg))) {
      reVal = D.getReg(state, def.args[0]);
      targetReg = def.thisArg;
    }
    if (reVal && targetReg != null && parsedRegexOf(reVal)) {
      const tDef = defs.get(targetReg);
      if (tDef && tDef.op === OP.GET_PROP && tDef.propName === 'protocol' &&
          isSafeUrlProtocolRegex(reVal)) {
        const uState = refineUrlObjectSafeProtocol(state, defs, tDef.object, null, false);
        if (uState !== state) return uState;
      }
      const guardFacts = sanitizesForAnchoredRegex(reVal);
      if (guardFacts && guardFacts.length > 0) {
        const next = addGuardFacts(state, defs, targetReg, guardFacts);
        if (next !== state) return next;
      }
    }
    // 2. Prefix check (`s.startsWith(prefix)`): the facts are whatever
    //    the URL-prefix automaton decides for a string beginning with
    //    `prefix` and continuing arbitrarily.
    if (def.methodName === 'startsWith' && def.thisArg != null && def.args && def.args.length >= 1) {
      const posArg = def.args.length >= 2 ? D.getReg(state, def.args[1]) : null;
      const posZero = !posArg ||
        (posArg.kind === D.V.CONCRETE && (posArg.value === 0 || posArg.value === undefined));
      if (posZero) {
        const prefVal = D.getReg(state, def.args[0]);
        if (prefVal && prefVal.kind === D.V.CONCRETE && typeof prefVal.value === 'string' &&
            (!prefVal.labels || prefVal.labels.size === 0) &&
            isStringReceiver(D.getReg(state, def.thisArg))) {
          const prefixFacts = TF.factsFromUrlPrefixStates(
            new Set([TF.urlRun('0', prefVal.value)]),
            TF.urlPrefixIsAscii(prefVal.value)
          );
          if (prefixFacts) {
            const next = addGuardFacts(state, defs, def.thisArg, prefixFacts);
            if (next !== state) return next;
          }
        }
      }
    }
    // 3. Object own-key allowlist (`Object.hasOwn(obj, k)`, `obj.hasOwnProperty(k)`,
    //    `Object.prototype.hasOwnProperty.call(obj, k)`):
    let hasOwnObjReg = null;
    let hasOwnKeyReg = null;
    let hasOwnIsDirectMethod = false;
    if (def.methodName === 'hasOwn' && def.thisArg != null && def.args && def.args.length >= 2) {
      const recvVal = D.getReg(state, def.thisArg);
      if (TDB.builtinNameOf(db, recvVal) === 'Object') {
        hasOwnObjReg = def.args[0];
        hasOwnKeyReg = def.args[1];
      }
    } else if (def.methodName === 'hasOwnProperty' && def.thisArg != null && def.args && def.args.length >= 1) {
      hasOwnObjReg = def.thisArg;
      hasOwnKeyReg = def.args[0];
      hasOwnIsDirectMethod = true;
    } else if (def.methodName === 'call' && def.thisArg != null && def.args && def.args.length >= 2) {
      const fnDef = defs.get(def.thisArg);
      const fnVal = D.getReg(state, def.thisArg);
      const isHasOwnBound = !!(fnVal && fnVal.kind === D.V.BOUND_METHOD &&
        fnVal.ownerType === 'Object' && fnVal.methodName === 'hasOwnProperty');
      const isHasOwnProp = !!(fnDef && fnDef.op === OP.GET_PROP && fnDef.propName === 'hasOwnProperty' &&
        !(fnVal && D.disjunctVariants(fnVal).some(v => v && v.kind === D.V.CLOSURE)));
      if ((isHasOwnBound || isHasOwnProp) && !builtinMethodTampered(ctx, state, def)) {
        hasOwnObjReg = def.args[0];
        hasOwnKeyReg = def.args[1];
      }
    } else if (def.callee != null && def.args && def.args.length >= 2) {
      const cVal = D.getReg(state, def.callee);
      const bc = cVal && cVal.boundCall;
      if (bc && bc.target && bc.target.kind === D.V.BOUND_METHOD &&
          bc.target.ownerType === 'Function' && bc.target.methodName === 'call' &&
          bc.thisArg && bc.thisArg.kind === D.V.BOUND_METHOD &&
          bc.thisArg.ownerType === 'Object' && bc.thisArg.methodName === 'hasOwnProperty' &&
          (!bc.args || bc.args.length === 0) && !builtinMethodTampered(ctx, state, def)) {
        hasOwnObjReg = def.args[0];
        hasOwnKeyReg = def.args[1];
      }
    }
    if (hasOwnObjReg != null && hasOwnKeyReg != null) {
      const hasOwnObjVal = D.getReg(state, hasOwnObjReg);
      let nextState = state;
      const hasOwnKeyVal = D.getReg(nextState, hasOwnKeyReg);
      // ECMA-262 §7.1.19: `ToPropertyKey(k)` is pure/deterministic only when `k`
      // is already a primitive (an object with a stateful `toString()` could
      // return an own key during `hasOwn` and `"__proto__"` on a subsequent read).
      const hasOwnKeyVariants = hasOwnKeyVal ? D.disjunctVariants(hasOwnKeyVal) : [];
      const hasOwnKeyIsPrim = hasOwnKeyVariants.length > 0 && hasOwnKeyVariants.every((kv) => {
        if (!kv || kv.kind === D.V.BOTTOM) return true;
        if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
        if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
        if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
        if (kv.kind === D.V.OPAQUE) {
          return kv.typeName === 'String' || kv.typeName === 'string' ||
            kv.typeName === 'Number' || kv.typeName === 'number' ||
            kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
            kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
            kv.typeName === 'BigInt' || kv.typeName === 'bigint';
        }
        return false;
      });
      if (hasOwnKeyIsPrim) {
        const ownKeys = extractExactConcreteObjectKeys(
          nextState, hasOwnObjVal, { includeProto: false }
        );
        if (ownKeys !== null) {
          nextState = refineByConcreteAllowlist(nextState, defs, hasOwnKeyReg, ownKeys, { coerceToString: true });
          const refinedKey = D.getReg(nextState, hasOwnKeyReg);
          if (refinedKey && refinedKey.kind === D.V.BOTTOM) return nextState;
        }
        // ECMA-262 §20.1.3.2 / §20.1.2.13: when genuine `hasOwnProperty` /
        // `Object.hasOwn` returns `true` for a primitive key on a non-Proxy
        // receiver, `k` is proven to be an own property of `obj` (`ownKeyOf`).
        if (hasOwnObjVal && hasOwnObjVal.kind !== D.V.BOTTOM &&
            !hasOwnIsDirectMethod && !(ctx && ctx._opaqueMetaMutated)) {
          const objVarsOwn = D.disjunctVariants(hasOwnObjVal);
          const noProxyObj = objVarsOwn.length > 0 && objVarsOwn.every((ov) => {
            if (!ov || ov.kind === D.V.BOTTOM) return true;
            if (ov.kind === D.V.OBJECT && ov.objId && nextState.heap) {
              const oc = D.overlayGet(nextState.heap, ov.objId);
              if (oc && oc.kind === 'Proxy') return false;
            }
            return true;
          });
          if (noProxyObj) {
            const ownTokens = [];
            if (objVarsOwn.length === 1 && objVarsOwn[0] && objVarsOwn[0].kind === D.V.OBJECT &&
                objVarsOwn[0].objId && nextState.heap) {
              const oc = D.overlayGet(nextState.heap, objVarsOwn[0].objId);
              if (!oc || !oc.isSummary) ownTokens.push(objVarsOwn[0].objId);
            }
            if (ctx && ctx._fnStack && ctx._fnActStack &&
                ctx._fnStack.length > 0 && ctx._fnStack.length === ctx._fnActStack.length) {
              let curFn = ctx._fnStack[ctx._fnStack.length - 1];
              let curReg = hasOwnObjReg;
              const seenCopy = new Set();
              while (curReg != null && defs && !seenCopy.has(curReg)) {
                seenCopy.add(curReg);
                const dd = defs.get(curReg);
                if (dd && dd.op === OP.COPY && dd.src != null) { curReg = dd.src; continue; }
                break;
              }
              const ld = defs && defs.get(curReg);
              if (ld && ld.op === OP.LOAD_CELL && ld.cell != null) {
                const cv = D.getReg(nextState, ld.cell);
                if (cv && cv.kind === D.V.OBJECT && cv.objId && nextState.heap) {
                  const cc = D.overlayGet(nextState.heap, cv.objId);
                  if (cc) {
                    if (!ctx._ownKeyCellUids) ctx._ownKeyCellUids = new WeakMap();
                    let uid = ctx._ownKeyCellUids.get(cc);
                    if (uid === undefined) {
                      uid = ++ctx._ownKeyCellUidSeq;
                      ctx._ownKeyCellUids.set(cc, uid);
                    }
                    ownTokens.push('cell:' + cv.objId + '#' + uid);
                  }
                }
              } else if (curReg != null && curFn) {
                const seenCap = new Set();
                while (curFn && curFn.captures && curFn.captures.length > 0 && !seenCap.has(curFn.id)) {
                  seenCap.add(curFn.id);
                  let matched = null;
                  for (let ci = 0; ci < curFn.captures.length; ci++) {
                    const cap = curFn.captures[ci];
                    if (cap && !cap.boxed && cap.innerReg === curReg && cap.definingFn && cap.outerReg) {
                      matched = cap;
                      break;
                    }
                  }
                  if (!matched) break;
                  curFn = matched.definingFn;
                  curReg = matched.outerReg;
                }
                if (curFn) {
                  let actId = null;
                  for (let si = ctx._fnStack.length - 1; si >= 0; si--) {
                    if (ctx._fnStack[si] && ctx._fnStack[si].id === curFn.id) {
                      actId = ctx._fnActStack[si];
                      break;
                    }
                  }
                  if (actId != null) ownTokens.push('reg:' + curFn.id + '#' + actId + ':' + curReg);
                }
              }
            }
            if (ownTokens.length > 0) {
              const curKey = D.getReg(nextState, hasOwnKeyReg);
              if (curKey && curKey.kind !== D.V.BOTTOM) {
                const addToksToVar = (v) => {
                  if (!v || v.kind === D.V.BOTTOM) return v;
                  const merged = v.ownKeyOf ? new Set(v.ownKeyOf) : new Set();
                  let added = false;
                  for (let ti = 0; ti < ownTokens.length; ti++) {
                    if (!merged.has(ownTokens[ti])) { merged.add(ownTokens[ti]); added = true; }
                  }
                  if (!added) return v;
                  return Object.freeze(Object.assign({}, v, { ownKeyOf: D.freezeSet(merged) }));
                };
                const nextKey = curKey.kind === D.V.DISJUNCT && Array.isArray(curKey.variants)
                  ? D.disjunct(curKey.variants.map(addToksToVar), curKey.loc)
                  : addToksToVar(curKey);
                if (nextKey !== curKey) {
                  nextState = D.refineReg(nextState, hasOwnKeyReg, nextKey);
                }
              }
            }
          }
        }
      }
      if (hasOwnKeyIsPrim && hasOwnObjVal && nextState.heap) {
        const objVars = D.disjunctVariants(hasOwnObjVal);
        if (objVars.length > 0) {
          const absentMask = SPECIAL_KEY_NAMES.map(() => true);
          let allPlain = true;
          for (let oi = 0; oi < objVars.length && allPlain; oi++) {
            const ov = objVars[oi];
            if (!ov || ov.kind === D.V.BOTTOM) continue;
            // ECMA-262 §20.1.3.2 + §7.1.18 (ToObject) + §10.4.3 (StringGetOwnProperty):
            // null/undefined throw TypeError; Number/Boolean/Symbol/BigInt wrappers
            // have zero own properties; String wrappers only have own "length" and
            // integer indices — none can ever have own __proto__/constructor/prototype.
            if (ov.kind === D.V.CONCRETE && (ov.value === null || (typeof ov.value !== 'object' && typeof ov.value !== 'function'))) continue;
            if (ov.kind === D.V.ONE_OF && Array.isArray(ov.values) &&
                ov.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
            if (ov.kind === D.V.INTERVAL || ov.kind === D.V.STR_PATTERN) continue;
            if (ov.kind === D.V.OPAQUE && (
                ov.typeName === 'String' || ov.typeName === 'string' ||
                ov.typeName === 'Number' || ov.typeName === 'number' ||
                ov.typeName === 'Boolean' || ov.typeName === 'boolean' ||
                ov.typeName === 'Symbol' || ov.typeName === 'symbol' ||
                ov.typeName === 'BigInt' || ov.typeName === 'bigint')) continue;
            if (ov.kind !== D.V.OBJECT || !ov.objId || ov.objId.startsWith('builtin:')) {
              allPlain = false;
              break;
            }
            const hc = D.overlayGet(nextState.heap, ov.objId);
            if (!hc || (hc.kind !== 'Object' && hc.kind !== 'object' && hc.kind !== 'Array') ||
                D.cellMeta(hc, 'opaqueSource') || (hc.kind !== 'Array' && D.cellMeta(hc, 'any'))) {
              allPlain = false;
              break;
            }
            const hasCw = !!D.cellMeta(hc, 'computedWrite');
            const cwKey = hasCw ? D.cellMeta(hc, 'computedWriteKey') : null;
            const cwKeyVars = cwKey ? D.disjunctVariants(cwKey) : [];
            // ECMA-262 §10.1.9.1 + Annex B §B.2.2.1.2: a normal computed [[Set]]
            // (`e[k] = v`) on an object whose [[Prototype]] chain always reaches
            // an intact `Object.prototype.__proto__` accessor invokes the setter
            // rather than creating an own `"__proto__"` data property. Only
            // `Object.defineProperty` / computed object-literal / `fromEntries`
            // (`definedOwnProto`), null-prototype chains, or a mutated
            // `Object.prototype.__proto__` can introduce an own `"__proto__"`.
            let canHaveOwnProtoViaCw = false;
            if (hasCw) {
              const opCell = D.overlayGet(nextState.heap, 'builtin:Object.prototype');
              if (hc.nullProto || hc.protoUnknown || D.cellMeta(hc, 'definedOwnProto') ||
                  (opCell && ((opCell.fields && Object.prototype.hasOwnProperty.call(opCell.fields, '__proto__')) ||
                    D.cellMeta(opCell, 'hasDeletedProp') ||
                    (D.cellMeta(opCell, 'computedWrite') &&
                      !D.keyValueExcludesProp(D.cellMeta(opCell, 'computedWriteKey'), '__proto__', '!__proto__')) ||
                    D.cellMeta(opCell, 'opaqueSource')))) {
                canHaveOwnProtoViaCw = true;
              } else {
                const pSeen = new Set([ov.objId]);
                const pQueue = D.cellProtos(hc).slice();
                for (let qi = 0; qi < pQueue.length && !canHaveOwnProtoViaCw; qi++) {
                  const pid = pQueue[qi];
                  if (pid === null) { canHaveOwnProtoViaCw = true; break; }
                  if (pid === 'builtin:Object.prototype' || pSeen.has(pid)) continue;
                  pSeen.add(pid);
                  const pc = D.overlayGet(nextState.heap, pid);
                  if (!pc || pc.nullProto || pc.protoUnknown ||
                      (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, '__proto__')) ||
                      D.cellMeta(pc, 'definedOwnProto') || D.cellMeta(pc, 'opaqueSource')) {
                    canHaveOwnProtoViaCw = true;
                    break;
                  }
                  const nps = D.cellProtos(pc);
                  for (let ni = 0; ni < nps.length; ni++) pQueue.push(nps[ni]);
                }
              }
            }
            for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
              if (!absentMask[i]) continue;
              const sk = SPECIAL_KEY_NAMES[i];
              if ((hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, sk)) ||
                  (hc.getters && Object.prototype.hasOwnProperty.call(hc.getters, sk))) {
                absentMask[i] = false;
                continue;
              }
              if (hasCw) {
                if (sk === '__proto__' && !canHaveOwnProtoViaCw) continue;
                const fact = '!' + sk;
                const excluded = D.keyValueExcludesProp(cwKey, sk, fact);
                if (!excluded) absentMask[i] = false;
              }
            }
          }
          if (allPlain) {
            const ownAbsent = [];
            for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
              if (absentMask[i]) ownAbsent.push('!' + SPECIAL_KEY_NAMES[i]);
            }
            if (ownAbsent.length > 0) {
              nextState = addGuardFacts(nextState, defs, hasOwnKeyReg, D.freezeSet(ownAbsent));
            }
          }
        }
      }
      // ECMA-262 §20.1.3.2: when `hasOwn(obj, k)` is true on ordinary plain
      // object(s) and `k` is a primitive key, `obj[k]` resolves strictly to an
      // OWN property of `obj` (never inherited `Object.prototype.__proto__` or
      // `constructor`).
      const curKeyForOwn = D.getReg(nextState, hasOwnKeyReg);
      const ownVal = D.collectOwnObjectValues(nextState, hasOwnObjVal, db, ctx, curKeyForOwn);
      if (ownVal) {
        if (ownVal.kind === D.V.BOTTOM) {
          return D.refineReg(nextState, hasOwnKeyReg, D.bottom());
        }
        const meta = D.dynIdxKeyAndMeta(
          ctx, nextState, hasOwnObjVal, curKeyForOwn,
          resolveDynRef(nextState, defs, hasOwnObjReg),
          resolveDynRef(nextState, defs, hasOwnKeyReg),
          false, null
        );
        if (meta) {
          nextState = D.setDynIdx(nextState, meta.dynKey, {
            val: ownVal,
            objIds: meta.objIds,
            coveredObjIds: meta.coveredObjIds,
            partial: meta.partial,
            regs: meta.regs,
            cells: meta.cells,
          });
        }
      }
      // Record confirmed own-property presence for concrete primitive keys so
      // subsequent `Object.prototype.propertyIsEnumerable` / `hasOwnProperty`
      // checks on the same receiver stay path-correlated (invalidated on any
      // heap cell mutation via `objIds` or opaque mutation via `refMarker`).
      const curOwnKeyVal = D.getReg(nextState, hasOwnKeyReg);
      if (curOwnKeyVal && curOwnKeyVal.kind === D.V.CONCRETE &&
          curOwnKeyVal.value != null && typeof curOwnKeyVal.value !== 'object' &&
          typeof curOwnKeyVal.value !== 'function') {
        const ownObjRef = resolveDynRef(nextState, defs, hasOwnObjReg);
        if (ownObjRef && ownObjRef.key && hasOwnObjVal) {
          const ksOwn = String(curOwnKeyVal.value);
          const watchedOids = [];
          let hasNonObj = false;
          const ovs = D.disjunctVariants(hasOwnObjVal);
          for (let oi = 0; oi < ovs.length; oi++) {
            const ov = ovs[oi];
            if (!ov || ov.kind === D.V.BOTTOM) continue;
            if (ov.kind === D.V.OBJECT && ov.objId) {
              if (watchedOids.indexOf(ov.objId) === -1) watchedOids.push(ov.objId);
            } else {
              hasNonObj = true;
            }
          }
          let refMarker = null;
          if (hasNonObj && ctx) {
            refMarker = Object.freeze({});
            GEN.noteRefinement(ctx, hasOwnObjVal, refMarker);
          }
          const watchedRegs = [hasOwnObjReg];
          if (ownObjRef.reg != null && watchedRegs.indexOf(ownObjRef.reg) === -1) watchedRegs.push(ownObjRef.reg);
          nextState = D.setDynIdx(nextState, 'own:' + ownObjRef.key + '\0lit:' + ksOwn, {
            val: D.concrete(true, 'boolean', null),
            objIds: watchedOids,
            coveredObjIds: [],
            partial: true,
            regs: watchedRegs,
            cells: ownObjRef.cellId ? [ownObjRef.cellId] : [],
            refMarker,
          });
        }
      }
      if (nextState !== state) return nextState;
    }
    // 4. Collection membership allowlist (`arr.includes(x)` / `set.has(x)` / `map.has(x)`):
    if ((def.methodName === 'includes' || def.methodName === 'has') &&
        def.thisArg != null && def.args && def.args.length >= 1) {
      const recvVal = D.getReg(state, def.thisArg);
      const allowed = extractExactConcreteCollectionValues(state, recvVal, def.methodName);
      if (allowed !== null) {
        return refineByConcreteAllowlist(state, defs, def.args[0], allowed);
      }
    }
  }
  // Array.isArray(x) / detached `var m = Array.isArray; m(x)` narrowing (ECMA-262 §23.1.2.2):
  if (def.op === OP.CALL && def.args && def.args.length >= 1 &&
      !calleeIsUserFunction(state, def) && !builtinMethodTampered(ctx, state, def)) {
    let isArrayCall = false;
    if (def.methodName === 'isArray' && def.thisArg != null) {
      const recvVal = D.getReg(state, def.thisArg);
      if (recvVal && recvVal.typeName === 'GlobalArrayCtor') isArrayCall = true;
    } else if (def.callee != null) {
      const calleeVal = D.getReg(state, def.callee);
      if (calleeVal && calleeVal.kind === D.V.BOUND_METHOD &&
          calleeVal.methodName === 'isArray' &&
          (calleeVal.ownerType === 'GlobalArrayCtor' || calleeVal.ownerType === 'Array' ||
           calleeVal.namespaceName === 'Array')) {
        isArrayCall = true;
      }
    }
    if (isArrayCall) {
      const targetReg = def.args[0];
      const targetVal = D.getReg(state, targetReg);
      const narrowOpaqueArray = (vv) => {
        if (!vv || vv.kind !== D.V.OPAQUE || vv.domCell) return vv;
        if (curTaken) {
          if (vv.notArray) return D.bottom();
          if (vv.typeNames && vv.typeNames.size > 0) {
            if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return D.bottom();
          } else if (vv.typeName && vv.typeName !== 'Object' && vv.typeName !== 'Array') {
            return vv;
          }
          const copy = Object.assign({}, vv, { typeName: 'Array' });
          if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
          if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
          if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
          if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
          return Object.freeze(copy);
        }
        if (vv.typeNames && vv.typeNames.size > 0) {
          if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return vv;
          const kept = [];
          for (const tn of vv.typeNames) {
            if (tn !== 'Array') kept.push(tn);
          }
          if (kept.length === 0) return D.bottom();
          const copy = Object.assign({}, vv, { typeName: kept[0] });
          delete copy.typeNames;
          if (kept.indexOf('Object') !== -1) copy.notArray = true;
          const base = Object.freeze(copy);
          return kept.length === 1 ? base : D.withTypeNames(base, kept);
        }
        if ((!vv.typeName || vv.typeName === 'Object') && !vv.notArray) {
          return Object.freeze(Object.assign({}, vv, { notArray: true }));
        }
        return vv;
      };
      if (targetVal && targetVal.kind === D.V.DISJUNCT && Array.isArray(targetVal.variants)) {
        const kept = [];
        let changed = false;
        for (let i = 0; i < targetVal.variants.length; i++) {
          const vv = targetVal.variants[i];
          if (curTaken ? !isDefiniteNonArray(state, vv) : !isDefiniteArray(state, vv)) {
            const nv = narrowOpaqueArray(vv);
            if (nv !== vv) changed = true;
            if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
          } else {
            changed = true;
          }
        }
        if (changed) {
          const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
          state = D.refineReg(state, targetReg, narrowed);
          return refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      } else if (targetVal && targetVal.kind === D.V.OPAQUE && !targetVal.domCell) {
        const narrowed = narrowOpaqueArray(targetVal);
        if (narrowed !== targetVal) {
          state = D.refineReg(state, targetReg, narrowed);
          return refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      }
    }
  }
  // Negated collection membership (`!set.has(x)`, `!arr.includes(x)`, `!map.has(x)`),
  // negated own-property checks (`!Object.hasOwn(obj, 'k')`, `!obj.hasOwnProperty('k')`,
  // `!Object.prototype.hasOwnProperty.call(obj, 'k')`), and failed stateless `re.test(x)`:
  // Helper: collect keys that are DEFINITELY own properties on EVERY variant of
  // `objVal` (e.g. intact `Object.prototype` properties or non-absent own fields
  // of a concrete plain/Array heap cell), and exclude them from primitive `keyReg`.
  const excludeDefiniteOwnKeys = (curState, objVal, keyReg, includeInheritedObjectProto) => {
    if (!objVal || objVal.kind === D.V.BOTTOM || !curState.heap) return curState;
    const keyVal = D.getReg(curState, keyReg);
    if (!keyVal || keyVal.kind === D.V.BOTTOM) return curState;
    const keyVars = D.disjunctVariants(keyVal);
    const keyIsPrim = keyVars.length > 0 && keyVars.every((kv) => {
      if (!kv || kv.kind === D.V.BOTTOM) return true;
      if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
      if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
      if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
      if (kv.kind === D.V.OPAQUE) {
        return kv.typeName === 'String' || kv.typeName === 'string' ||
          kv.typeName === 'Number' || kv.typeName === 'number' ||
          kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
          kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
          kv.typeName === 'BigInt' || kv.typeName === 'bigint';
      }
      return false;
    });
    if (!keyIsPrim) return curState;
    const intactObjProtoKeys = () => {
      const opCell = D.overlayGet(curState.heap, 'builtin:Object.prototype');
      if (opCell && D.cellMeta(opCell, 'hasDeletedProp')) return null;
      const ks = new Set();
      for (let i = 0; i < D.OBJECT_PROTO_KEYS.length; i++) {
        const k = D.OBJECT_PROTO_KEYS[i];
        if (opCell && opCell.deleted && opCell.deleted.has(k)) continue;
        ks.add(k);
      }
      return ks;
    };
    const objVars = D.disjunctVariants(objVal);
    let commonKeys = null;
    for (let oi = 0; oi < objVars.length; oi++) {
      const ov = objVars[oi];
      if (!ov || ov.kind === D.V.BOTTOM) continue;
      let vKeys = null;
      if (ov.kind === D.V.OBJECT && ov.objId === 'builtin:Object.prototype') {
        vKeys = intactObjProtoKeys();
      } else if (ov.kind === D.V.OBJECT && ov.objId && !ov.objId.startsWith('builtin:')) {
        const hc = D.overlayGet(curState.heap, ov.objId);
        if (hc && !hc.isSummary && (hc.kind === 'Object' || hc.kind === 'object' || hc.kind === 'Array') &&
            !D.cellMeta(hc, 'hasDeletedProp')) {
          vKeys = new Set();
          if (hc.fields) {
            for (const fk in hc.fields) {
              if (!hc.maybeAbsentFields || !hc.maybeAbsentFields.has(fk)) vKeys.add(fk);
            }
          }
          if (hc.getters) for (const gk in hc.getters) vKeys.add(gk);
          if (hc.setters) for (const sk in hc.setters) vKeys.add(sk);
          if (includeInheritedObjectProto && !hc.nullProto && !hc.protoUnknown && D.cellProtos(hc).length === 0) {
            const opKs = intactObjProtoKeys();
            if (opKs) for (const pk of opKs) vKeys.add(pk);
          }
        }
      }
      if (!vKeys || vKeys.size === 0) return curState;
      if (commonKeys === null) {
        commonKeys = vKeys;
      } else {
        for (const ck of commonKeys) {
          if (!vKeys.has(ck)) commonKeys.delete(ck);
        }
        if (commonKeys.size === 0) return curState;
      }
    }
    if (!commonKeys || commonKeys.size === 0) return curState;
    const filterAtom = (vv) => {
      if (!vv || vv.kind === D.V.BOTTOM) return vv;
      if (vv.kind === D.V.CONCRETE) {
        return commonKeys.has(String(vv.value)) ? D.bottom() : vv;
      }
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
        const kept = vv.values.filter(x => !commonKeys.has(String(x)));
        if (kept.length === 0) return D.bottom();
        if (kept.length === vv.values.length) return vv;
        if (kept.length === 1) return D.concrete(kept[0], typeof kept[0], vv.provenance, vv.labels, vv.assumptionIds);
        return D.oneOf(kept, vv.typeName, vv.provenance, vv.labels);
      }
      return vv;
    };
    let nextState = curState;
    const narrowedKey = keyVal.kind === D.V.DISJUNCT
      ? (() => {
          const kept = [];
          let ch = false;
          for (let i = 0; i < keyVal.variants.length; i++) {
            const nv = filterAtom(keyVal.variants[i]);
            if (nv !== keyVal.variants[i]) ch = true;
            if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
          }
          if (!ch) return keyVal;
          if (kept.length === 0) return D.bottom();
          return kept.length === 1 ? kept[0] : D.disjunct(kept, keyVal.provenance);
        })()
      : filterAtom(keyVal);
    if (narrowedKey !== keyVal) {
      nextState = D.refineReg(nextState, keyReg, narrowedKey);
      if (narrowedKey.kind === D.V.BOTTOM) return nextState;
    }
    const specialExcl = [];
    for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
      if (commonKeys.has(SPECIAL_KEY_NAMES[i])) specialExcl.push('!' + SPECIAL_KEY_NAMES[i]);
    }
    if (specialExcl.length > 0) {
      nextState = addGuardFacts(nextState, defs, keyReg, D.freezeSet(specialExcl));
    }
    return nextState;
  };

  if (def.op === OP.CALL && curTaken === false && !calleeIsUserFunction(state, def) &&
      !builtinMethodTampered(ctx, state, def) &&
      def.args && def.args.length >= 1) {
    let negHasOwnObjReg = null;
    let negHasOwnKeyReg = null;
    if (def.methodName === 'hasOwn' && def.thisArg != null && def.args.length >= 2) {
      const recvVal = D.getReg(state, def.thisArg);
      if (TDB.builtinNameOf(db, recvVal) === 'Object') {
        negHasOwnObjReg = def.args[0];
        negHasOwnKeyReg = def.args[1];
      }
    } else if (def.methodName === 'hasOwnProperty' && def.thisArg != null && def.args.length >= 1) {
      negHasOwnObjReg = def.thisArg;
      negHasOwnKeyReg = def.args[0];
    } else if (def.methodName === 'call' && def.thisArg != null && def.args.length >= 2) {
      const fnDef = defs.get(def.thisArg);
      const fnVal = D.getReg(state, def.thisArg);
      const isHasOwnBound = !!(fnVal && fnVal.kind === D.V.BOUND_METHOD &&
        fnVal.ownerType === 'Object' && fnVal.methodName === 'hasOwnProperty');
      const isHasOwnProp = !!(fnDef && fnDef.op === OP.GET_PROP && fnDef.propName === 'hasOwnProperty' &&
        !(fnVal && D.disjunctVariants(fnVal).some(v => v && v.kind === D.V.CLOSURE)));
      if (isHasOwnBound || isHasOwnProp) {
        negHasOwnObjReg = def.args[0];
        negHasOwnKeyReg = def.args[1];
      }
    } else if (def.callee != null && def.args.length >= 2) {
      const cVal = D.getReg(state, def.callee);
      const bc = cVal && cVal.boundCall;
      if (bc && bc.target && bc.target.kind === D.V.BOUND_METHOD &&
          bc.target.ownerType === 'Function' && bc.target.methodName === 'call' &&
          bc.thisArg && bc.thisArg.kind === D.V.BOUND_METHOD &&
          bc.thisArg.ownerType === 'Object' && bc.thisArg.methodName === 'hasOwnProperty' &&
          (!bc.args || bc.args.length === 0)) {
        negHasOwnObjReg = def.args[0];
        negHasOwnKeyReg = def.args[1];
      }
    }
    if (negHasOwnObjReg != null && negHasOwnKeyReg != null && state.heap) {
      const negObjVal = D.getReg(state, negHasOwnObjReg);
      const refinedNegState = excludeDefiniteOwnKeys(state, negObjVal, negHasOwnKeyReg, false);
      if (refinedNegState !== state) {
        state = refinedNegState;
        const rk = D.getReg(state, negHasOwnKeyReg);
        if (rk && rk.kind === D.V.BOTTOM) return state;
      }
      const negKeyVal = D.getReg(state, negHasOwnKeyReg);
      let negKeyStr = null;
      if (negKeyVal && negKeyVal.kind === D.V.CONCRETE &&
          (typeof negKeyVal.value === 'string' || typeof negKeyVal.value === 'number')) {
        negKeyStr = String(negKeyVal.value);
      }
      if (negKeyStr !== null && negObjVal && negObjVal.kind === D.V.OBJECT &&
          negObjVal.objId && !negObjVal.objId.startsWith('builtin:')) {
        const hc = D.overlayGet(state.heap, negObjVal.objId);
        if (hc && !hc.isSummary && (hc.kind === 'Object' || hc.kind === 'object' || hc.kind === 'Array')) {
          const hasDefOwn = !!(
            (hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, negKeyStr) &&
              !(hc.maybeAbsentFields && hc.maybeAbsentFields.has(negKeyStr))) ||
            (hc.getters && Object.prototype.hasOwnProperty.call(hc.getters, negKeyStr)) ||
            (hc.setters && Object.prototype.hasOwnProperty.call(hc.setters, negKeyStr))
          );
          if (hasDefOwn) {
            return D.refineReg(state, negHasOwnObjReg, D.bottom());
          }
          let nextCell = hc;
          if (nextCell.fields && Object.prototype.hasOwnProperty.call(nextCell.fields, negKeyStr)) {
            nextCell = D.cellDeleteMap(nextCell, 'fields', negKeyStr);
          }
          const nextAo = nextCell.absentOwn ? new Set(nextCell.absentOwn) : new Set();
          if (!nextAo.has(negKeyStr)) {
            nextAo.add(negKeyStr);
            nextCell = Object.freeze(Object.assign({}, nextCell, { absentOwn: D.freezeSet(nextAo) }));
          }
          if (nextCell !== hc) {
            return D.withHeap(state, D.overlaySet(state.heap, negObjVal.objId, nextCell));
          }
        }
      }
      // Disjunct or summary-cell negated `hasOwn(obj, "k")`: we must not mutate
      // a shared summary heap cell for unrelated aliases, so we compute the
      // sound prototype-only value of `obj.k` and bind it strictly to this
      // receiver expression in `state.dynIdx` (invalidated on any write to the
      // receiver, its parent holder, or any walked prototype cell).
      if (negKeyStr !== null && negObjVal && negObjVal.kind !== D.V.BOTTOM &&
          negKeyStr !== '__proto__' && negKeyStr !== 'constructor' &&
          !(db && (TDB.lookupMethod(db, 'Object', negKeyStr) || TDB.lookupProp(db, 'Object', negKeyStr)))) {
        const objVars = D.disjunctVariants(negObjVal);
        const watchedObjIds = new Set(['builtin:Object.prototype']);
        const watchedRegs = new Set([negHasOwnObjReg]);
        const watchedCells = new Set();
        let dynKeyPrefix = null;
        const oRef = resolveDynRef(state, defs, negHasOwnObjReg);
        if (oRef) {
          dynKeyPrefix = oRef.key;
          if (oRef.reg != null) watchedRegs.add(oRef.reg);
          if (oRef.cellId != null) watchedCells.add(oRef.cellId);
        }
        let propPathKeyPrefix = null;
        const objDef = defs ? defs.get(negHasOwnObjReg) : null;
        if (objDef && objDef.op === OP.GET_PROP && objDef.propKind == null &&
            typeof objDef.propName === 'string' && objDef.object != null) {
          const baseVal = D.getReg(state, objDef.object);
          const baseRef = resolveDynRef(state, defs, objDef.object);
          if (baseRef && baseVal && baseVal.kind === D.V.OBJECT && baseVal.objId &&
              !baseVal.objId.startsWith('builtin:')) {
            const bc = D.overlayGet(state.heap, baseVal.objId);
            if (bc && !bc.isSummary && (bc.kind === 'Object' || bc.kind === 'object' || bc.kind === 'Array') &&
                !(bc.getters && Object.prototype.hasOwnProperty.call(bc.getters, objDef.propName)) &&
                !D.cellMeta(bc, 'dynamicGetter')) {
              propPathKeyPrefix = 'p:' + baseRef.key + '.' + objDef.propName;
              watchedObjIds.add(baseVal.objId);
              if (baseRef.reg != null) watchedRegs.add(baseRef.reg);
              if (baseRef.cellId != null) watchedCells.add(baseRef.cellId);
            }
          }
        }
        if ((dynKeyPrefix || propPathKeyPrefix) && objVars.length > 0) {
          let canRefine = true;
          let protoAcc = null;
          let anyReachable = false;
          const inspectProtoChain = (startIds) => {
            const seen = new Set();
            const work = startIds.slice();
            while (work.length > 0) {
              const pid = work.pop();
              if (!pid || seen.has(pid)) continue;
              seen.add(pid);
              watchedObjIds.add(pid);
              const pc = D.overlayGet(state.heap, pid);
              if (!pc) {
                if (pid !== 'builtin:Object.prototype' && pid.startsWith('builtin:') && pid.endsWith('.prototype')) {
                  work.push('builtin:Object.prototype');
                }
                continue;
              }
              if (pc.kind === 'Proxy' || pc.protoUnknown ||
                  (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, negKeyStr)) ||
                  D.cellMeta(pc, 'dynamicGetter') || D.cellMeta(pc, 'any') || D.cellMeta(pc, 'opaqueSource')) {
                canRefine = false;
                return;
              }
              if (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, negKeyStr)) {
                const fv = pc.fields[negKeyStr];
                if (fv && fv.kind !== D.V.BOTTOM) {
                  protoAcc = protoAcc ? D.join(protoAcc, fv, db) : fv;
                }
                if (!(pc.maybeAbsentFields && pc.maybeAbsentFields.has(negKeyStr))) continue;
              }
              const pcw = D.cellMeta(pc, 'computedWrite');
              if (pcw && pcw.kind !== D.V.BOTTOM) {
                protoAcc = protoAcc ? D.join(protoAcc, pcw, db) : pcw;
              }
              if (pid === 'builtin:Object.prototype') continue;
              const nextPs = D.cellProtos(pc);
              if (nextPs.length > 0) {
                for (let pi = 0; pi < nextPs.length; pi++) {
                  if (nextPs[pi] !== null && !seen.has(nextPs[pi])) work.push(nextPs[pi]);
                }
              } else if (!pc.nullProto) {
                work.push('builtin:Object.prototype');
              }
            }
          };
          for (let vi = 0; vi < objVars.length && canRefine; vi++) {
            const ov = objVars[vi];
            if (!ov || ov.kind === D.V.BOTTOM) continue;
            if (ov.kind === D.V.CONCRETE) {
              if (ov.value === null || ov.value === undefined) continue;
              const pt = typeof ov.value === 'string' ? 'String'
                : (typeof ov.value === 'number' ? 'Number'
                  : (typeof ov.value === 'boolean' ? 'Boolean'
                    : (typeof ov.value === 'bigint' ? 'BigInt' : null)));
              if (!pt || (db && (TDB.lookupMethod(db, pt, negKeyStr) || TDB.lookupProp(db, pt, negKeyStr)))) {
                canRefine = false;
                break;
              }
              anyReachable = true;
              inspectProtoChain(['builtin:' + pt + '.prototype']);
              continue;
            }
            if (ov.kind === D.V.OPAQUE &&
                (ov.typeName === 'String' || ov.typeName === 'Number' ||
                 ov.typeName === 'Boolean' || ov.typeName === 'BigInt')) {
              if (db && (TDB.lookupMethod(db, ov.typeName, negKeyStr) || TDB.lookupProp(db, ov.typeName, negKeyStr))) {
                canRefine = false;
                break;
              }
              anyReachable = true;
              inspectProtoChain(['builtin:' + ov.typeName + '.prototype']);
              continue;
            }
            if (ov.kind === D.V.OBJECT && ov.objId && !ov.objId.startsWith('builtin:')) {
              const hc = D.overlayGet(state.heap, ov.objId);
              if (!hc || (hc.kind !== 'Object' && hc.kind !== 'object' && hc.kind !== 'Array') ||
                  hc.protoUnknown) {
                canRefine = false;
                break;
              }
              if (hc.kind === 'Array' && (negKeyStr === 'length' ||
                  (db && (TDB.lookupMethod(db, 'Array', negKeyStr) || TDB.lookupProp(db, 'Array', negKeyStr))))) {
                canRefine = false;
                break;
              }
              watchedObjIds.add(ov.objId);
              if (!hc.isSummary) {
                const hasDefOwn = !!(
                  (hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, negKeyStr) &&
                    !(hc.maybeAbsentFields && hc.maybeAbsentFields.has(negKeyStr))) ||
                  (hc.getters && Object.prototype.hasOwnProperty.call(hc.getters, negKeyStr)) ||
                  (hc.setters && Object.prototype.hasOwnProperty.call(hc.setters, negKeyStr))
                );
                if (hasDefOwn) continue;
              }
              anyReachable = true;
              const startPs = D.cellProtos(hc).filter(p => p !== null);
              if (startPs.length > 0) {
                inspectProtoChain(startPs);
              } else if (!hc.nullProto) {
                inspectProtoChain([hc.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype']);
              }
              continue;
            }
            canRefine = false;
            break;
          }
          if (canRefine && anyReachable) {
            const finalVal = protoAcc
              ? D.join(protoAcc, D.concrete(undefined, undefined, null), db)
              : D.concrete(undefined, undefined, null);
            const entry = {
              val: finalVal,
              objIds: Array.from(watchedObjIds),
              coveredObjIds: [],
              partial: true,
              regs: Array.from(watchedRegs),
              cells: Array.from(watchedCells),
            };
            let nextSt = state;
            if (dynKeyPrefix) {
              nextSt = D.setDynIdx(nextSt, dynKeyPrefix + '\0lit:' + negKeyStr, entry);
            }
            if (propPathKeyPrefix) {
              nextSt = D.setDynIdx(nextSt, propPathKeyPrefix + '\0lit:' + negKeyStr, entry);
            }
            if (nextSt !== state) return nextSt;
          }
        }
      }
    }
    if (def.methodName === 'includes' || def.methodName === 'has') {
      const noFromIndex = def.methodName === 'has' || def.args.length === 1;
      const excluded = noFromIndex
        ? extractExactConcreteCollectionValues(state, D.getReg(state, def.thisArg), def.methodName, true)
        : null;
      if (excluded && excluded.length > 0) {
        let curArgReg = def.args[0];
        const argSeen = new Set();
        while (curArgReg != null && !argSeen.has(curArgReg)) {
          argSeen.add(curArgReg);
          const argVal = D.getReg(state, curArgReg);
          if (argVal && argVal.kind !== D.V.BOTTOM) {
            let nextArg = argVal;
            for (let ei = 0; ei < excluded.length && nextArg.kind !== D.V.BOTTOM; ei++) {
              const ex = excluded[ei];
              nextArg = D.refineNeq(nextArg, ex);
              if (typeof ex === 'string' && nextArg && nextArg.kind !== D.V.BOTTOM) {
                const isExactEx = (v) => !!(v && v.kind === D.V.OPAQUE && v.strPattern &&
                  typeof v.strPattern.exactLength === 'number' &&
                  v.strPattern.exactLength === ex.length &&
                  ((v.strPattern.prefix || '').length === ex.length ? (v.strPattern.prefix || '') === ex :
                   (v.strPattern.suffix || '').length === ex.length && (v.strPattern.suffix || '') === ex));
                if (nextArg.kind === D.V.DISJUNCT && Array.isArray(nextArg.variants)) {
                  const kept = nextArg.variants.filter(v => !isExactEx(v));
                  if (kept.length !== nextArg.variants.length) {
                    nextArg = kept.length === 0 ? D.bottom() : D.disjunct(kept, nextArg.provenance);
                  }
                } else if (isExactEx(nextArg)) {
                  nextArg = D.bottom();
                }
              }
            }
            if (nextArg !== argVal) {
              state = D.refineReg(state, curArgReg, nextArg);
              state = refineClosureCellIfRead(state, defs, curArgReg, nextArg);
            }
            if (nextArg.kind === D.V.BOTTOM) return state;
          }
          curArgReg = peelStringIdentityReg(state, defs, curArgReg);
        }
      }
      const facts = specialKeyFactsFromExcluded(excluded);
      if (facts) {
        return addGuardFacts(state, defs, def.args[0], facts);
      }
      if (def.methodName === 'includes' && def.args.length === 1) {
        const needle = D.getReg(state, def.args[0]);
        if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
          state = refineArrayElementsExclude(state, D.getReg(state, def.thisArg), needle.value);
          state = refineStringNotContains(state, defs, def.thisArg, needle);
        }
      }
    } else if (def.methodName === 'test' || def.methodName === 'exec') {
      const parsed = parsedRegexOf(D.getReg(state, def.thisArg));
      if (parsed) {
        const negFacts = TF.factsFromNegatedRegexTest(parsed);
        if (negFacts && negFacts.size > 0) {
          state = addGuardFacts(state, defs, def.args[0], negFacts);
        }
        if (parsed.ast && typeof parsed.pattern === 'string' && !RX.isStateful(parsed) &&
            !RX.containsKind(parsed.ast, 'assert') && !RX.containsKind(parsed.ast, 'look')) {
          const nmRe = Object.freeze({ source: parsed.pattern, flags: RX.flagsToString(parsed.flags) });
          const subjReg = def.args[0];
          const subjVal = D.getReg(state, subjReg);
          const applyNmr = (sv) => {
            if (!sv || sv.kind !== D.V.OPAQUE || (sv.typeName && sv.typeName !== 'String' && sv.typeName !== 'string')) return sv;
            if (sv.notMatchRe && sv.notMatchRe.source === nmRe.source && sv.notMatchRe.flags === nmRe.flags) return sv;
            return Object.freeze(Object.assign({}, sv, { notMatchRe: nmRe }));
          };
          if (subjVal && subjVal.kind !== D.V.BOTTOM) {
            const nextSubj = subjVal.kind === D.V.DISJUNCT
              ? D.disjunctMap(subjVal, applyNmr)
              : applyNmr(subjVal);
            if (nextSubj !== subjVal) {
              state = D.refineReg(state, subjReg, nextSubj);
              state = refineClosureCellIfRead(state, defs, subjReg, nextSubj);
            }
          }
        }
        return state;
      }
    }
  }

  // ECMA-262 §10.1.8 / §7.2.11 / §7.2.15: on the false branch of `Object.is(a, b)`
  // or a pure 2-argument equality/SameValueZero user helper `eq(a, b)`, if a
  // `dynIdx` entry (full or `specialOnly`) proves `obj["__proto__"]` and/or
  // `obj["constructor"]` did not change between the reads/aliases `a` and `b`,
  // then `eq(a, b) === false` excludes `"__proto__"` / `"constructor"` from the
  // key register.
  if (def.op === OP.CALL && curTaken === false && def.args && def.args.length >= 2 &&
      !(def.spreadIndices && def.spreadIndices.length > 0) && state.dynIdx) {
    let eqKind = null;
    if (!calleeIsUserFunction(state, def) && !builtinMethodTampered(ctx, state, def) &&
        def.methodName === 'is' && def.thisArg != null &&
        TDB.builtinNameOf(db, D.getReg(state, def.thisArg)) === 'Object') {
      eqKind = 'sameValueZero';
    } else if (def.callee != null && ctx && ctx.module) {
      const cv = D.getReg(state, def.callee);
      const cVars = cv ? D.disjunctVariants(cv) : [];
      if (cVars.length > 0) {
        let allSvz = true;
        let allStrict = true;
        for (let ci = 0; ci < cVars.length; ci++) {
          const v = cVars[ci];
          if (!v || v.kind === D.V.BOTTOM) continue;
          if (v.kind !== D.V.CLOSURE || !v.functionId) { allSvz = false; allStrict = false; break; }
          const cfn = lookupModuleFn(ctx, v.functionId);
          const fk = fnStrictEqKind(cfn);
          if (!fk) { allSvz = false; allStrict = false; break; }
          if (fk !== 'sameValueZero') allSvz = false;
        }
        if (allSvz) eqKind = 'sameValueZero';
        else if (allStrict) eqKind = 'strict';
      }
    }
    if (eqKind) {
      state = applySpecialStableInequality(state, defs, def.args[0], def.args[1], eqKind === 'sameValueZero');
    }
  }

  if (def.op !== OP.BIN_OP) return state;
  taken = curTaken;
  const op = def.operator;

  // --- `key in obj` allowlist + Disjunct receiver narrowing (ECMA-262 §13.10.1) ---
  if (op === 'in') {
    if (taken === true) {
      const allowedKeys = extractExactConcreteObjectKeys(
        state, D.getReg(state, def.right), { includeProto: true }
      );
      if (allowedKeys !== null) {
        state = refineByConcreteAllowlist(state, defs, def.left, allowedKeys, { coerceToString: true });
      }
    } else if (taken === false) {
      const negInState = excludeDefiniteOwnKeys(state, D.getReg(state, def.right), def.left, true);
      if (negInState !== state) {
        state = negInState;
        const rk = D.getReg(state, def.left);
        if (rk && rk.kind === D.V.BOTTOM) return state;
      }
    }
    const keyVal = D.getReg(state, def.left);
    const keySymName = (keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol' &&
      keyVal.symbolName && keyVal.symbolName !== 'any') ? keyVal.symbolName : null;
    const keyStrName = (keyVal && keyVal.kind === D.V.CONCRETE &&
      (typeof keyVal.value === 'string' || typeof keyVal.value === 'number')) ? String(keyVal.value) : null;
    if (keySymName || keyStrName) {
      const symOnBuiltinProto = (pid, sn) => {
        const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
        if (pc) {
          if (pc.symbols && Object.prototype.hasOwnProperty.call(pc.symbols, sn)) return 'present';
          if (D.cellMeta(pc, 'anySymbol') || pc.protoUnknown) return 'unknown';
          const ps = D.cellProtoIds(pc);
          for (let i = 0; i < ps.length; i++) {
            if (ps[i] && ps[i] !== 'builtin:Object.prototype') return 'unknown';
          }
        }
        if (sn === 'iterator' && (pid === 'builtin:Array.prototype' || pid === 'builtin:String.prototype' ||
            pid === 'builtin:Map.prototype' || pid === 'builtin:Set.prototype')) {
          return 'present';
        }
        if (sn === 'toStringTag' && (pid === 'builtin:Map.prototype' || pid === 'builtin:Set.prototype' ||
            pid === 'builtin:WeakMap.prototype' || pid === 'builtin:WeakSet.prototype' ||
            pid === 'builtin:Promise.prototype' || pid === 'builtin:Generator.prototype' ||
            pid === 'builtin:AsyncGenerator.prototype' || pid === 'builtin:BigInt.prototype' ||
            pid === 'builtin:Symbol.prototype')) {
          return 'present';
        }
        if (pid !== 'builtin:Object.prototype') return symOnBuiltinProto('builtin:Object.prototype', sn);
        return 'absent';
      };
      const cellHasSym = (objId, sn) => {
        if (!state || !state.heap || !objId) return 'unknown';
        const seen = new Set();
        const work = [objId];
        let sawPresent = false;
        let sawAbsent = false;
        while (work.length > 0) {
          const cid = work.pop();
          if (!cid || seen.has(cid)) continue;
          seen.add(cid);
          if (typeof cid === 'string' && cid.startsWith('builtin:') && cid.endsWith('.prototype')) {
            const br = symOnBuiltinProto(cid, sn);
            if (br === 'unknown') return 'unknown';
            if (br === 'present') sawPresent = true;
            else sawAbsent = true;
            continue;
          }
          const c = D.overlayGet(state.heap, cid);
          if (!c) return 'unknown';
          if (c.kind === 'Proxy' || c.protoUnknown || D.cellMeta(c, 'anySymbol')) return 'unknown';
          if (c.symbols && Object.prototype.hasOwnProperty.call(c.symbols, sn)) {
            sawPresent = true;
            continue;
          }
          if (sn === 'iterator' && (c.kind === 'Array' || c.kind === 'Arguments' || c.kind === 'TypedArray' ||
              c.kind === 'Map' || c.kind === 'Set' || c.kind === 'String')) {
            sawPresent = true;
            continue;
          }
          const ps = D.cellProtos(c);
          if (ps.length === 0) {
            if (c.nullProto) { sawAbsent = true; continue; }
            const defPid = c.kind === 'Array' ? 'builtin:Array.prototype'
              : (c.kind === 'String' ? 'builtin:String.prototype'
                : (c.kind === 'Number' ? 'builtin:Number.prototype'
                  : (c.kind === 'Boolean' ? 'builtin:Boolean.prototype'
                    : (c.kind === 'Map' ? 'builtin:Map.prototype'
                      : (c.kind === 'Set' ? 'builtin:Set.prototype' : 'builtin:Object.prototype')))));
            const br = symOnBuiltinProto(defPid, sn);
            if (br === 'unknown') return 'unknown';
            if (br === 'present') sawPresent = true;
            else sawAbsent = true;
            continue;
          }
          for (let i = 0; i < ps.length; i++) {
            const p = ps[i];
            if (p === null) sawAbsent = true;
            else if (typeof p === 'string') work.push(p);
            else return 'unknown';
          }
        }
        if (sawPresent && !sawAbsent) return 'present';
        if (sawAbsent && !sawPresent) return 'absent';
        return 'unknown';
      };
      const variantHasKeyStatus = (v, viaObjectBox) => {
        if (!v || v.kind === D.V.BOTTOM) return 'throws';
        if (keySymName) {
          if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) {
            if (!viaObjectBox) return 'throws';
            if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) {
              return symOnBuiltinProto('builtin:Object.prototype', keySymName);
            }
            const t = v.kind === D.V.INTERVAL ? 'number'
              : (v.kind === D.V.STR_PATTERN ? 'string'
                : (v.kind === D.V.CONCRETE ? typeof v.value : null));
            if (t === 'string') return symOnBuiltinProto('builtin:String.prototype', keySymName);
            if (t === 'number') return symOnBuiltinProto('builtin:Number.prototype', keySymName);
            if (t === 'boolean') return symOnBuiltinProto('builtin:Boolean.prototype', keySymName);
            return 'unknown';
          }
          if (v.kind === D.V.OBJECT && v.objId) return cellHasSym(v.objId, keySymName);
          if (v.kind === D.V.BOUND_METHOD) return symOnBuiltinProto('builtin:Function.prototype', keySymName);
          if (v.kind === D.V.CLOSURE) {
            if (v.fnCell) return cellHasSym(v.fnCell, keySymName);
            return symOnBuiltinProto('builtin:Function.prototype', keySymName);
          }
          if (v.kind === D.V.OPAQUE) {
            if (v.typeName === 'String') return viaObjectBox ? symOnBuiltinProto('builtin:String.prototype', keySymName) : 'throws';
            if (v.typeName === 'Number') return viaObjectBox ? symOnBuiltinProto('builtin:Number.prototype', keySymName) : 'throws';
            if (v.typeName === 'Boolean') return viaObjectBox ? symOnBuiltinProto('builtin:Boolean.prototype', keySymName) : 'throws';
            if (v.typeName === 'Function' || isGlobalCtorTypeName(v.typeName)) {
              return symOnBuiltinProto('builtin:Function.prototype', keySymName);
            }
            if (v.jsonDecoded && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArrayNonIdxMutated))) {
              const pObj = symOnBuiltinProto('builtin:Object.prototype', keySymName);
              const pArr = symOnBuiltinProto('builtin:Array.prototype', keySymName);
              if (v.typeName === 'Array') return pArr;
              if (v.typeName === 'Object') {
                return pObj === pArr ? pObj : 'unknown';
              }
              if (!v.typeName && viaObjectBox) {
                const pStr = symOnBuiltinProto('builtin:String.prototype', keySymName);
                const pNum = symOnBuiltinProto('builtin:Number.prototype', keySymName);
                const pBool = symOnBuiltinProto('builtin:Boolean.prototype', keySymName);
                if (pObj === pArr && pObj === pStr && pObj === pNum && pObj === pBool) return pObj;
              }
            }
          }
          return 'unknown';
        }
        // Concrete string key narrowing on Disjunct objects:
        if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) {
          return viaObjectBox ? 'unknown' : 'throws';
        }
        if (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' ||
            v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol')) {
          return viaObjectBox ? 'unknown' : 'throws';
        }
        if (v.kind === D.V.OBJECT && v.objId && state && state.heap) {
          const c = D.overlayGet(state.heap, v.objId);
          if (c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array') &&
              c.fields && Object.prototype.hasOwnProperty.call(c.fields, keyStrName) &&
              !(c.maybeAbsentFields && c.maybeAbsentFields.has(keyStrName))) {
            return 'present';
          }
          const exactKs = extractExactConcreteObjectKeys(state, v, { includeProto: true });
          if (exactKs !== null) {
            if (exactKs.indexOf(keyStrName) === -1) return 'absent';
            // `exactKs` is a may-superset; membership proves presence only when
            // EVERY [[Prototype]] path reaches a must-present own property (or
            // %Object.prototype% carrying it) — ECMA-262 §10.1.7.1 OrdinaryHasProperty.
            const seenMA = new Set();
            const workMA = [v.objId];
            while (workMA.length > 0) {
              const cid = workMA.pop();
              if (cid === null) return 'unknown';
              if (typeof cid !== 'string') return 'unknown';
              if (seenMA.has(cid)) continue;
              seenMA.add(cid);
              if (cid === 'builtin:Object.prototype') {
                if (OBJECT_PROTO_KEYS.indexOf(keyStrName) === -1) return 'unknown';
                continue;
              }
              const mc = D.overlayGet(state.heap, cid);
              if (!mc) return 'unknown';
              const ownMust = (mc.fields && Object.prototype.hasOwnProperty.call(mc.fields, keyStrName) &&
                  !(mc.maybeAbsentFields && mc.maybeAbsentFields.has(keyStrName))) ||
                (mc.getters && Object.prototype.hasOwnProperty.call(mc.getters, keyStrName)) ||
                (mc.setters && Object.prototype.hasOwnProperty.call(mc.setters, keyStrName));
              if (ownMust) continue;
              const mps = D.cellProtos(mc);
              if (mps.length === 0) {
                if (mc.nullProto) return 'unknown';
                workMA.push('builtin:Object.prototype');
                continue;
              }
              for (let i = 0; i < mps.length; i++) workMA.push(mps[i]);
            }
            return 'present';
          }
        }
        return 'unknown';
      };
      const narrowTargetReg = (targetReg, viaObjectBox) => {
        const tv = D.getReg(state, targetReg);
        if (!tv || tv.kind === D.V.BOTTOM) return;
        const dropStatus = taken ? 'absent' : 'present';
        if (tv.kind === D.V.DISJUNCT && Array.isArray(tv.variants)) {
          const kept = [];
          for (let i = 0; i < tv.variants.length; i++) {
            const st = variantHasKeyStatus(tv.variants[i], viaObjectBox);
            if (st !== 'throws' && st !== dropStatus) kept.push(tv.variants[i]);
          }
          if (kept.length !== tv.variants.length) {
            const narrowed = kept.length === 0 ? D.bottom()
              : (kept.length === 1 ? kept[0] : D.disjunct(kept, tv.provenance));
            state = D.refineReg(state, targetReg, narrowed);
            state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
          }
        } else {
          const st = variantHasKeyStatus(tv, viaObjectBox);
          if (st === 'throws' || st === dropStatus) {
            state = D.refineReg(state, targetReg, D.bottom());
          }
        }
      };
      narrowTargetReg(def.right, false);
      const rhsDef = defs.get(def.right);
      if (rhsDef && rhsDef.op === OP.CALL && rhsDef.calleeName === 'Object' &&
          rhsDef.args && rhsDef.args.length === 1 && !calleeIsUserFunction(state, rhsDef)) {
        narrowTargetReg(rhsDef.args[0], true);
      }
    }
    return state;
  }

  // --- instanceof refinement ---
  if (op === 'instanceof') {
    const varReg = def.left;
    const varValue = D.getReg(state, varReg);
    if (!varValue) return state;
    const cellHasCustomHasInst = (c) => !!(c && (
      (c.symbols && Object.prototype.hasOwnProperty.call(c.symbols, 'hasInstance')) ||
      (c.symbolGetters && Object.prototype.hasOwnProperty.call(c.symbolGetters, 'hasInstance')) ||
      D.cellMeta(c, 'anySymbol') || D.cellMeta(c, 'opaqueSource')
    ));
    const hasGlobalCustomHasInst = !!(state.heap && (
      cellHasCustomHasInst(D.overlayGet(state.heap, 'builtin:Function.prototype')) ||
      cellHasCustomHasInst(D.overlayGet(state.heap, 'builtin:Object.prototype'))
    ));
    const ctorName = resolveCtorName(state, defs, def.right, db);
    if (ctorName) {
      if (hasGlobalCustomHasInst) return state;
      // ECMA-262 §13.10.2 / §10.5.1: pure-typeName instanceof narrowing is
      // unsound for Proxy objects (whose `getPrototypeOf` trap can return
      // anything, including `null` on `new Proxy([], ...)` or `Array.prototype`
      // on `new Proxy({}, ...)`) and for objects/closures whose `[[Prototype]]`
      // was mutated via `Object.setPrototypeOf` / `Object.create` / `__proto__`.
      const hasCustomHeapProto = (v) => {
        if (!v || !state.heap) return false;
        if (v.kind === D.V.OBJECT && v.objId) {
          const c = D.overlayGet(state.heap, v.objId);
          if (!c) return false;
          if (c.kind === 'Proxy' || c.nullProto || c.protoUnknown) return true;
          const pIds = D.cellProtoIds(c);
          if (pIds.length === 0) return false;
          const stdProto = 'builtin:' + (v.typeName || c.typeName || 'Object') + '.prototype';
          return pIds.length > 1 || pIds[0] !== stdProto;
        }
        if (v.kind === D.V.CLOSURE && v.fnCell) {
          const fc = D.overlayGet(state.heap, v.fnCell);
          if (!fc) return false;
          if (fc.nullProto || fc.protoUnknown) return true;
          const pIds = D.cellProtoIds(fc);
          return pIds.length > 1 || (pIds.length === 1 && pIds[0] !== 'builtin:Function.prototype');
        }
        return false;
      };
      // ECMA-262 §7.3.21: evaluate OrdinaryHasInstance(C, v) for heap cells
      // with nullProto / explicit protos / bounded protoOpaque against builtin
      // constructor `ctorName` (`Object.create(null) instanceof Map === false`,
      // `Object.setPrototypeOf({}, Map.prototype) instanceof Map === true`).
      const targetBuiltinProto = 'builtin:' + ctorName + '.prototype';
      const builtinMatchesCtor = (bt) => {
        if (!bt) return false;
        if (bt === ctorName) return true;
        if (!db || !db.types) return false;
        let cur = bt;
        const seenT = new Set();
        while (cur && !seenT.has(cur)) {
          seenT.add(cur);
          if (cur === ctorName) return true;
          const td = db.types[cur];
          cur = (td && td.extends) || null;
        }
        return false;
      };
      const evalCustomProtoBuiltin = (v) => {
        const cellId = (v.kind === D.V.CLOSURE && v.fnCell) ? v.fnCell : v.objId;
        const cell = cellId && state.heap ? D.overlayGet(state.heap, cellId) : null;
        if (!cell || cell.kind === 'Proxy') return 'unknown';
        let matched = false;
        let anyUnknown = false;
        let endsAtNull = !!cell.nullProto;
        const startIds = D.cellProtoIds(cell);
        let multiBranch = startIds.length > 1 || (startIds.length > 0 && !!cell.nullProto);
        const seen = new Set();
        const work = startIds.slice();
        const reachedBuiltins = [];
        const isPrimName = (tn) => tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
          tn === 'BigInt' || tn === 'Symbol' || tn === 'Undefined' || tn === 'Null';
        const isJsonProtoBuiltin = (b) => b === 'Object' || b === 'Array' || b === 'Function' ||
          b === 'String' || b === 'Number' || b === 'Boolean';
        const targetMatchesFn = builtinMatchesCtor('Function');
        const checkPo = (cObj) => {
          const po = D.cellMeta(cObj, 'protoOpaque');
          if (!po || po.kind === D.V.BOTTOM) { anyUnknown = true; return; }
          const pvs = D.disjunctVariants(po);
          for (let pi = 0; pi < pvs.length; pi++) {
            const pv = pvs[pi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.CONCRETE) {
              if (pv.value === null || (typeof pv.value !== 'object' && typeof pv.value !== 'function')) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.ONE_OF) {
              if (Array.isArray(pv.values) && pv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) continue;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              multiBranch = true;
              if (!seen.has(pv.objId)) work.push(pv.objId);
              continue;
            }
            if (pv.kind === D.V.BOUND_METHOD) {
              if (targetMatchesFn) { anyUnknown = true; return; }
              continue;
            }
            if (pv.kind === D.V.CLOSURE) {
              if (pv.fnCell) {
                multiBranch = true;
                if (!seen.has(pv.fnCell)) work.push(pv.fnCell);
              } else if (targetMatchesFn) {
                anyUnknown = true;
                return;
              }
              continue;
            }
            if (pv.kind === D.V.OPAQUE) {
              const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
              if (tns && tns.size > 0) {
                let allPrim = true;
                for (const tn of tns) {
                  if (!isPrimName(tn)) { allPrim = false; break; }
                }
                if (allPrim) continue;
              }
              if (pv.typeName && !(pv.typeNames && pv.typeNames.size > 1) &&
                  (pv.typeName === 'Function' || isGlobalCtorTypeName(pv.typeName))) {
                if (targetMatchesFn) { anyUnknown = true; return; }
                continue;
              }
              if (pv.jsonDecoded || pv.jsonOrProto) {
                if (!(ctx && ctx._opaqueMetaMutated)) {
                  const allowExt = !!pv.jsonOrProto && !pv.jsonDecoded;
                  if (allowExt ? isJsonProtoBuiltin(ctorName) : (ctorName === 'Object' || ctorName === 'Array')) {
                    anyUnknown = true;
                    return;
                  }
                  continue;
                }
                if (!(ctx && ctx._opaqueJsonOrProtoMutated) && !isJsonProtoBuiltin(ctorName)) {
                  continue;
                }
              }
            }
            anyUnknown = true;
            return;
          }
        };
        if (cell.protoUnknown) checkPo(cell);
        while (work.length > 0) {
          const cur = work.pop();
          if (typeof cur !== 'string' || seen.has(cur)) continue;
          seen.add(cur);
          if (cur === targetBuiltinProto) {
            matched = true;
            if (!multiBranch) break;
            continue;
          }
          if (cur.startsWith('builtin:') && cur.endsWith('.prototype')) {
            const bt = cur.slice('builtin:'.length, -'.prototype'.length);
            if (bt) reachedBuiltins.push(bt);
          }
          const pc = D.overlayGet(state.heap, cur);
          if (!pc) {
            if (!cur.startsWith('builtin:') && !cur.endsWith(':proto')) anyUnknown = true;
            continue;
          }
          if (pc.kind === 'Proxy') { anyUnknown = true; continue; }
          if (pc.protoUnknown) checkPo(pc);
          if (pc.nullProto && cur !== 'builtin:Object.prototype') endsAtNull = true;
          const nextIds = D.cellProtoIds(pc);
          if (nextIds.length > 0) {
            for (let ni = 0; ni < nextIds.length; ni++) {
              if (!seen.has(nextIds[ni])) work.push(nextIds[ni]);
            }
          } else if (!pc.nullProto) {
            if (pc.kind && pc.kind !== 'Object' && pc.kind !== 'object') {
              const impBt = (pc.kind === 'array' || pc.kind === 'Array') ? 'Array'
                : (pc.kind === 'Class' ? 'Function' : (pc.typeName || pc.kind));
              if (impBt) {
                const impPid = 'builtin:' + impBt + '.prototype';
                if (!seen.has(impPid)) work.push(impPid);
              }
            }
          }
        }
        if (!matched && !anyUnknown) {
          for (let bi = 0; bi < reachedBuiltins.length; bi++) {
            if (builtinMatchesCtor(reachedBuiltins[bi])) {
              matched = true;
              break;
            }
          }
          if (!matched && !endsAtNull && startIds.length === 0) {
            const effType = v.kind === D.V.CLOSURE
              ? 'Function'
              : ((cell.kind === 'array' || cell.kind === 'Array')
                ? 'Array'
                : (cell.kind === 'Class' ? 'Function' : (v.typeName || cell.typeName || 'Object')));
            if (builtinMatchesCtor(effType)) matched = true;
          }
        }
        if (matched && !anyUnknown && !multiBranch && !endsAtNull) return 'true';
        if (!matched && !anyUnknown) return 'false';
        return 'unknown';
      };
      // `D.refineInstanceof` / `D.refineNotInstanceof` distinguish primitive
      // `V.OPAQUE('String'|...)` (never `instanceof` its wrapper) from boxed
      // `V.OBJECT('String'|...)` (always `instanceof` its wrapper).
      const refined = D.disjunctMap(varValue, (v) => {
        if (hasCustomHeapProto(v)) {
          const st = evalCustomProtoBuiltin(v);
          if (taken ? st === 'false' : st === 'true') return D.bottom();
          return v;
        }
        return taken
          ? D.refineInstanceof(v, ctorName, db)
          : D.refineNotInstanceof(v, ctorName, db);
      });
      if (refined === varValue) return state;
      const nextSt = D.refineReg(state, varReg, refined);
      return refineClosureCellIfRead(nextSt, defs, varReg, refined);
    }
    // ECMA-262 §13.10.2 (OrdinaryHasInstance) narrowing for user constructor
    // functions and classes (`e instanceof ListCache`, `x instanceof MyClass`).
    const rhsVal = D.getReg(state, def.right);
    if (!rhsVal || !state.heap) return state;
    if (hasGlobalCustomHasInst) {
      return state;
    }
    let targetProto = null;
    let targetProtoExtra = null;
    let targetClass = null;
    if (rhsVal.kind === D.V.CLOSURE && rhsVal.fnCell) {
      const fnCell = D.overlayGet(state.heap, rhsVal.fnCell);
      if (cellHasCustomHasInst(fnCell)) return state;
      if (fnCell && (D.cellMeta(fnCell, 'any') || D.cellMeta(fnCell, 'computedWrite'))) return state;
      if (fnCell && fnCell.fields && Object.prototype.hasOwnProperty.call(fnCell.fields, 'prototype')) {
        const cp = fnCell.fields.prototype;
        if (!cp || cp.kind !== D.V.OBJECT || !cp.objId) return state;
        targetProto = cp.objId;
      } else {
        targetProto = rhsVal.fnCell + ':proto';
      }
    } else if (rhsVal.kind === D.V.OBJECT && rhsVal.objId) {
      const clsCell = D.overlayGet(state.heap, rhsVal.objId);
      if (!clsCell || !D.cellMeta(clsCell, 'ctor') || cellHasCustomHasInst(clsCell)) return state;
      if (D.cellMeta(clsCell, 'any') || D.cellMeta(clsCell, 'computedWrite')) return state;
      targetClass = rhsVal.objId;
      targetProto = rhsVal.objId + ':proto';
      if (clsCell.fields && Object.prototype.hasOwnProperty.call(clsCell.fields, 'prototype')) {
        const cp = clsCell.fields.prototype;
        if (!cp || cp.kind !== D.V.OBJECT || !cp.objId) return state;
        targetProtoExtra = cp.objId;
      }
    } else {
      return state;
    }
    const tpc = D.overlayGet(state.heap, targetProto);
    if (tpc && tpc.kind === 'Proxy') return state;
    if (targetProtoExtra) {
      const tpc2 = D.overlayGet(state.heap, targetProtoExtra);
      if (tpc2 && tpc2.kind === 'Proxy') return state;
    }
    const classParentProto = (protoId) => {
      if (typeof protoId !== 'string' || !protoId.endsWith(':proto')) return undefined;
      const cid = protoId.slice(0, -':proto'.length);
      const cc = D.overlayGet(state.heap, cid);
      if (!cc) return undefined;
      const pv = D.cellMeta(cc, 'parent');
      if (!pv || pv.kind === D.V.BOTTOM) return undefined;
      if (pv.kind === D.V.CONCRETE && pv.value === null) return null;
      if (pv.kind === D.V.OBJECT && pv.objId) return pv.objId + ':proto';
      if (pv.kind === D.V.CLOSURE && pv.fnCell) return pv.fnCell + ':proto';
      return 'unknown';
    };
    const isPrimName = (tn) => tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
      tn === 'BigInt' || tn === 'Symbol' || tn === 'Undefined' || tn === 'Null';
    const evalVar = (ov) => {
      if (!ov || ov.kind === D.V.BOTTOM) return 'false';
      if (ov.kind === D.V.CONCRETE) {
        if (ov.value && typeof ov.value === 'object') {
          const isRe = ov.typeName === 'RegExp' || ov.value instanceof RegExp ||
            typeof ov.value.pattern === 'string' || ov.value.value instanceof RegExp;
          return isRe ? 'false' : 'unknown';
        }
        return 'false';
      }
      if (ov.kind === D.V.ONE_OF || ov.kind === D.V.INTERVAL || ov.kind === D.V.STR_PATTERN) return 'false';
      if (ov.kind === D.V.CLOSURE || ov.kind === D.V.BOUND_METHOD) {
        if (ov.kind === D.V.CLOSURE && ov.fnCell) {
          const fc = D.overlayGet(state.heap, ov.fnCell);
          if (fc && (fc.nullProto || fc.protoUnknown || fc.proto || (fc.protos && fc.protos.length > 0))) {
            return 'unknown';
          }
        }
        return (targetProto === 'builtin:Function.prototype' || targetProto === 'builtin:Object.prototype' ||
          targetProtoExtra === 'builtin:Function.prototype' || targetProtoExtra === 'builtin:Object.prototype')
          ? 'true' : 'false';
      }
      if (ov.kind === D.V.OPAQUE) {
        if (ov.typeName && isPrimName(ov.typeName)) return 'false';
        if (ov.jsonDecoded || ov.jsonOrProto) {
          if (!(ctx && ctx._opaqueMetaMutated)) {
            const allowFn = !!ov.jsonOrProto && !ov.jsonDecoded;
            const isStd = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
              (allowFn && p === 'builtin:Function.prototype');
            if (!isStd(targetProto) && (!targetProtoExtra || !isStd(targetProtoExtra))) return 'false';
          } else if (!(ctx && ctx._opaqueJsonOrProtoMutated)) {
            const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
              p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
              p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
            if (typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
                !isJsonBuiltinProtoId(targetProto) &&
                (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
              return 'false';
            }
          }
        }
        return 'unknown';
      }
      if (ov.kind === D.V.OBJECT && ov.objId) {
        const cell = D.overlayGet(state.heap, ov.objId);
        if (!cell) return 'unknown';
        // §10.5.1 Proxy [[GetPrototypeOf]] invokes the `getPrototypeOf` trap.
        if (cell.kind === 'Proxy' || D.cellMeta(cell, 'any')) return 'unknown';
        if (targetClass && Array.isArray(cell.classChain) && cell.classChain.includes(targetClass)) {
          return 'true';
        }
        let matched = false;
        let anyUnknown = false;
        let endsAtNull = !!cell.nullProto;
        const startIds = D.cellProtoIds(cell);
        let multiBranch = startIds.length > 1 || (startIds.length > 0 && !!cell.nullProto);
        const seen = new Set();
        const work = startIds.slice();
        const targetMatchesFnProto = !!(
          targetProto === 'builtin:Object.prototype' || targetProto === 'builtin:Function.prototype' ||
          targetProtoExtra === 'builtin:Object.prototype' || targetProtoExtra === 'builtin:Function.prototype'
        );
        const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
          p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
          p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
        const checkProtoOpaqueRef = (cObj) => {
          const po = D.cellMeta(cObj, 'protoOpaque');
          if (!po || po.kind === D.V.BOTTOM) { anyUnknown = true; return; }
          const pvs = D.disjunctVariants(po);
          for (let pi = 0; pi < pvs.length; pi++) {
            const pv = pvs[pi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.CONCRETE) {
              if (pv.value === null || (typeof pv.value !== 'object' && typeof pv.value !== 'function')) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.ONE_OF) {
              if (Array.isArray(pv.values) && pv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) continue;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              multiBranch = true;
              if (!seen.has(pv.objId)) work.push(pv.objId);
              continue;
            }
            if (pv.kind === D.V.BOUND_METHOD) {
              if (targetMatchesFnProto) { anyUnknown = true; return; }
              continue;
            }
            if (pv.kind === D.V.CLOSURE) {
              if (pv.fnCell) {
                multiBranch = true;
                if (!seen.has(pv.fnCell)) work.push(pv.fnCell);
              } else if (targetMatchesFnProto) {
                anyUnknown = true;
                return;
              }
              continue;
            }
            if (pv.kind === D.V.OPAQUE) {
              const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
              if (tns && tns.size > 0) {
                let allPrim = true;
                for (const tn of tns) {
                  if (!isPrimName(tn)) { allPrim = false; break; }
                }
                if (allPrim) continue;
              }
              if (pv.typeName && !(pv.typeNames && pv.typeNames.size > 1) &&
                  (pv.typeName === 'Function' || isGlobalCtorTypeName(pv.typeName))) {
                if (targetMatchesFnProto) { anyUnknown = true; return; }
                continue;
              }
              if (pv.jsonDecoded || pv.jsonOrProto) {
                if (!(ctx && ctx._opaqueMetaMutated)) {
                  const allowExt = !!pv.jsonOrProto && !pv.jsonDecoded;
                  const okP = (p) => allowExt ? isJsonBuiltinProtoId(p) : (p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype');
                  if ((targetProto && okP(targetProto)) || (targetProtoExtra && okP(targetProtoExtra))) {
                    anyUnknown = true;
                    return;
                  }
                  continue;
                }
                if (!(ctx && ctx._opaqueJsonOrProtoMutated)) {
                  if (typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
                      !isJsonBuiltinProtoId(targetProto) &&
                      (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
                    continue;
                  }
                }
              }
            }
            anyUnknown = true;
            return;
          }
        };
        if (cell.protoUnknown) checkProtoOpaqueRef(cell);
        while (work.length > 0) {
          const cur = work.pop();
          if (typeof cur !== 'string' || seen.has(cur)) continue;
          seen.add(cur);
          if (cur === targetProto || (targetProtoExtra && cur === targetProtoExtra)) {
            matched = true;
            if (!multiBranch) break;
            continue;
          }
          const pc = D.overlayGet(state.heap, cur);
          if (!pc) {
            const pp = classParentProto(cur);
            if (pp === 'unknown') { anyUnknown = true; continue; }
            if (pp !== undefined) {
              if (pp === null) endsAtNull = true;
              else if (!seen.has(pp)) work.push(pp);
              continue;
            }
            if (!cur.startsWith('builtin:') && !cur.endsWith(':proto')) anyUnknown = true;
            continue;
          }
          if (pc.kind === 'Proxy') { anyUnknown = true; continue; }
          if (pc.protoUnknown) checkProtoOpaqueRef(pc);
          if (pc.nullProto && cur !== 'builtin:Object.prototype') endsAtNull = true;
          const nextIds = D.cellProtoIds(pc);
          if (nextIds.length > 0) {
            for (let ni = 0; ni < nextIds.length; ni++) {
              if (!seen.has(nextIds[ni])) work.push(nextIds[ni]);
            }
          } else if (!pc.nullProto) {
            const pp = classParentProto(cur);
            if (pp === 'unknown') anyUnknown = true;
            else if (pp === null) endsAtNull = true;
            else if (typeof pp === 'string' && !seen.has(pp)) work.push(pp);
            else if (pc.kind && pc.kind !== 'Object' && pc.kind !== 'object') {
              const impBt = (pc.kind === 'array' || pc.kind === 'Array') ? 'Array'
                : (pc.kind === 'Class' ? 'Function' : (pc.typeName || pc.kind));
              if (impBt) {
                const impPid = 'builtin:' + impBt + '.prototype';
                if (!seen.has(impPid)) work.push(impPid);
              }
            }
          }
        }
        if (matched && !anyUnknown && !multiBranch && !endsAtNull) return 'true';
        if (!matched && !anyUnknown) return 'false';
        return 'unknown';
      }
      return 'unknown';
    };
    const vars = D.disjunctVariants(varValue);
    const kept = [];
    let droppedAny = false;
    for (let vi = 0; vi < vars.length; vi++) {
      const st = evalVar(vars[vi]);
      if (taken ? (st !== 'false') : (st !== 'true')) kept.push(vars[vi]);
      else droppedAny = true;
    }
    if (!droppedAny) return state;
    const nextVal = kept.length === 0 ? D.bottom() : (kept.length === 1 ? kept[0] : D.joinMany(kept, db));
    return D.refineReg(state, varReg, nextVal);
  }

  // --- numeric-range refinement (<, <=, >, >=) ---
  //
  // `x < lit` on true:  x ← refineNumericRange(x, '<',  lit)
  // `x < lit` on false: x ← refineNumericRange(x, '>=', lit)
  // Same pattern for <=, >, >=.
  //
  // Without this, a loop `for (var i = 0; i < N; i++) …`
  // can't prune its counter — OneOf(i) grows monotonically
  // until the ONE_OF_CAP promotes it to Interval, and the
  // Interval itself has no upper bound because the branch
  // constraint isn't applied. The consequence is that
  // `items[i]` inside the loop body hits the imprecise-
  // index fallback despite the loop being fully analysable.
  // This restores proper convergence.
  const rangeOps = {
    '<':  { taken: '<',  notTaken: '>=' },
    '<=': { taken: '<=', notTaken: '>'  },
    '>':  { taken: '>',  notTaken: '<=' },
    '>=': { taken: '>=', notTaken: '<'  },
  };
  if (rangeOps[op]) {
    const activeRangeOp = taken ? rangeOps[op].taken : rangeOps[op].notTaken;
    const stampIdxLtLenBounds = (st) => {
      if ((activeRangeOp !== '<' && activeRangeOp !== '>') || !st.heap) return st;
      const idxReg = activeRangeOp === '<' ? def.left : def.right;
      const lenReg = activeRangeOp === '<' ? def.right : def.left;
      const curIdxVal = D.getReg(st, idxReg);
      const idxRange = extractStrictNumRange(curIdxVal);
      if (!idxRange || !idxRange.isInt || idxRange.lo < 0) return st;
      const isNonPosReg = (regX) => {
        const vx = D.getReg(st, regX);
        if (vx && vx.kind !== D.V.BOTTOM) {
          const rx = extractStrictNumRange(vx);
          if (rx && Number.isFinite(rx.hi) && rx.hi <= 0) return true;
        }
        const dx = defs.get(regX);
        return !!(dx && dx.op === OP.CONST && typeof dx.value === 'number' && dx.value <= 0);
      };
      let lenDef = defs.get(lenReg);
      const seenLen = new Set([lenReg]);
      while (lenDef) {
        if (lenDef.op === OP.COPY && lenDef.src != null) {
          if (seenLen.has(lenDef.src)) { lenDef = null; break; }
          seenLen.add(lenDef.src);
          lenDef = defs.get(lenDef.src);
          continue;
        }
        if (lenDef.op === OP.UN_OP && lenDef.operator === '+' &&
            extractStrictNumRange(D.getReg(st, lenDef.operand))) {
          if (lenDef.operand == null || seenLen.has(lenDef.operand)) { lenDef = null; break; }
          seenLen.add(lenDef.operand);
          lenDef = defs.get(lenDef.operand);
          continue;
        }
        if (lenDef.op === OP.PHI && Array.isArray(lenDef.incoming) && lenDef.incoming.length >= 2) {
          let cand = null;
          let ok = true;
          for (let pi = 0; pi < lenDef.incoming.length; pi++) {
            const incV = lenDef.incoming[pi] && lenDef.incoming[pi].value;
            if (incV == null) { ok = false; break; }
            if (isNonPosReg(incV)) continue;
            if (cand === null) cand = incV;
            else if (cand !== incV) { ok = false; break; }
          }
          if (ok && cand != null && !seenLen.has(cand)) {
            seenLen.add(cand);
            lenDef = defs.get(cand);
            continue;
          }
        }
        break;
      }
      if (!lenDef || lenDef.op !== OP.GET_PROP || lenDef.propName !== 'length' || lenDef.object == null) return st;
      const arrReg = lenDef.object;
      st = refineObjectKeysArgNonEmpty(st, defs, arrReg, blocks, db, ctx);
      const arrV = D.getReg(st, arrReg);
      if (!arrV || arrV.kind === D.V.BOTTOM) return st;
      const singleObj = arrV.kind === D.V.OBJECT && arrV.objId ? arrV : null;
      const singleCell = singleObj ? D.overlayGet(st.heap, singleObj.objId) : null;
      const curShrinkEp = (ctx && ctx._arrShrinkEpoch) || 0;
      const lenReadEp = (ctx && ctx._lenReadShrinkEpoch && lenDef.dest != null) ? ctx._lenReadShrinkEpoch.get(lenDef.dest) : undefined;
      const lenEpFresh = (typeof lenReadEp === 'number' && lenReadEp === curShrinkEp);
      const singleDenseNoHoles = !!(singleCell && singleCell.kind === 'Array' && !singleCell.isSummary &&
        singleCell.fields && singleCell.fields.length &&
        !D.cellMeta(singleCell, 'hasDeletedProp') && !D.cellMeta(singleCell, 'hasHoles'));
      const singleShrunk = !!(singleDenseNoHoles && D.cellMeta(singleCell, 'lengthShrunk'));
      const singleDenseNonSummary = singleDenseNoHoles && !singleShrunk;
      const singleDenseForBounds = singleDenseNonSummary || (singleDenseNoHoles && lenEpFresh);
      let boundsTok = singleDenseForBounds ? singleObj.objId : null;
      let summaryNeedsShrinkEpoch = false;
      if (!boundsTok && ctx && ctx._fnStack && ctx._fnActStack &&
          ctx._fnStack.length > 0 && ctx._fnStack.length === ctx._fnActStack.length) {
        let curR = arrReg;
        const seenR = new Set();
        while (curR != null && !seenR.has(curR)) {
          seenR.add(curR);
          const rd = defs.get(curR);
          if (rd && rd.op === OP.COPY && rd.src != null) { curR = rd.src; continue; }
          break;
        }
        const rootDef = defs.get(curR);
        let invariant = !rootDef || rootDef.op === OP.PARAM;
        if (!invariant && rootDef && rootDef.op !== OP.PHI && blocks instanceof Map && blocks.size > 0) {
          const entryBlk = blocks.values().next().value;
          const entryHasPred = !!(entryBlk && Array.isArray(entryBlk.preds) && entryBlk.preds.length > 0);
          if (entryBlk && !entryHasPred && Array.isArray(entryBlk.instructions)) {
            for (let ii = 0; ii < entryBlk.instructions.length; ii++) {
              if (entryBlk.instructions[ii] && entryBlk.instructions[ii].dest === curR) {
                invariant = true;
                break;
              }
            }
          }
        }
        if (invariant && D.disjunctVariants(arrV).some((av) => {
          if (!av) return false;
          if (av.kind === D.V.OPAQUE && av.typeName === 'Array' && av.jsonDecoded && !av.domCell &&
              !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueArraySparseMutated))) {
            return true;
          }
          if (av.kind !== D.V.OBJECT || !av.objId) return false;
          const acv = D.overlayGet(st.heap, av.objId);
          if (!(acv && acv.kind === 'Array' && acv.fields && acv.fields.length &&
              !D.cellMeta(acv, 'hasDeletedProp') && !D.cellMeta(acv, 'hasHoles'))) return false;
          if (D.cellMeta(acv, 'lengthShrunk')) {
            if (!lenEpFresh) return false;
            summaryNeedsShrinkEpoch = true;
          }
          return true;
        })) {
          const curFn = ctx._fnStack[ctx._fnStack.length - 1];
          const actId = ctx._fnActStack[ctx._fnActStack.length - 1];
          if (curFn && actId != null) boundsTok = 'sreg:' + curFn.id + '#' + actId + ':' + curR;
        }
      }
      if (!boundsTok) return st;
      if (singleShrunk || summaryNeedsShrinkEpoch) boundsTok = boundsTok + '@se:' + curShrinkEp;
      const stamped = withNumericBoundsFacet(curIdxVal, 'inBoundsOf', boundsTok);
      if (stamped !== curIdxVal) {
        st = D.refineReg(st, idxReg, stamped);
        st = refineClosureCellIfRead(st, defs, idxReg, stamped);
      }
      if (singleDenseNonSummary) {
        const effLo = idxRange.lo + 1;
        const curLenRange = extractStrictNumRange(singleCell.fields.length);
        if (curLenRange && curLenRange.lo < effLo && effLo <= curLenRange.hi &&
            (singleCell.denseBounded || D.cellMeta(singleCell, 'any'))) {
          let nextLen = (effLo === curLenRange.hi && Number.isFinite(curLenRange.hi))
            ? D.concrete(effLo, 'number', singleCell.fields.length.provenance, singleCell.fields.length.labels)
            : D.interval(effLo, curLenRange.hi, singleCell.fields.length.provenance, singleCell.fields.length.labels, curLenRange.isInt);
          if (singleCell.fields.length.assumptionIds && singleCell.fields.length.assumptionIds.length > 0) {
            nextLen = D.withAssumptionIds(nextLen, singleCell.fields.length.assumptionIds);
          }
          st = applyDenseArrayLenLowerBound(st, singleObj, singleCell, effLo, nextLen);
        }
      }
      return st;
    };
    const lv0 = D.getReg(state, def.left);
    const rv0 = D.getReg(state, def.right);
    // Identify whichever side is a concrete numeric literal;
    // refine the OTHER side. When swapping, invert the
    // operator so the refinement remains semantically
    // `var OP literal`.
    let varReg, lit, effOp;
    if (rv0 && rv0.kind === D.V.CONCRETE && typeof rv0.value === 'number') {
      varReg = def.left;
      lit = rv0.value;
      effOp = op;
    } else if (lv0 && lv0.kind === D.V.CONCRETE && typeof lv0.value === 'number') {
      varReg = def.right;
      lit = lv0.value;
      // Invert: `lit < var` is equivalent to `var > lit`.
      effOp = { '<': '>', '<=': '>=', '>': '<', '>=': '<=' }[op];
    } else {
      // ECMA-262 §13.5.3 relational typeof narrowing (esbuild/Terser minifies
      // `typeof x !== "undefined"` to `typeof x < "u"` and `=== "undefined"` to `typeof x > "u"`).
      let strVarReg = null;
      let strLit = null;
      let strOp = null;
      if (rv0 && rv0.kind === D.V.CONCRETE && typeof rv0.value === 'string') {
        strVarReg = def.left; strLit = rv0.value; strOp = op;
      } else if (lv0 && lv0.kind === D.V.CONCRETE && typeof lv0.value === 'string') {
        strVarReg = def.right; strLit = lv0.value;
        strOp = { '<': '>', '<=': '>=', '>': '<', '>=': '<=' }[op];
      }
      if (strVarReg != null) {
        const tDef = defs.get(strVarReg);
        if (tDef && tDef.op === OP.UN_OP && tDef.operator === 'typeof') {
          const innerReg = tDef.operand;
          let innerVal = D.getReg(state, innerReg);
          if (innerVal) {
            const TYPEOF_NAMES = ['undefined', 'boolean', 'number', 'bigint', 'string', 'symbol', 'function', 'object'];
            const allowed = [];
            const excluded = [];
            for (let ti = 0; ti < TYPEOF_NAMES.length; ti++) {
              const tn = TYPEOF_NAMES[ti];
              const cmp = strOp === '<' ? (tn < strLit)
                : strOp === '<=' ? (tn <= strLit)
                : strOp === '>' ? (tn > strLit)
                : (tn >= strLit);
              if (cmp === taken) allowed.push(tn);
              else excluded.push(tn);
            }
            if (excluded.length > 0) {
              let refinedType = innerVal;
              if (allowed.length === 0) {
                refinedType = D.bottom();
              } else if (allowed.length === 1) {
                refinedType = D.refineByType(innerVal, allowed[0], db);
              } else {
                for (let ei = 0; ei < excluded.length; ei++) {
                  refinedType = D.refineNotByType(refinedType, excluded[ei], db);
                }
              }
              const innerBottom = !!(refinedType && refinedType.kind === D.V.BOTTOM);
              let promotedFacts = null;
              if (!innerBottom && allowed.length === 1 &&
                  (allowed[0] === 'string' || allowed[0] === 'number' || allowed[0] === 'boolean' ||
                   allowed[0] === 'bigint' || allowed[0] === 'symbol' || allowed[0] === 'undefined')) {
                let anyPromoted = false;
                const promotedVal = D.disjunctMap(refinedType, (vv) => {
                  if (!vv || vv.kind === D.V.BOTTOM || !vv.sanitizedFor || vv.sanitizedFor.size === 0) return vv;
                  let extra = null;
                  for (let si = 0; si < SPECIAL_KEY_NAMES.length; si++) {
                    const kn = SPECIAL_KEY_NAMES[si];
                    if (vv.sanitizedFor.has('!str:' + kn) && !vv.sanitizedFor.has('!' + kn)) {
                      if (!extra) extra = new Set(vv.sanitizedFor);
                      extra.add('!' + kn);
                    }
                  }
                  if (!extra) return vv;
                  anyPromoted = true;
                  return D.withSanitizedFor(vv, D.freezeSet(extra));
                });
                if (anyPromoted) {
                  refinedType = promotedVal;
                  const vs = D.disjunctVariants(refinedType);
                  for (let si = 0; si < SPECIAL_KEY_NAMES.length; si++) {
                    const fullTok = '!' + SPECIAL_KEY_NAMES[si];
                    if (vs.length > 0 && vs.every(vv => vv && vv.sanitizedFor && vv.sanitizedFor.has(fullTok))) {
                      if (!promotedFacts) promotedFacts = new Set();
                      promotedFacts.add(fullTok);
                    }
                  }
                }
              }
              if (refinedType !== innerVal) {
                state = D.refineReg(state, innerReg, refinedType);
                state = refineClosureCellIfRead(state, defs, innerReg, refinedType);
              }
              if (promotedFacts && promotedFacts.size > 0) {
                state = addGuardFacts(state, defs, innerReg, promotedFacts);
              }
              const strVal = D.getReg(state, strVarReg);
              if (strVal) {
                let refinedStr = strVal;
                if (allowed.length === 0 || innerBottom) {
                  refinedStr = D.bottom();
                } else {
                  for (let ei = 0; ei < excluded.length; ei++) {
                    refinedStr = D.refineNeq(refinedStr, excluded[ei]);
                  }
                }
                if (refinedStr !== strVal) {
                  state = D.refineReg(state, strVarReg, refinedStr);
                  state = refineClosureCellIfRead(state, defs, strVarReg, refinedStr);
                }
              }
              if (!innerBottom && allowed.length === 1 && allowed[0] === 'undefined') {
                const innerDef = defs.get(innerReg);
                if (innerDef && innerDef.op === OP.GET_INDEX) {
                  state = refineKeyNotInheritedSpecial(state, defs, innerDef.object, innerDef.key, ctx, true);
                }
              }
              return state;
            }
          }
        }
        return state;
      }
      // Relational narrowing against non-concrete numeric bounds (Intervals, OneOfs,
      // or numeric Disjuncts such as `l < arr.length` where `arr.length` is `0 | 1`).
      const numBoundsOf = (v) => {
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
      const lb = numBoundsOf(lv0);
      const rb = numBoundsOf(rv0);
      const activeOp = taken ? rangeOps[op].taken : rangeOps[op].notTaken;
      if (rb) {
        const bound = (activeOp === '<' || activeOp === '<=') ? rb.hi : rb.lo;
        if (Number.isFinite(bound)) {
          state = narrowDisjunctByProp(state, defs, blocks, def.left, (fv) => {
            const r = D.refineNumericRange(fv, activeOp, bound, false);
            return !(r && r.kind === D.V.BOTTOM);
          });
          const rL = D.refineNumericRange(lv0, activeOp, bound, false);
          if (rL !== lv0) {
            state = D.refineReg(state, def.left, rL);
            state = refineClosureCellIfRead(state, defs, def.left, rL);
          }
        }
      }
      if (lb) {
        const invOp = { '<': '>', '<=': '>=', '>': '<', '>=': '<=' }[activeOp];
        const bound = (invOp === '<' || invOp === '<=') ? lb.hi : lb.lo;
        if (Number.isFinite(bound)) {
          state = narrowDisjunctByProp(state, defs, blocks, def.right, (fv) => {
            const r = D.refineNumericRange(fv, invOp, bound, false);
            return !(r && r.kind === D.V.BOTTOM);
          });
          const rR = D.refineNumericRange(rv0, invOp, bound, false);
          if (rR !== rv0) {
            state = D.refineReg(state, def.right, rR);
            state = refineClosureCellIfRead(state, defs, def.right, rR);
          }
        }
      }
      // Relational bounds: `idx < len` (or `len > idx`) where `len` traces to
      // `arr.length` on a dense non-shrunk Array proves `0 <= idx < arr.length`
      // on the current branch (since `arr.length` is monotonically non-decreasing
      // whenever `!lengthShrunk`), and raises `arr.length`'s lower bound to `idx.lo + 1`.
      return stampIdxLtLenBounds(state);
    }
    const varValue = D.getReg(state, varReg);
    if (!varValue) return state;
    // Collection allowlist via `arr.indexOf(x) >= 0` / `arr.lastIndexOf(x) >= 0`
    // (or `> -1` / `!(< 0)` / `!(<= -1)`).
    const idxDef = defs.get(varReg);
    const indexInAllowlist =
      (effOp === '>=' && lit === 0 && taken) ||
      (effOp === '>' && lit === -1 && taken) ||
      (effOp === '<' && lit === 0 && !taken) ||
      (effOp === '<=' && lit === -1 && !taken);
    const indexNotInList =
      (effOp === '<' && lit === 0 && taken) ||
      (effOp === '<=' && lit === -1 && taken) ||
      (effOp === '>=' && lit === 0 && !taken) ||
      (effOp === '>' && lit === -1 && !taken);
    if ((indexInAllowlist || indexNotInList) && idxDef && idxDef.op === OP.CALL &&
        (idxDef.methodName === 'indexOf' || idxDef.methodName === 'lastIndexOf') &&
        idxDef.thisArg != null && idxDef.args && idxDef.args.length >= 1) {
      const allowed = (calleeIsUserFunction(state, idxDef) || builtinMethodTampered(ctx, state, idxDef) ||
          (indexNotInList && idxDef.args.length !== 1))
        ? null
        : extractExactConcreteCollectionValues(state, D.getReg(state, idxDef.thisArg), idxDef.methodName, indexNotInList);
      if (allowed !== null) {
        if (indexInAllowlist) {
          state = refineByConcreteAllowlist(state, defs, idxDef.args[0], allowed);
        } else {
          const facts = specialKeyFactsFromExcluded(allowed);
          if (facts) state = addGuardFacts(state, defs, idxDef.args[0], facts);
        }
      } else if (indexNotInList && idxDef.args.length === 1 &&
          !calleeIsUserFunction(state, idxDef) && !builtinMethodTampered(ctx, state, idxDef)) {
        const needle = D.getReg(state, idxDef.args[0]);
        if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
          state = refineArrayElementsExclude(state, D.getReg(state, idxDef.thisArg), needle.value);
          state = refineStringNotContains(state, defs, idxDef.thisArg, needle);
        }
      }
    }
    state = narrowDisjunctByProp(state, defs, blocks, varReg, (fv) => {
      const r = D.refineNumericRange(fv, effOp, lit, !taken);
      return !(r && r.kind === D.V.BOTTOM);
    });
    const refined = D.refineNumericRange(varValue, effOp, lit, !taken);
    if (refined === varValue) return stampIdxLtLenBounds(state);
    state = D.refineReg(state, varReg, refined);
    // When `n = arr.length` on an unescaped dense bounded-length array (e.g.
    // `Object.keys(obj)` with conditional keys) is narrowed to `>= newLo`
    // (such as `3 < n` inside `for (i = 0; i < n; i++)`), every index `< newLo`
    // is guaranteed in-bounds and no longer `maybeAbsent` on this branch.
    const newLo = refined.kind === D.V.CONCRETE && typeof refined.value === 'number'
      ? refined.value
      : (refined.kind === D.V.INTERVAL && typeof refined.lo === 'number' ? refined.lo : null);
    if (newLo !== null && Number.isInteger(newLo) && newLo > 0 && state.heap) {
      let lenDef = idxDef;
      const seenCopy = new Set();
      while (lenDef && lenDef.op === OP.COPY && !seenCopy.has(lenDef.src)) {
        seenCopy.add(lenDef.src);
        lenDef = defs.get(lenDef.src);
      }
      if (lenDef && lenDef.op === OP.GET_PROP && lenDef.propName === 'length' && lenDef.object != null) {
        const arrReg = lenDef.object;
        state = refineObjectKeysArgNonEmpty(state, defs, arrReg, blocks, db, ctx);
        const arrV = D.getReg(state, arrReg);
        if (arrV && arrV.kind === D.V.OBJECT && arrV.objId) {
          const ac = D.overlayGet(state.heap, arrV.objId);
          const escaped = !!(ctx && ctx._escapedObjIds && ctx._escapedObjIds.has(arrV.objId));
          if (ac && ac.kind === 'Array' && !ac.isSummary && ac.fields &&
              ac.fields.length && D.leq(varValue, ac.fields.length) && D.leq(ac.fields.length, varValue) &&
              !D.cellMeta(ac, 'hasDeletedProp') && !D.cellMeta(ac, 'hasHoles') &&
              ((ac.denseBounded && ac.maybeAbsentFields && ac.maybeAbsentFields.size > 0) ||
                (D.cellMeta(ac, 'any') && !D.leq(ac.fields.length, refined))) &&
              (!escaped || !isObjIdAliasedInState(state, arrV.objId, arrReg))) {
            state = applyDenseArrayLenLowerBound(state, arrV, ac, newLo, refined);
          }
        }
      }
    }
    return stampIdxLtLenBounds(state);
  }

  // --- equality / inequality refinement (+ typeof) ---
  const isEq  = (op === '===' || op === '==');
  const isNeq = (op === '!==' || op === '!=');
  if (!isEq && !isNeq) return state;

  const lv = D.getReg(state, def.left);
  const rv = D.getReg(state, def.right);
  // Same-origin check on a parsed URL: `u.origin === location.origin` /
  // `window.origin`. (A message event's `ev.origin` needs no refinement
  // here: the comparison's SMT formula lands in the path condition, and
  // the sink asks whether the path ENTAILS a trusted origin — see
  // sinks.isFromTrustedOrigin.)
  if ((isEq && taken) || (isNeq && !taken)) {
    const lDef = defs.get(def.left);
    const rDef = defs.get(def.right);
    const isSelfOriginDef = (sideDef) => {
      if (!sideDef) return false;
      if (sideDef.op === OP.GET_GLOBAL && sideDef.name === 'origin') return true;
      if (sideDef.op === OP.GET_PROP && sideDef.propName === 'origin') {
        const oVal = D.getReg(state, sideDef.object);
        if (oVal && (oVal.typeName === 'Location' || oVal.typeName === 'Window')) return true;
      }
      return false;
    };
    const checkSameOriginPair = (uSideDef, locSideDef) => {
      if (!uSideDef || uSideDef.op !== OP.GET_PROP || uSideDef.propName !== 'origin') return null;
      if (!isSelfOriginDef(locSideDef)) return null;
      const oVal = D.getReg(state, uSideDef.object);
      if (oVal && oVal.typeName === 'URL') {
        return refineUrlObjectSafeProtocol(state, defs, uSideDef.object, null, true);
      }
      return null;
    };
    const so = checkSameOriginPair(lDef, rDef) || checkSameOriginPair(rDef, lDef);
    if (so && so !== state) return so;

    // ECMA-262 §23.1.3.7: `t.filter(pred).length === t.length` (when neither
    // array was mutated after `filter()`) holds iff `t` has no holes and every
    // element of `t` satisfied `pred`. Narrow `t`'s elements to `keptElem`.
    if (ctx && ctx._filterMeta && state.heap &&
        lDef && lDef.op === OP.GET_PROP && lDef.propName === 'length' &&
        rDef && rDef.op === OP.GET_PROP && rDef.propName === 'length') {
      const tryNarrowFilterLen = (filtObjReg, srcObjReg) => {
        const fv = D.getReg(state, filtObjReg);
        const sv = D.getReg(state, srcObjReg);
        if (!fv || fv.kind !== D.V.OBJECT || !fv.objId ||
            !sv || sv.kind !== D.V.OBJECT || !sv.objId) return null;
        const fc = D.overlayGet(state.heap, fv.objId);
        const fm = fc ? ctx._filterMeta.get(fc) : null;
        if (!fm || fm.srcId !== sv.objId) return null;
        const sc = D.overlayGet(state.heap, sv.objId);
        if (!sc || sc !== fm.srcCell || !sc.fields) return null;
        const nextFields = Object.assign(Object.create(null), sc.fields);
        for (const k in nextFields) {
          if (k === 'length') continue;
          const idx = Number(k);
          if (Number.isInteger(idx) && idx >= 0 && String(idx) === k) {
            nextFields[k] = fm.keptElem;
          }
        }
        let nextSc = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nextFields) }));
        if (D.cellMeta(nextSc, 'any')) {
          nextSc = D.cellWithMeta(nextSc, 'any', fm.keptElem);
        }
        return D.withHeap(state, D.overlaySet(state.heap, sv.objId, nextSc));
      };
      const fnState = tryNarrowFilterLen(lDef.object, rDef.object) ||
        tryNarrowFilterLen(rDef.object, lDef.object);
      if (fnState) return fnState;
    }
  }

  // IEEE-754 strict self-inequality (`x !== x`, or `a !== e.data` where both
  // sides denote the exact same SSA register or same SMT source symbol):
  // in ECMAScript, `x !== x` holds if and only if `x` is `NaN`.
  if ((op === '!==' && taken) || (op === '===' && !taken)) {
    const sameReg = def.left === def.right || D.areSameValueRegs(ctx, state, def.left, def.right);
    const sameSym = !!(lv && rv && lv.formula && rv.formula &&
      lv.formula.symName && rv.formula.symName &&
      lv.formula.symName === rv.formula.symName &&
      lv.formula.expr === rv.formula.expr);
    if (sameReg || sameSym) {
      const nanVal = D.withSanitizedFor(
        D.concrete(NaN, 'number', (lv && lv.provenance) || null, lv && lv.labels),
        TF.NUM_ATOM
      );
      state = D.refineReg(state, def.left, nanVal);
      state = refineClosureCellIfRead(state, defs, def.left, nanVal);
      if (def.right !== def.left) {
        state = D.refineReg(state, def.right, nanVal);
        state = refineClosureCellIfRead(state, defs, def.right, nanVal);
      }
      return state;
    }
    if (state.dynIdx) {
      state = applySpecialStableInequality(state, defs, def.left, def.right, false);
    }
  }

  let varReg = null;
  let lit = undefined;
  if (lv && lv.kind === D.V.CONCRETE && isPrimitive(lv.value)) {
    varReg = def.right;
    lit = lv.value;
  } else if (rv && rv.kind === D.V.CONCRETE && isPrimitive(rv.value)) {
    varReg = def.left;
    lit = rv.value;
  } else {
    // ECMA-262 §7.2.15 / §9.3: Singleton identity narrowing for realm
    // intrinsics (`o === Object.prototype`, `c !== Object`), verified single-
    // allocation objects (`x !== SENTINEL`), and verified single-activation
    // closures (`y === helperFn` / `y !== helperFn`).
    const isVerifiedSingletonObj = (v) => !!(
      v && v.kind === D.V.OBJECT && v.objId && (
        v.objId.startsWith('builtin:') ||
        (ctx && ctx._singletonObjIds && ctx._singletonObjIds.has(v.objId) &&
         !(ctx._multiAllocObjIds && ctx._multiAllocObjIds.has(v.objId)))
      )
    );
    const isVerifiedSingletonFn = (v) => !!(
      v && v.kind === D.V.CLOSURE && v.fnCell &&
      ctx && ctx._singletonFnCells && ctx._singletonFnCells.has(v.fnCell) &&
      !(ctx._multiAllocFnCells && ctx._multiAllocFnCells.has(v.fnCell))
    );
    const isSingletonIdentity = (v) => !!(
      v && (
        isVerifiedSingletonObj(v) ||
        isVerifiedSingletonFn(v) ||
        (v.kind === D.V.OPAQUE && !v.typeNames && isGlobalCtorTypeName(v.typeName))
      )
    );
    const tryNarrowSingleton = (targetReg, targetVal, singVal) => {
      if (!targetVal || targetVal.kind !== D.V.DISJUNCT || !Array.isArray(targetVal.variants)) return state;
      const wantEq = isEq ? taken : !taken;
      const strict = (op === '===' || op === '!==');
      const isObj = singVal.kind === D.V.OBJECT;
      const isFn = singVal.kind === D.V.CLOSURE;
      const kept = [];
      for (let i = 0; i < targetVal.variants.length; i++) {
        const vv = targetVal.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (!wantEq) {
          const same = isObj
            ? (vv.kind === D.V.OBJECT && vv.objId === singVal.objId)
            : (isFn
              ? (vv.kind === D.V.CLOSURE && vv.fnCell === singVal.fnCell)
              : (vv.kind === D.V.OPAQUE && !vv.typeNames && vv.typeName === singVal.typeName));
          if (!same) kept.push(vv);
        } else if (strict) {
          if (isObj) {
            const cell = (vv.kind === D.V.OBJECT && vv.objId && state.heap)
              ? D.overlayGetStruct(state.heap, vv.objId) : null;
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              (vv.kind === D.V.OBJECT && vv.objId && vv.objId !== singVal.objId && !(cell && cell.kind === 'Proxy')) ||
              (vv.kind === D.V.OPAQUE && (vv.jsonDecoded || (vv.typeName && vv.typeName !== 'Object')));
            if (!disjoint) kept.push(vv);
          } else if (isFn) {
            const cell = (vv.kind === D.V.OBJECT && vv.objId && state.heap)
              ? D.overlayGetStruct(state.heap, vv.objId) : null;
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.BOUND_METHOD ||
              (vv.kind === D.V.OBJECT && !(cell && cell.kind === 'Proxy')) ||
              (vv.kind === D.V.CLOSURE && vv.fnCell && vv.fnCell !== singVal.fnCell) ||
              (vv.kind === D.V.OPAQUE && (vv.jsonDecoded || (vv.typeName && vv.typeName !== 'Function')));
            if (!disjoint) kept.push(vv);
          } else {
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              vv.kind === D.V.OBJECT ||
              (vv.kind === D.V.OPAQUE && (vv.jsonDecoded || (!vv.typeNames && vv.typeName &&
               vv.typeName !== singVal.typeName && vv.typeName !== 'Function')));
            if (!disjoint) kept.push(vv);
          }
        } else {
          kept.push(vv);
        }
      }
      if (kept.length === targetVal.variants.length) return state;
      const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
      const next = D.refineReg(state, targetReg, narrowed);
      return refineClosureCellIfRead(next, defs, targetReg, narrowed);
    };
    if (isSingletonIdentity(rv) && lv && lv.kind === D.V.DISJUNCT) {
      return tryNarrowSingleton(def.left, lv, rv);
    }
    if (isSingletonIdentity(lv) && rv && rv.kind === D.V.DISJUNCT) {
      return tryNarrowSingleton(def.right, rv, lv);
    }
    if ((op === '===' && taken) || (op === '!==' && !taken)) {
      const lVars = lv ? D.disjunctVariants(lv) : [];
      const rVars = rv ? D.disjunctVariants(rv) : [];
      if (lVars.length > 0 && rVars.length > 0) {
        const keptL = [];
        for (let i = 0; i < lVars.length; i++) {
          const av = lVars[i];
          if (!av || av.kind === D.V.BOTTOM) continue;
          let anyMatch = false;
          for (let j = 0; j < rVars.length; j++) {
            if (!strictEqVariantsDisjoint(av, rVars[j], state, ctx)) { anyMatch = true; break; }
          }
          if (anyMatch) keptL.push(av);
        }
        const keptR = [];
        for (let j = 0; j < rVars.length; j++) {
          const bv = rVars[j];
          if (!bv || bv.kind === D.V.BOTTOM) continue;
          let anyMatch = false;
          for (let i = 0; i < lVars.length; i++) {
            if (!strictEqVariantsDisjoint(lVars[i], bv, state, ctx)) { anyMatch = true; break; }
          }
          if (anyMatch) keptR.push(bv);
        }
        let nextSt = state;
        if (keptL.length < lVars.length) {
          const nl = keptL.length === 0 ? D.bottom() : D.disjunct(keptL, lv.provenance);
          nextSt = D.refineReg(nextSt, def.left, nl);
          nextSt = refineClosureCellIfRead(nextSt, defs, def.left, nl);
        }
        if (keptR.length < rVars.length) {
          const nr = keptR.length === 0 ? D.bottom() : D.disjunct(keptR, rv.provenance);
          nextSt = D.refineReg(nextSt, def.right, nr);
          nextSt = refineClosureCellIfRead(nextSt, defs, def.right, nr);
        }
        return nextSt;
      }
    }
    return state;
  }

  const varValue = D.getReg(state, varReg);
  if (!varValue) return state;

  // --- typeof refinement ---
  // `typeof x` always produces a string, so `==` and `===` against
  // a string literal are identical.
  const varDef = defs.get(varReg);
  // Collection allowlist via `arr.indexOf(x) !== -1` / `arr.lastIndexOf(x) !== -1`.
  if (varDef && varDef.op === OP.CALL &&
      (varDef.methodName === 'indexOf' || varDef.methodName === 'lastIndexOf') &&
      varDef.thisArg != null && varDef.args && varDef.args.length >= 1 &&
      lit === -1 && ((isNeq && taken) || (isEq && !taken))) {
    const allowed = (calleeIsUserFunction(state, varDef) || builtinMethodTampered(ctx, state, varDef))
      ? null
      : extractExactConcreteCollectionValues(state, D.getReg(state, varDef.thisArg), varDef.methodName);
    if (allowed !== null) {
      state = refineByConcreteAllowlist(state, defs, varDef.args[0], allowed);
    }
  }
  if (varDef && varDef.op === OP.UN_OP && varDef.operator === 'typeof' &&
      typeof lit === 'string') {
    const innerReg = varDef.operand;
    const innerValue = D.getReg(state, innerReg);
    const wantEq = (isEq && taken) || (isNeq && !taken);
    let innerBottom = false;
    if (innerValue) {
      let refined = wantEq
        ? D.refineByType(innerValue, lit, db)
        : D.refineNotByType(innerValue, lit, db);
      if (refined && refined.kind === D.V.BOTTOM) innerBottom = true;
      let promotedFacts = null;
      if (!innerBottom && wantEq &&
          (lit === 'string' || lit === 'number' || lit === 'boolean' ||
           lit === 'bigint' || lit === 'symbol' || lit === 'undefined')) {
        // ECMA-262 §13.5.3 + §7.2.15: once `x` is proven primitive (e.g.
        // `typeof x === 'string'`), a prior strict inequality `x !== K`
        // (`!str:K`) rules out `ToPropertyKey(x) === K` completely (`!K`).
        let anyPromoted = false;
        const promotedVal = D.disjunctMap(refined, (vv) => {
          if (!vv || vv.kind === D.V.BOTTOM || !vv.sanitizedFor || vv.sanitizedFor.size === 0) return vv;
          let extra = null;
          for (let si = 0; si < SPECIAL_KEY_NAMES.length; si++) {
            const kn = SPECIAL_KEY_NAMES[si];
            if (vv.sanitizedFor.has('!str:' + kn) && !vv.sanitizedFor.has('!' + kn)) {
              if (!extra) extra = new Set(vv.sanitizedFor);
              extra.add('!' + kn);
            }
          }
          if (!extra) return vv;
          anyPromoted = true;
          return D.withSanitizedFor(vv, D.freezeSet(extra));
        });
        if (anyPromoted) {
          refined = promotedVal;
          const vs = D.disjunctVariants(refined);
          for (let si = 0; si < SPECIAL_KEY_NAMES.length; si++) {
            const fullTok = '!' + SPECIAL_KEY_NAMES[si];
            if (vs.length > 0 && vs.every(vv => vv && vv.sanitizedFor && vv.sanitizedFor.has(fullTok))) {
              if (!promotedFacts) promotedFacts = new Set();
              promotedFacts.add(fullTok);
            }
          }
        }
      }
      if (refined !== innerValue) {
        state = D.refineReg(state, innerReg, refined);
        state = refineClosureCellIfRead(state, defs, innerReg, refined);
      }
      if (promotedFacts && promotedFacts.size > 0) {
        state = addGuardFacts(state, defs, innerReg, promotedFacts);
      }
    }
    if (varValue) {
      let refinedVar = innerBottom
        ? D.bottom()
        : (wantEq ? D.refineEq(varValue, lit) : D.refineNeq(varValue, lit));
      if (!innerBottom && wantEq && refinedVar &&
          (refinedVar.kind === D.V.OPAQUE || refinedVar.kind === D.V.TOP)) {
        let c = D.concrete(lit, 'string', refinedVar.provenance, refinedVar.labels);
        if (refinedVar.formula) c = D.withFormula(c, refinedVar.formula);
        if (refinedVar.assumptionIds && refinedVar.assumptionIds.length > 0) {
          c = D.withAssumptionIds(c, refinedVar.assumptionIds);
        }
        refinedVar = c;
      }
      if (refinedVar !== varValue) {
        state = D.refineReg(state, varReg, refinedVar);
        state = refineClosureCellIfRead(state, defs, varReg, refinedVar);
      }
    }
    if (wantEq && lit === 'undefined' && !innerBottom) {
      const innerDef = defs.get(innerReg);
      if (innerDef && innerDef.op === OP.GET_INDEX) {
        state = refineKeyNotInheritedSpecial(state, defs, innerDef.object, innerDef.key, ctx, true);
      }
    }
    return state;
  }

  // --- URL.protocol / URL.origin safe-scheme refinement ---
  if (varDef && varDef.op === OP.GET_PROP &&
      typeof lit === 'string' && ((isEq && taken) || (isNeq && !taken))) {
    if (varDef.propName === 'protocol' && (lit === 'https:' || lit === 'http:')) {
      state = refineUrlObjectSafeProtocol(state, defs, varDef.object, lit, false);
    } else if (varDef.propName === 'origin' && /^https?:\/\/[^/?#]+$/i.test(lit)) {
      state = refineUrlObjectSafeProtocol(state, defs, varDef.object, null, true);
    }
  }

  // Dictionary exact-value allowlist: `if (OK[k] === true)` / `if (OK[k] === 1)`
  // (primitive equality excludes Object.prototype function methods).
  if (varDef && varDef.op === OP.GET_INDEX &&
      op === '===' && taken && lit !== undefined) {
    const allowedKeys = extractExactConcreteObjectKeys(
      state, D.getReg(state, varDef.object), { equalsLit: lit, includeProto: false, includeCustomProto: true }
    );
    if (allowedKeys !== null) {
      state = refineByConcreteAllowlist(state, defs, varDef.key, allowedKeys, { coerceToString: true });
    }
  }
  if (varDef && varDef.op === OP.GET_INDEX &&
      ((isEq && taken) || (isNeq && !taken)) &&
      (lit === undefined || lit === null)) {
    const strictUndef = (op === '===' || op === '!==') && lit === undefined;
    state = refineKeyNotInheritedSpecial(state, defs, varDef.object, varDef.key, ctx, strictUndef);
  }

  // Loose equality against `null` / `undefined` (`x != null`, `x == undefined`)
  // has exact, coercion-free semantics in ECMA-262 §7.2.14 (+ Annex B §B.3.6.2
  // for `document.all` / `HTMLAllCollection`): `x == null` iff `x` is `null`,
  // `undefined`, or an `[[IsHTMLDDA]]` object.
  if ((op === '==' || op === '!=') && (lit === null || lit === undefined)) {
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
  //      delegates directly to `===` / `!==` with zero coercion.
  //   2. On the NEGATED branch (`!(x == lit)` / `x != lit`) for any non-NaN
  //      primitive `lit`, `x === lit` is impossible (since `lit == lit` is true),
  //      so `D.refineNeq` and negative key facts (`!__proto__`, etc.) are sound
  //      even for untyped operands.
  let looseAllSameType = false;
  if (op !== '===' && op !== '!==') {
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
    looseAllSameType = !!(varValue && varValue.kind !== D.V.BOTTOM &&
      D.disjunctVariants(varValue).every(sameTypeAsLit));
    if (!looseAllSameType) {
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
      return state;
    }
  }

  // Case-folding / whitespace-trimming equality refinement on finite string
  // sets: `if (k.toLowerCase() === 'x-client') return k;` narrows `k` from
  // `OneOf('X-Client', 'common', ...)` to `'X-Client'` on the true branch
  // (and excludes `'X-Client'` on the false branch).
  if (typeof lit === 'string' && varDef && varDef.op === OP.CALL &&
      varDef.thisArg != null &&
      (varDef.methodName === 'toLowerCase' || varDef.methodName === 'toUpperCase' ||
       varDef.methodName === 'trim' || varDef.methodName === 'trimStart' ||
       varDef.methodName === 'trimLeft' || varDef.methodName === 'trimEnd' ||
       varDef.methodName === 'trimRight') &&
      !calleeIsUserFunction(state, varDef) && !builtinMethodTampered(ctx, state, varDef)) {
    const srcReg = varDef.thisArg;
    const srcVal = D.getReg(state, srcReg);
    if (srcVal) {
      const wantMatch = (isEq && taken) || (isNeq && !taken);
      const transform = (s) => {
        switch (varDef.methodName) {
          case 'toLowerCase': return s.toLowerCase();
          case 'toUpperCase': return s.toUpperCase();
          case 'trim': return s.trim();
          case 'trimStart':
          case 'trimLeft': return s.trimStart();
          case 'trimEnd':
          case 'trimRight': return s.trimEnd();
          default: return s;
        }
      };
      const filterStrVal = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return D.bottom();
        if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
          return (transform(v.value) === lit) === wantMatch ? v : D.bottom();
        }
        if (v.kind === D.V.ONE_OF && v.typeName === 'string') {
          const kept = v.values.filter(s => typeof s === 'string' && (transform(s) === lit) === wantMatch);
          if (kept.length === 0) return D.bottom();
          if (kept.length === v.values.length) return v;
          let narrowed = kept.length === 1
            ? D.concrete(kept[0], 'string', v.provenance, v.labels)
            : D.oneOf(kept, 'string', v.provenance, v.labels);
          if (v.formula) narrowed = D.withFormula(narrowed, v.formula);
          if (v.assumptionIds && v.assumptionIds.length > 0) narrowed = D.withAssumptionIds(narrowed, v.assumptionIds);
          if (v.sanitizedFor && narrowed.labels && narrowed.labels.size > 0) narrowed = D.withSanitizedFor(narrowed, v.sanitizedFor);
          return narrowed;
        }
        return v;
      };
      let refinedSrc = srcVal;
      if (srcVal.kind === D.V.CONCRETE || srcVal.kind === D.V.ONE_OF) {
        refinedSrc = filterStrVal(srcVal);
      } else if (srcVal.kind === D.V.DISJUNCT) {
        let acc = D.bottom();
        let changed = false;
        for (let vi = 0; vi < srcVal.variants.length; vi++) {
          const vv = srcVal.variants[vi];
          const fv = filterStrVal(vv);
          if (fv !== vv) changed = true;
          if (fv && fv.kind !== D.V.BOTTOM) acc = D.join(acc, fv);
        }
        if (changed) refinedSrc = acc;
      }
      if (refinedSrc !== srcVal) {
        state = D.refineReg(state, srcReg, refinedSrc);
        state = refineClosureCellIfRead(state, defs, srcReg, refinedSrc);
      }
      if ((varDef.methodName === 'toLowerCase' || varDef.methodName === 'toUpperCase') &&
          isStringReceiver(refinedSrc)) {
        const isLower = varDef.methodName === 'toLowerCase';
        const canonical = isLower ? lit.toLowerCase() : lit.toUpperCase();
        if (wantMatch) {
          if (canonical !== lit) {
            state = D.refineReg(state, srcReg, D.bottom());
            state = refineClosureCellIfRead(state, defs, srcReg, D.bottom());
          } else if (/^[\x00-\x7f]*$/.test(lit)) {
            // Exact Unicode case-folding preimage check across U+0000..U+10FFFF:
            //   - toLowerCase(): only U+212A (Kelvin sign) maps non-ASCII -> 'k'.
            //   - toUpperCase(): only U+00DF ('SS'), U+0131 ('I'), U+017F ('S'),
            //     and U+FB00..U+FB06 ('FF','FI','FL','FFI','FFL','ST') map non-ASCII -> ASCII.
            // For every other ASCII literal, every ECMAScript string satisfying
            // `s[method]() === lit` is an ASCII case-variant of `lit`, sharing
            // identical CHAR_TOKENS, WS_CHARS, numeric, and case-insensitive URL DFA states.
            const pureAsciiPreimage = isLower
              ? lit.indexOf('k') === -1
              : (lit.indexOf('I') === -1 && lit.indexOf('S') === -1 &&
                 lit.indexOf('FF') === -1 && lit.indexOf('FI') === -1 &&
                 lit.indexOf('FL') === -1 && lit.indexOf('ST') === -1);
            if (pureAsciiPreimage) {
              const litFacts = TF.factsFromLiterals([lit]);
              if (litFacts) state = addGuardFacts(state, defs, srcReg, litFacts);
            }
          }
        } else if (canonical === lit) {
          const sf = SPECIAL_KEY_FACT_SETS.get(lit.toLowerCase());
          if (sf && lit === lit.toLowerCase() && isLower) {
            state = addGuardFacts(state, defs, srcReg, sf);
          } else if (sf && lit === lit.toUpperCase() && !isLower) {
            state = addGuardFacts(state, defs, srcReg, sf);
          }
        }
      }
    }
  }

  // Discriminated-union narrowing (`if (c.type === "normal")`, `if (ev.kind !== "err")`,
  // `if (0 === t)` where `t = !!e && e.length`): when comparing a property of a Disjunct
  // of heap Objects against a concrete primitive literal with `===` / `!==`, drop any
  // Object variant whose own or inherited field is refuted by the comparison so downstream
  // reads (`c.arg`, `ev.payload`, `0 in e`) see only the matching union member(s).
  {
    const wantEqDisj = (isEq && taken) || (isNeq && !taken);
    state = narrowDisjunctByProp(state, defs, blocks, varReg, (fv) => {
      const r = wantEqDisj ? D.refineEq(fv, lit) : D.refineNeq(fv, lit);
      return !(r && r.kind === D.V.BOTTOM);
    });
  }

  let refined;
  const wantEq = isEq ? taken : !taken;
  if (wantEq) {
    refined = D.refineEq(varValue, lit);
    if ((op === '===' || op === '!==' || looseAllSameType) && refined && refined.kind !== D.V.BOTTOM &&
        !(typeof lit === 'number' && (lit === 0 || Number.isNaN(lit)))) {
      const litType = lit === null ? 'null' : (lit === undefined ? 'undefined' : typeof lit);
      const narrowStrictAtom = (v) => {
        if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF) return v;
        if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
          return D.bottom();
        }
        if (v.kind === D.V.INTERVAL) {
          if (typeof lit !== 'number') return D.bottom();
          if (lit < v.lo || lit > v.hi) return D.bottom();
          if (v.isInt !== false && !Number.isInteger(lit)) return D.bottom();
        } else if (v.kind === D.V.STR_PATTERN) {
          if (typeof lit !== 'string') return D.bottom();
          if (v.prefix && !lit.startsWith(v.prefix)) return D.bottom();
          if (v.suffix && !lit.endsWith(v.suffix)) return D.bottom();
          if (v.prefix && v.suffix && lit.length < v.prefix.length + v.suffix.length) return D.bottom();
          if (v.sanitizedFor && v.sanitizedFor.has('!' + lit)) return D.bottom();
        } else if (v.kind === D.V.OPAQUE) {
          if (v.typeName) {
            const tn = v.typeName;
            if (tn === 'String' || tn === 'string') { if (litType !== 'string') return D.bottom(); }
            else if (tn === 'Number' || tn === 'number') { if (litType !== 'number') return D.bottom(); }
            else if (tn === 'Boolean' || tn === 'boolean') { if (litType !== 'boolean') return D.bottom(); }
            else if (tn === 'BigInt' || tn === 'bigint') { if (litType !== 'bigint') return D.bottom(); }
            else if (tn === 'Symbol' || tn === 'symbol') { if (litType !== 'symbol') return D.bottom(); }
            else if (tn === 'undefined') { if (litType !== 'undefined') return D.bottom(); }
            else if (tn === 'null') { if (litType !== 'null') return D.bottom(); }
            else { return D.bottom(); }
          }
          if (typeof lit === 'string') {
            if (v.sanitizedFor && v.sanitizedFor.has('!' + lit)) return D.bottom();
            if (v.strPattern) {
              const sp = v.strPattern;
              if (sp.prefix && !lit.startsWith(sp.prefix)) return D.bottom();
              if (sp.suffix && !lit.endsWith(sp.suffix)) return D.bottom();
              if (sp.exactLength !== undefined && lit.length !== sp.exactLength) return D.bottom();
              if (sp.minLength !== undefined && lit.length < sp.minLength) return D.bottom();
              if (sp.maxLength !== undefined && lit.length > sp.maxLength) return D.bottom();
            }
          }
        } else if (v.kind !== D.V.TOP) {
          return v;
        }
        // Tainted string values (`labels.size > 0`) stay `Opaque('String')` with an
        // exact-length `strPattern` (`{ prefix: lit, suffix: '', exactLength: lit.length }`)
        // so property lookups and strict comparisons know the exact key without
        // collapsing opaque source flows via `factsFromLiterals` at taint sinks.
        if (typeof lit === 'string' && v.labels && v.labels.size > 0) {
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
          if (v._via && v._via.length > 0) extra._via = v._via;
          if (v._keySourceSym) extra._keySourceSym = v._keySourceSym;
          return Object.freeze(Object.assign({}, o, extra));
        }
        let c = D.concrete(lit, litType === 'null' || litType === 'undefined' ? undefined : litType, v.provenance, v.labels);
        if (v.formula) c = D.withFormula(c, v.formula);
        if (v.assumptionIds && v.assumptionIds.length > 0) c = D.withAssumptionIds(c, v.assumptionIds);
        if (v.sanitizedFor && c.labels && c.labels.size > 0) {
          c = D.withSanitizedFor(c, v.sanitizedFor);
        }
        if (v._via && v._via.length > 0) c = D.withVia(c, v._via);
        if (v._keySourceSym) c = Object.freeze(Object.assign({}, c, { _keySourceSym: v._keySourceSym }));
        return c;
      };
      if (refined.kind === D.V.DISJUNCT && Array.isArray(refined.variants)) {
        let acc = D.bottom();
        let changed = false;
        for (let vi = 0; vi < refined.variants.length; vi++) {
          const vv = refined.variants[vi];
          const nv = narrowStrictAtom(vv);
          if (nv !== vv) changed = true;
          if (nv && nv.kind !== D.V.BOTTOM) acc = D.join(acc, nv);
        }
        if (changed) refined = acc;
      } else {
        const nv = narrowStrictAtom(refined);
        if (nv !== refined) refined = nv;
      }
    }
    // When `varValue` was a nullable `Disjunct` (e.g. `URLSearchParams.get`,
    // `Storage.getItem`), `buildBinOpFormula` omitted the comparison formula
    // because of `null`. Now that equality with non-nullish `lit` holds,
    // conjoin `fv === lit` into `state.path` so downstream SMT guards & PoCs
    // retain the constraint.
    if (varValue && varValue.kind === D.V.DISJUNCT &&
        lit !== null && lit !== undefined &&
        !(typeof lit === 'number' && !Number.isFinite(lit)) &&
        varValue.variants.some(vv => vv && vv.kind === D.V.CONCRETE &&
          (vv.value === null || vv.value === undefined))) {
      const matching = [];
      for (let vi = 0; vi < varValue.variants.length; vi++) {
        const vv = varValue.variants[vi];
        if (!vv || (vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined))) continue;
        const r = D.refineEq(vv, lit);
        if (r && r.kind !== D.V.BOTTOM) matching.push(vv);
      }
      if (matching.length === 1 && matching[0].formula && !matching[0].formula.incompatible) {
        const eqF = SMT.mkCmp('===', matching[0].formula, SMT.mkConst(lit));
        if (eqF && !eqF.incompatible) {
          state = D.withPath(state, state.path ? SMT.mkAnd(state.path, eqF) : eqF);
        }
      }
    }
  } else {
    refined = D.refineNeq(varValue, lit);
    if ((op === '===' || op === '!==' || looseAllSameType) && typeof lit === 'string' && refined && refined.kind !== D.V.BOTTOM) {
      const matchesExactLit = (v) => !!(v && v.kind === D.V.OPAQUE && v.strPattern &&
        typeof v.strPattern.exactLength === 'number' &&
        v.strPattern.exactLength === lit.length &&
        ((v.strPattern.prefix || '').length === lit.length ? (v.strPattern.prefix || '') === lit :
         (v.strPattern.suffix || '').length === lit.length && (v.strPattern.suffix || '') === lit));
      if (refined.kind === D.V.DISJUNCT && Array.isArray(refined.variants)) {
        const kept = refined.variants.filter(v => !matchesExactLit(v));
        if (kept.length !== refined.variants.length) {
          refined = kept.length === 0 ? D.bottom() : D.disjunct(kept, refined.provenance);
        }
      } else if (matchesExactLit(refined)) {
        refined = D.bottom();
      }
    }
  }
  if (refined !== varValue) {
    state = D.refineReg(state, varReg, refined);
    state = refineClosureCellIfRead(state, defs, varReg, refined);
  }
  if (typeof lit === 'string' && refined && refined.kind !== D.V.BOTTOM) {
    let curInner = peelStringIdentityReg(state, defs, varReg);
    const eqSeen = new Set([varReg]);
    while (curInner != null && !eqSeen.has(curInner)) {
      eqSeen.add(curInner);
      const iv = D.getReg(state, curInner);
      if (iv && iv.kind !== D.V.BOTTOM) {
        const nextIv = wantEq ? D.refineEq(iv, lit, db) : D.refineNeq(iv, lit);
        if (nextIv !== iv) {
          state = D.refineReg(state, curInner, nextIv);
          state = refineClosureCellIfRead(state, defs, curInner, nextIv);
        }
        if (nextIv && nextIv.kind === D.V.BOTTOM) return state;
      }
      curInner = peelStringIdentityReg(state, defs, curInner);
    }
  }
  const specialFact = (!wantEq && typeof lit === 'string') ? SPECIAL_KEY_FACT_SETS.get(lit) : null;
  if (specialFact && refined && refined.kind !== D.V.BOTTOM) {
    // ECMA-262 §7.2.15 vs §7.1.19: strict inequality `k !== '__proto__'` only
    // rules out `ToPropertyKey(k) === '__proto__'` when `k` is provably a
    // primitive (an Array/Object such as `['__proto__']` satisfies strict
    // `k !== '__proto__'` yet coerces to `'__proto__'` in `obj[k]`, CVE-2026-26021).
    const isDefinitelyPrimitiveKey = (kv) => {
      if (!kv || kv.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(kv);
      if (vs.length === 0) return false;
      for (let vi = 0; vi < vs.length; vi++) {
        const vv = vs[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind === D.V.CONCRETE) {
          if (vv.value === null || typeof vv.value !== 'object') continue;
          return false;
        }
        if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
        if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
            vv.values.every(x => x === null || typeof x !== 'object')) {
          continue;
        }
        if (vv.kind === D.V.OPAQUE &&
            (vv.typeName === 'String' || vv.typeName === 'Number' || vv.typeName === 'Boolean' ||
             vv.typeName === 'BigInt' || vv.typeName === 'Symbol')) {
          continue;
        }
        return false;
      }
      return true;
    };
    const isStrictCmp = op === '===' || op === '!==';
    if (!isStrictCmp || isDefinitelyPrimitiveKey(refined)) {
      state = addGuardFacts(state, defs, varReg, specialFact);
    } else {
      const strFact = SPECIAL_STR_KEY_FACT_SETS.get(lit);
      if (strFact) state = addGuardFacts(state, defs, varReg, strFact);
    }
  } else if (!wantEq && refined && refined.kind !== D.V.BOTTOM && (op === '===' || op === '!==') &&
      ((typeof lit === 'string' && lit.length === 1) || (typeof lit === 'number' && Number.isInteger(lit)))) {
    const rDef = defs.get(varReg);
    const isPrimitiveStringVal = (sv) => {
      if (!sv || sv.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(sv);
      if (vs.length === 0) return false;
      for (let vi = 0; vi < vs.length; vi++) {
        const vv = vs[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
        if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') continue;
        if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
            vv.values.every(x => typeof x === 'string')) continue;
        return false;
      }
      return true;
    };
    if (typeof lit === 'string' && lit.length === 1 && TF.CHAR_TOKENS.indexOf(lit) !== -1 && rDef) {
      const isSingleCharStr =
        (rDef.op === OP.CALL && (rDef.methodName === 'charAt' || rDef.methodName === 'at') &&
          rDef.thisArg != null && !calleeIsUserFunction(state, rDef) && !builtinMethodTampered(ctx, state, rDef) &&
          isPrimitiveStringVal(D.getReg(state, rDef.thisArg))) ||
        (rDef.op === OP.GET_INDEX && rDef.object != null &&
          isPrimitiveStringVal(D.getReg(state, rDef.object)));
      if (isSingleCharStr) {
        state = addGuardFacts(state, defs, varReg, TF.closeAtom([TF.charToken(lit)]));
      }
    } else if (typeof lit === 'number' && Number.isInteger(lit) && lit >= 0 && lit <= 0xFFFF &&
        rDef && rDef.op === OP.CALL && (rDef.methodName === 'charCodeAt' || rDef.methodName === 'codePointAt') &&
        rDef.thisArg != null && !calleeIsUserFunction(state, rDef) && !builtinMethodTampered(ctx, state, rDef) &&
        isPrimitiveStringVal(D.getReg(state, rDef.thisArg))) {
      const ch = String.fromCharCode(lit);
      if (TF.CHAR_TOKENS.indexOf(ch) !== -1) {
        const curV = D.getReg(state, varReg);
        if (curV && curV.kind !== D.V.BOTTOM) {
          const tok = TF.charToken(ch);
          const nextV = D.disjunctMap(curV, (vv) => {
            if (!vv || vv.kind === D.V.BOTTOM) return vv;
            const merged = vv.sanitizedFor ? D.freezeSet([...vv.sanitizedFor, tok]) : D.freezeSet([tok]);
            return D.withSanitizedFor(vv, merged);
          });
          state = D.refineReg(state, varReg, nextV);
        }
      }
    }
  } else if (wantEq && typeof lit === 'string' && lit.length === 1 && (op === '===' || op === '==')) {
    const cDef = defs.get(varReg);
    if (cDef && cDef.op === OP.CALL && (cDef.methodName === 'charAt' || cDef.methodName === 'at') &&
        cDef.thisArg != null && Array.isArray(cDef.args) && cDef.args.length >= 1 &&
        !calleeIsUserFunction(state, cDef) && !builtinMethodTampered(ctx, state, cDef)) {
      const idxReg = cDef.args[0];
      const idxVal = D.getReg(state, idxReg);
      let isFirstChar = !!(idxVal && idxVal.kind === D.V.CONCRETE && idxVal.value === 0);
      let isLastChar = !!(cDef.methodName === 'at' && idxVal && idxVal.kind === D.V.CONCRETE && idxVal.value === -1);
      if (!isFirstChar && !isLastChar && cDef.methodName === 'charAt') {
        const idxDef = defs.get(idxReg);
        if (idxDef && idxDef.op === OP.BIN_OP && idxDef.operator === '-') {
          const rhsV = D.getReg(state, idxDef.right);
          const lhsDef = defs.get(idxDef.left);
          if (rhsV && rhsV.kind === D.V.CONCRETE && rhsV.value === 1 &&
              lhsDef && lhsDef.op === OP.GET_PROP && lhsDef.propName === 'length' &&
              lhsDef.object === cDef.thisArg) {
            isLastChar = true;
          }
        }
      }
      if (isFirstChar || isLastChar) {
        const sReg = cDef.thisArg;
        const sVal = D.getReg(state, sReg);
        const refineStrEdge = (vv) => {
          if (!vv || vv.kind === D.V.BOTTOM) return vv;
          if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') {
            if (isFirstChar) return vv.value.charAt(0) === lit ? vv : D.bottom();
            return vv.value.length > 0 && vv.value.charAt(vv.value.length - 1) === lit ? vv : D.bottom();
          }
          if (vv.kind === D.V.ONE_OF && vv.typeName === 'string' && Array.isArray(vv.values)) {
            const kept = vv.values.filter(x => typeof x === 'string' &&
              (isFirstChar ? x.charAt(0) === lit : (x.length > 0 && x.charAt(x.length - 1) === lit)));
            if (kept.length === 0) return D.bottom();
            if (kept.length === vv.values.length) return vv;
            return kept.length === 1 ? D.concrete(kept[0], 'string', vv.provenance, vv.labels, vv.assumptionIds) : D.oneOf(kept, 'string', vv.provenance, vv.labels);
          }
          if (vv.kind === D.V.OPAQUE && (!vv.typeName || vv.typeName === 'String' || vv.typeName === 'string')) {
            const oldSp = vv.strPattern;
            let pre = (oldSp && oldSp.prefix) || '';
            let suf = (oldSp && oldSp.suffix) || '';
            if (isFirstChar) {
              if (pre.length > 0) {
                if (pre.charAt(0) !== lit) return D.bottom();
              } else {
                pre = lit;
              }
            } else {
              if (suf.length > 0) {
                if (suf.charAt(suf.length - 1) !== lit) return D.bottom();
              } else {
                suf = lit;
              }
            }
            if (oldSp && pre === (oldSp.prefix || '') && suf === (oldSp.suffix || '')) return vv;
            const nextSp = oldSp && typeof oldSp.exactLength === 'number'
              ? Object.freeze({ prefix: pre, suffix: suf, exactLength: oldSp.exactLength })
              : Object.freeze({ prefix: pre, suffix: suf });
            const copy = Object.assign({}, vv, { typeName: 'String', strPattern: nextSp });
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            return Object.freeze(copy);
          }
          return vv;
        };
        if (sVal && sVal.kind !== D.V.BOTTOM) {
          const nextS = sVal.kind === D.V.DISJUNCT ? D.disjunctMap(sVal, refineStrEdge) : refineStrEdge(sVal);
          if (nextS !== sVal) {
            state = D.refineReg(state, sReg, nextS);
            state = refineClosureCellIfRead(state, defs, sReg, nextS);
          }
        }
      }
    }
  } else if (typeof lit === 'string' && lit.startsWith('[object ') && lit.endsWith(']')) {
    const peelCopyLocal = (dMap, reg) => {
      let r = reg;
      const seen = new Set();
      while (r != null && !seen.has(r)) {
        seen.add(r);
        const d = dMap && dMap.get(r);
        if (d && d.op === OP.COPY && d.src != null) { r = d.src; continue; }
        break;
      }
      return r;
    };
    const isObjToStringBound = (v) => !!(v && v.kind === D.V.BOUND_METHOD &&
      v.ownerType === 'Object' && v.methodName === 'toString');
    const resolveToStringTargetReg = () => {
      const rootReg = peelCopyLocal(defs, varReg);
      const callDef = defs.get(rootReg);
      if (!callDef || callDef.op !== OP.CALL || !callDef.args || callDef.args.length < 1) return null;
      if (callDef.methodName === 'call' && callDef.thisArg != null &&
          !calleeIsUserFunction(state, callDef) && !builtinMethodTampered(ctx, state, callDef)) {
        const fnVal = D.getReg(state, callDef.thisArg);
        if (isObjToStringBound(fnVal)) return callDef.args[0];
        return null;
      }
      if (callDef.methodName || callDef.callee == null || !ctx || !ctx.module) return null;
      if (ctx._tamperedMethodNames && ctx._tamperedMethodNames.has('call')) return null;
      const fpCell = state && state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
      if (fpCell && ((fpCell.fields && Object.prototype.hasOwnProperty.call(fpCell.fields, 'call')) ||
          (fpCell.getters && Object.prototype.hasOwnProperty.call(fpCell.getters, 'call')) ||
          (fpCell.deleted && fpCell.deleted.has('call')) ||
          (D.cellMeta(fpCell, 'computedWrite') &&
            !D.keyValueExcludesProp(D.cellMeta(fpCell, 'computedWriteKey'), 'call', '!call')) ||
          D.cellMeta(fpCell, 'any'))) {
        return null;
      }
      const calleeVal = D.getReg(state, callDef.callee);
      if (!calleeVal || calleeVal.kind === D.V.BOTTOM) return null;
      const calleeVars = D.disjunctVariants(calleeVal);
      if (calleeVars.length === 0) return null;
      let agreedParamIdx = -1;
      for (let vi = 0; vi < calleeVars.length; vi++) {
        const cv = calleeVars[vi];
        if (!cv || cv.kind !== D.V.CLOSURE || !cv.functionId) return null;
        const fn = lookupModuleFn(ctx, cv.functionId);
        if (!fn || fn.isAsync || fn.isGenerator || !fn.cfg || !fn.cfg.blocks ||
            fn.cfg.blocks.size === 0 || fn.cfg.blocks.size > 4 || !Array.isArray(fn.params)) {
          return null;
        }
        const fnDefs = fn._defs || (() => {
          const m = new Map();
          for (const [, blk] of fn.cfg.blocks) {
            if (!blk || !Array.isArray(blk.instructions)) continue;
            for (let ii = 0; ii < blk.instructions.length; ii++) {
              const ins = blk.instructions[ii];
              if (ins && ins.dest != null) m.set(ins.dest, ins);
            }
          }
          return m;
        })();
        let retCount = 0;
        for (const [, blk] of fn.cfg.blocks) {
          if (!blk) continue;
          const instrs = blk.instructions || [];
          for (let ii = 0; ii < instrs.length; ii++) {
            const ins = instrs[ii];
            if (!ins) continue;
            if (ins.op !== OP.COPY && ins.op !== OP.GET_PROP && ins.op !== OP.LOAD_CELL &&
                ins.op !== OP.GET_GLOBAL && ins.op !== OP.CALL) {
              return null;
            }
            if (ins.op === OP.CALL && ins.methodName !== 'call') return null;
          }
          const term = blk.terminator;
          if (!term || term.op !== OP.RETURN) continue;
          retCount++;
          const retReg = peelCopyLocal(fnDefs, term.value);
          const innerCall = fnDefs.get(retReg);
          if (!innerCall || innerCall.op !== OP.CALL || innerCall.methodName !== 'call' ||
              innerCall.thisArg == null || !innerCall.args || innerCall.args.length < 1) {
            return null;
          }
          const innerThis = peelCopyLocal(fnDefs, innerCall.thisArg);
          const innerCalleeDef = fnDefs.get(peelCopyLocal(fnDefs, innerCall.callee));
          if (!innerCalleeDef || innerCalleeDef.op !== OP.GET_PROP || innerCalleeDef.propName !== 'call' ||
              peelCopyLocal(fnDefs, innerCalleeDef.object) !== innerThis) {
            return null;
          }
          const arg0Reg = peelCopyLocal(fnDefs, innerCall.args[0]);
          const pIdx = fn.params.indexOf(arg0Reg);
          if (pIdx < 0 || pIdx >= callDef.args.length) return null;
          if (agreedParamIdx === -1) agreedParamIdx = pIdx;
          else if (agreedParamIdx !== pIdx) return null;
          let resolvedToString = false;
          const thisDef = fnDefs.get(innerThis);
          const findCap = (regId) => {
            if (!Array.isArray(cv.captures)) return null;
            for (let ci = 0; ci < cv.captures.length; ci++) {
              if (cv.captures[ci] && cv.captures[ci].innerReg === regId) return cv.captures[ci];
            }
            return null;
          };
          const liveCapIsObjToString = (cap) => {
            if (!cap || cap.boxed) return false;
            let checkedEnv = false;
            if (state && state.heap && cap.slotKey) {
              if (cap.envCellId) {
                const ec = D.overlayGet(state.heap, cap.envCellId);
                if (ec && ec.fields && Object.prototype.hasOwnProperty.call(ec.fields, cap.slotKey)) {
                  if (!isObjToStringBound(ec.fields[cap.slotKey])) return false;
                  checkedEnv = true;
                }
              }
              if (cap.envCellIds && cap.envCellIds.size > 0) {
                for (const eid of cap.envCellIds) {
                  const ec = D.overlayGet(state.heap, eid);
                  if (ec && ec.fields && Object.prototype.hasOwnProperty.call(ec.fields, cap.slotKey)) {
                    if (!isObjToStringBound(ec.fields[cap.slotKey])) return false;
                    checkedEnv = true;
                  }
                }
              }
            }
            return isObjToStringBound(cap.value) || checkedEnv;
          };
          if (thisDef && thisDef.op === OP.LOAD_CELL && thisDef.cell != null) {
            const cellCap = findCap(peelCopyLocal(fnDefs, thisDef.cell));
            if (cellCap && cellCap.value && cellCap.value.kind === D.V.OBJECT && cellCap.value.objId && state && state.heap) {
              const hc = D.overlayGet(state.heap, cellCap.value.objId);
              if (hc && hc.fields && isObjToStringBound(hc.fields.value)) resolvedToString = true;
            }
          } else if (!thisDef) {
            const directCap = findCap(innerThis);
            if (directCap && liveCapIsObjToString(directCap)) resolvedToString = true;
          } else if (thisDef.op === OP.GET_PROP && thisDef.propName === 'toString') {
            const protoDef = fnDefs.get(peelCopyLocal(fnDefs, thisDef.object));
            const globDef = protoDef && protoDef.op === OP.GET_PROP && protoDef.propName === 'prototype'
              ? fnDefs.get(peelCopyLocal(fnDefs, protoDef.object)) : null;
            if (globDef && globDef.op === OP.GET_GLOBAL && globDef.name === 'Object') {
              const opCell = state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
              const opBad = !!(opCell && ((opCell.fields && Object.prototype.hasOwnProperty.call(opCell.fields, 'toString')) ||
                (opCell.getters && Object.prototype.hasOwnProperty.call(opCell.getters, 'toString')) ||
                (opCell.deleted && opCell.deleted.has('toString')) ||
                (D.cellMeta(opCell, 'computedWrite') &&
                  !D.keyValueExcludesProp(D.cellMeta(opCell, 'computedWriteKey'), 'toString', '!toString')) ||
                D.cellMeta(opCell, 'any')));
              const goCell = state && state.heap ? D.overlayGet(state.heap, 'dom:global:Object') : null;
              const goBad = !!(goCell && ((goCell.fields && Object.prototype.hasOwnProperty.call(goCell.fields, 'prototype')) ||
                (D.cellMeta(goCell, 'computedWrite') &&
                  !D.keyValueExcludesProp(D.cellMeta(goCell, 'computedWriteKey'), 'prototype', '!prototype')) ||
                D.cellMeta(goCell, 'any')));
              if (!opBad && !goBad && !(ctx._tamperedMethodNames && ctx._tamperedMethodNames.has('toString'))) {
                resolvedToString = true;
              }
            }
          }
          if (!resolvedToString) return null;
        }
        if (retCount === 0) return null;
      }
      return agreedParamIdx >= 0 ? callDef.args[agreedParamIdx] : null;
    };
    const targetReg = resolveToStringTargetReg();
    if (targetReg != null) {
      const targetVal = D.getReg(state, targetReg);
      const objTagClean = !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Object.prototype')));
      const arrTagClean = objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Array.prototype')));
      const primTagsClean = (includeFn) => objTagClean && !(state && state.heap && (
        hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:String.prototype')) ||
        hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Number.prototype')) ||
        hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Boolean.prototype')) ||
        (includeFn && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Function.prototype')))
      ));
      const opaqueTagClean = !(ctx && ctx._opaqueToStringTagMutated);
      const narrowToStringAtom = (vv) => {
        if (!vv || vv.kind === D.V.BOTTOM) return vv;
        const tag = exactObjectToStringTag(state, vv, ctx);
        if (tag !== null) {
          return (wantEq ? tag === lit : tag !== lit) ? vv : D.bottom();
        }
        if (vv.kind === D.V.OPAQUE && !vv.domCell && vv.typeNames && vv.typeNames.size > 1) {
          const tagOfTypeName = (tn) => {
            if (tn === 'String') {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:String.prototype'))))
                ? '[object String]' : null;
            }
            if (tn === 'Number') {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Number.prototype'))))
                ? '[object Number]' : null;
            }
            if (tn === 'Boolean') {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Boolean.prototype'))))
                ? '[object Boolean]' : null;
            }
            if (!opaqueTagClean) return null;
            if (tn === 'Function' || isGlobalCtorTypeName(tn) ||
                (ctx && ctx.typeDB && ctx.typeDB.types && ctx.typeDB.types[tn] &&
                 (ctx.typeDB.types[tn].call || ctx.typeDB.types[tn].construct))) {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Function.prototype'))))
                ? '[object Function]' : null;
            }
            if (tn === 'Array') return arrTagClean ? '[object Array]' : null;
            if (tn === 'RegExp') return '[object RegExp]';
            if (tn === 'Date') return '[object Date]';
            if (tn === 'Map') return '[object Map]';
            if (tn === 'Set') return '[object Set]';
            return null;
          };
          const mkSub = (tn, tns, setNotArray) => {
            const copy = Object.assign({}, vv, { typeName: tn });
            if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
            if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            if (setNotArray) copy.notArray = true;
            const base = Object.freeze(copy);
            return (tns && tns.length > 1) ? D.withTypeNames(base, tns) : base;
          };
          let anyChanged = false;
          let keepPlainObj = false;
          let keepPlainObjNotArr = !!vv.notArray;
          let keepArr = false;
          const keptOther = [];
          for (const tn of vv.typeNames) {
            if (tn === 'Object' && (vv.jsonDecoded || vv.jsonOrProto) && opaqueTagClean) {
              if (wantEq && lit === '[object Object]' && arrTagClean) {
                keepPlainObj = true;
                keepPlainObjNotArr = true;
                if (!vv.notArray) anyChanged = true;
                continue;
              }
              if (wantEq && lit === '[object Array]' && arrTagClean) {
                if (!vv.notArray) keepArr = true;
                anyChanged = true;
                continue;
              }
              if (!wantEq && lit === '[object Array]' && arrTagClean) {
                keepPlainObj = true;
                keepPlainObjNotArr = true;
                if (!vv.notArray) anyChanged = true;
                continue;
              }
              if (!wantEq && lit === '[object Object]' && vv.jsonDecoded && objTagClean &&
                  !(ctx && ctx._opaqueMetaMutated)) {
                if (!vv.notArray) keepArr = true;
                anyChanged = true;
                continue;
              }
              keepPlainObj = true;
              continue;
            }
            const t = tagOfTypeName(tn);
            if (t !== null) {
              if (wantEq ? (t === lit) : (t !== lit)) {
                if (tn === 'Array') keepArr = true;
                else keptOther.push(tn);
              } else {
                anyChanged = true;
              }
            } else {
              keptOther.push(tn);
            }
          }
          if (anyChanged) {
            const parts = [];
            if (keepPlainObj) parts.push(mkSub('Object', null, keepPlainObjNotArr));
            if (keepArr) parts.push(mkSub('Array', null, false));
            if (keptOther.length > 0) parts.push(mkSub(keptOther[0], keptOther, false));
            if (parts.length === 0) return D.bottom();
            return parts.length === 1 ? parts[0] : D.disjunct(parts, vv.provenance);
          }
          return vv;
        }
        // ECMA-262 §20.1.3.6: when no own or built-in @@toStringTag overrides
        // the default tag, an Array always yields "[object Array]", and among
        // JSON (+ proto) values only a non-Array plain Object yields "[object Object]".
        if (vv.kind === D.V.OPAQUE && !vv.domCell && opaqueTagClean &&
            (vv.jsonDecoded || vv.jsonOrProto)) {
          const mkTypedJson = (tn, tns) => {
            const copy = Object.assign({}, vv, { typeName: tn });
            if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
            if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            const base = Object.freeze(copy);
            return (tns && tns.length > 1) ? D.withTypeNames(base, tns) : base;
          };
          const mkNullJson = () => {
            let nv = D.concrete(null, 'null', vv.provenance, vv.labels);
            if (vv.assumptionIds && vv.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, vv.assumptionIds);
            if (vv.sanitizedFor && vv.sanitizedFor.size > 0) nv = D.withSanitizedFor(nv, vv.sanitizedFor);
            if (vv._via && vv._via.length > 0) nv = D.withVia(nv, vv._via);
            return nv;
          };
          if (wantEq && lit === '[object Object]' && arrTagClean) {
            if (vv.typeName === 'Object' && !vv.notArray) {
              return Object.freeze(Object.assign({}, vv, { notArray: true }));
            }
            if (!vv.typeName) {
              if (primTagsClean(!!vv.jsonOrProto)) {
                const copy = Object.assign({}, vv, { typeName: 'Object', notArray: true });
                if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
                if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
                if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
                return Object.freeze(copy);
              }
              if (!vv.notArray) {
                return Object.freeze(Object.assign({}, vv, { notArray: true }));
              }
            }
          } else if (wantEq && lit === '[object Array]' && arrTagClean && primTagsClean(!!vv.jsonOrProto)) {
            if (vv.notArray) return D.bottom();
            if (!vv.typeName || vv.typeName === 'Object') {
              return mkTypedJson('Array', null);
            }
          } else if (!wantEq && lit === '[object Array]' && arrTagClean) {
            if ((!vv.typeName || vv.typeName === 'Object') && !vv.notArray) {
              return Object.freeze(Object.assign({}, vv, { notArray: true }));
            }
          } else if (!wantEq && lit === '[object Object]' && vv.jsonDecoded && objTagClean &&
                     !(ctx && ctx._opaqueMetaMutated)) {
            // ECMA-262 §25.5.1 + §20.1.3.6: a reviver-free JSON.parse plain Object
            // has [[Prototype]] = Object.prototype and no Symbol.toStringTag, so
            // Object.prototype.toString.call(v) !== "[object Object]" excludes plain
            // Object, leaving only Array / String / Number / Boolean / null.
            if (vv.typeName === 'Object') {
              return vv.notArray ? D.bottom() : mkTypedJson('Array', null);
            }
            if (!vv.typeName) {
              if (vv.objectOrNull) {
                const parts = [];
                if (!vv.notArray) parts.push(mkTypedJson('Array', null));
                if (!vv.notNull) parts.push(mkNullJson());
                return parts.length === 0 ? D.bottom() : (parts.length === 1 ? parts[0] : D.disjunct(parts, vv.provenance));
              }
              const parts = [];
              if (!vv.notArray) parts.push(mkTypedJson('Array', null));
              parts.push(mkTypedJson('String', ['String', 'Number', 'Boolean']));
              if (!vv.notNull) parts.push(mkNullJson());
              return parts.length === 1 ? parts[0] : D.disjunct(parts, vv.provenance);
            }
          }
        }
        return vv;
      };
      if (targetVal && targetVal.kind === D.V.DISJUNCT && Array.isArray(targetVal.variants)) {
        const kept = [];
        let changed = false;
        for (let i = 0; i < targetVal.variants.length; i++) {
          const vv = targetVal.variants[i];
          const nv = narrowToStringAtom(vv);
          if (nv !== vv) changed = true;
          if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
        }
        if (changed) {
          const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
          state = D.refineReg(state, targetReg, narrowed);
          state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      } else if (targetVal && targetVal.kind !== D.V.BOTTOM) {
        const narrowed = narrowToStringAtom(targetVal);
        if (narrowed !== targetVal) {
          state = D.refineReg(state, targetReg, narrowed);
          state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      }
    }
  } else if (wantEq && lit === -1) {
    const idxDef = defs.get(varReg);
    if (idxDef && idxDef.op === OP.CALL &&
        (idxDef.methodName === 'indexOf' || idxDef.methodName === 'lastIndexOf') &&
        idxDef.thisArg != null && idxDef.args && idxDef.args.length === 1 &&
        !calleeIsUserFunction(state, idxDef) && !builtinMethodTampered(ctx, state, idxDef)) {
      const excluded = extractExactConcreteCollectionValues(state, D.getReg(state, idxDef.thisArg), idxDef.methodName, true);
      const facts = specialKeyFactsFromExcluded(excluded);
      if (facts) {
        state = addGuardFacts(state, defs, idxDef.args[0], facts);
      } else {
        const needle = D.getReg(state, idxDef.args[0]);
        if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
          state = refineArrayElementsExclude(state, D.getReg(state, idxDef.thisArg), needle.value);
          state = refineStringNotContains(state, defs, idxDef.thisArg, needle);
        }
      }
    }
  }
  return state;
}

// ECMA-262 §23.1.3.16 (`Array.prototype.includes`) & §23.1.3.17 (`indexOf` /
// `lastIndexOf` === -1): when an unaliased non-summary Array proves it does not
// contain a special property key literal (`'__proto__'`, `'constructor'`,
// `'prototype'`), attach the corresponding negative key fact onto every stored
// element and element-summary slot of the array cell in `state.heap`.
function refineArrayElementsExclude(state, arrVal, lit) {
  const sf = SPECIAL_KEY_FACT_SETS.get(lit);
  if (!sf || !arrVal || arrVal.kind === D.V.BOTTOM || !state.heap) return state;
  const variants = D.disjunctVariants(arrVal);
  if (variants.length === 0) return state;
  const addElemFact = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return v;
    const neq = D.refineNeq(v, lit);
    if (!neq || neq.kind === D.V.BOTTOM) return neq;
    const addOne = (x) => {
      if (!x || x.kind === D.V.BOTTOM) return x;
      if (x.kind === D.V.OPAQUE && x.strPattern && typeof x.strPattern.exactLength === 'number' &&
          x.strPattern.exactLength === lit.length &&
          ((x.strPattern.prefix || '').length === lit.length ? (x.strPattern.prefix || '') === lit :
           (x.strPattern.suffix || '').length === lit.length && (x.strPattern.suffix || '') === lit)) {
        return D.bottom();
      }
      if (!x.labels || x.labels.size === 0) return x;
      const merged = x.sanitizedFor ? D.freezeSet([...x.sanitizedFor, ...sf]) : sf;
      return D.withSanitizedFor(x, merged);
    };
    if (neq.kind === D.V.DISJUNCT && Array.isArray(neq.variants)) {
      let acc = D.bottom();
      for (let i = 0; i < neq.variants.length; i++) {
        const nx = addOne(neq.variants[i]);
        if (nx && nx.kind !== D.V.BOTTOM) acc = D.join(acc, nx);
      }
      return acc;
    }
    return addOne(neq);
  };
  let curState = state;
  for (let vi = 0; vi < variants.length; vi++) {
    const av = variants[vi];
    if (!av || av.kind !== D.V.OBJECT || !av.objId) continue;
    const cell = D.overlayGet(curState.heap, av.objId);
    if (!cell || cell.kind !== 'Array' || cell.isSummary) continue;
    let changedFields = null;
    if (cell.fields) {
      for (const k in cell.fields) {
        if (k === 'length') continue;
        const fv = cell.fields[k];
        const nf = addElemFact(fv);
        if (nf !== fv) {
          if (!changedFields) changedFields = Object.assign(Object.create(null), cell.fields);
          changedFields[k] = nf;
        }
      }
    }
    let changedMeta = null;
    if (cell.meta) {
      for (const mk of ['any', 'computedWrite']) {
        if (cell.meta[mk] !== undefined) {
          const mv = cell.meta[mk];
          const nm = addElemFact(mv);
          if (nm !== mv) {
            if (!changedMeta) changedMeta = Object.assign(Object.create(null), cell.meta);
            changedMeta[mk] = nm;
          }
        }
      }
    }
    if (changedFields || changedMeta) {
      const nextCell = D.cellPatchMaps(cell, {
        fields: changedFields || undefined,
        meta: changedMeta || undefined,
      });
      curState = D.withHeap(curState, D.overlaySet(curState.heap, av.objId, nextCell));
    }
  }
  return curState;
}

function isDefinitelyNumberVal(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(v);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const x = vs[i];
    if (!x || x.kind === D.V.BOTTOM) continue;
    if (x.kind === D.V.INTERVAL) continue;
    if (x.kind === D.V.CONCRETE && typeof x.value === 'number') continue;
    if (x.kind === D.V.ONE_OF && Array.isArray(x.values) && x.values.length > 0 &&
        x.values.every(e => typeof e === 'number')) continue;
    if (x.kind === D.V.OPAQUE && x.typeName === 'Number') continue;
    return false;
  }
  return true;
}

function peelSimpleDynRef(state, defs, reg) {
  let cur = reg;
  const seen = new Set();
  while (cur != null && !seen.has(cur)) {
    seen.add(cur);
    const d = defs.get(cur);
    if (!d) break;
    if (d.op === OP.GET_PROP && typeof d.propName === 'string' && !d.superProp && !d.propKind) {
      const cv = D.getReg(state, d.object);
      if (cv && state.heap) {
        if (cv.kind === D.V.OBJECT && cv.objId) {
          const cell = D.overlayGet(state.heap, cv.objId);
          if (cell && cell.kind === 'ClosureCell' && d.propName === 'v') {
            return { key: 'c:' + cv.objId, reg: null, cellId: cv.objId };
          }
          if (cell && (cell.kind === 'Object' || cell.kind === 'object') &&
              cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, d.propName) &&
              !(cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, d.propName))) {
            if (!cell.isSummary && !D.cellMeta(cell, 'widened') &&
                !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(d.propName))) {
              return { key: 'p:' + cv.objId + ':' + d.propName, reg: null, cellId: cv.objId };
            }
            const objDef = defs.get(d.object);
            if (objDef && objDef.op === OP.GET_THIS && !objDef.isNewTarget) {
              return { key: 'rp:this:' + d.propName, reg: null, cellId: cv.objId };
            }
            return { key: 'rp:' + d.object + ':' + d.propName, reg: d.object, cellId: cv.objId };
          }
        } else if (cv.kind === D.V.DISJUNCT && Array.isArray(cv.variants) && cv.variants.length > 0) {
          const cids = [];
          let allPlain = true;
          for (let vi = 0; vi < cv.variants.length; vi++) {
            const vv = cv.variants[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            if (vv.kind !== D.V.OBJECT || !vv.objId) { allPlain = false; break; }
            const c = D.overlayGet(state.heap, vv.objId);
            if (!c || (c.kind !== 'Object' && c.kind !== 'object') ||
                !c.fields || !Object.prototype.hasOwnProperty.call(c.fields, d.propName) ||
                (c.getters && Object.prototype.hasOwnProperty.call(c.getters, d.propName))) {
              allPlain = false;
              break;
            }
            cids.push(vv.objId);
          }
          if (allPlain && cids.length > 0) {
            const objDef = defs.get(d.object);
            if (objDef && objDef.op === OP.GET_THIS && !objDef.isNewTarget) {
              return { key: 'rp:this:' + d.propName, reg: null, cellId: null, cellIds: cids };
            }
            return { key: 'rp:' + d.object + ':' + d.propName, reg: d.object, cellId: null, cellIds: cids };
          }
        }
      }
      break;
    }
    if (d.op === OP.UN_OP && d.operator === '+' && d.operand != null &&
        isDefinitelyNumberVal(D.getReg(state, d.operand))) {
      cur = d.operand;
      continue;
    }
    break;
  }
  return { key: 'r:' + cur, reg: cur, cellId: null };
}

function resolveDynRef(state, defs, reg) {
  if (reg == null) return null;
  if (!defs) return { key: 'r:' + reg, reg, cellId: null };
  const direct = peelSimpleDynRef(state, defs, reg);
  if (direct.cellId != null) return direct;
  const d = defs.get(direct.reg);
  if (d && d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
    let common = null;
    let uniform = true;
    for (let i = 0; i < d.incoming.length; i++) {
      const inc = d.incoming[i];
      if (!inc || inc.value == null) { uniform = false; break; }
      const sub = peelSimpleDynRef(state, defs, inc.value);
      if (!common) common = sub;
      else if (common.key !== sub.key) { uniform = false; break; }
    }
    if (uniform && common) return common;
  }
  return direct;
}

// When refining a register produced by `GET_PROP(obj, prop)` (either a boxed
// `ClosureCell.v`, a plain heap `Object` field, or a property on an `Opaque`
// object like `JSON.parse(h).tab` / `ev.data.url`) or `GET_INDEX(obj, key)` on
// an ordinary Object/Array with a primitive key, propagate the refinement onto
// the receiver / `state.dynIdx` so repeated reads inside the guarded branch
// (`if (typeof o[k] === "object") use(o[k])`) see the narrowed value.
// Return parameter index `pi >= 0` iff every `OP.RET` terminator of sync
// non-generator function `fn` returns the unmodified SSA parameter register
// `fn.params[pi]` directly (and `fn` cannot alias parameters via `arguments`
// or direct `eval`), or `-1` otherwise. Cached on `fn._returnsParamIndex`.
function fnReturnsParamIndex(fn) {
  if (!fn || typeof fn !== 'object') return -1;
  if (fn._returnsParamIndex !== undefined) return fn._returnsParamIndex;
  if (fn.isAsync || fn.isGenerator || fn.usesArguments || fn.hasDirectEval ||
      !Array.isArray(fn.params) || fn.params.length === 0 ||
      !fn.cfg || !fn.cfg.blocks) {
    fn._returnsParamIndex = -1;
    return -1;
  }
  const paramIdxByReg = new Map();
  for (let pi = 0; pi < fn.params.length; pi++) {
    if (pi === fn.restParamIndex) continue;
    const pr = fn.params[pi];
    if (pr != null) paramIdxByReg.set(pr, pi);
  }
  let matched = -2;
  const blocks = fn.cfg.blocks;
  const iterBlocks = (blocks instanceof Map) ? blocks.values() : Object.values(blocks);
  for (const blk of iterBlocks) {
    const term = blk && blk.terminator;
    if (!term || term.op !== OP.RETURN) continue;
    const pi = term.value != null ? paramIdxByReg.get(term.value) : undefined;
    if (pi === undefined) {
      fn._returnsParamIndex = -1;
      return -1;
    }
    if (matched === -2) matched = pi;
    else if (matched !== pi) {
      fn._returnsParamIndex = -1;
      return -1;
    }
  }
  fn._returnsParamIndex = matched >= 0 ? matched : -1;
  return fn._returnsParamIndex;
}

// ECMA-262 §7.2.15 / §7.2.11: evaluate a pure 2-parameter CFG on the two
// symbolic test cases `(x, x)` (non-NaN) and `(NaN, NaN)` to determine whether
// `fn(a, b) === false` implies `a !== b` (`'strict'`) or `!SameValueZero(a, b)`
// (`'sameValueZero'`). Strictly iterative; cached on `fn._strictEqKind`.
function fnStrictEqKind(fn) {
  if (!fn || typeof fn !== 'object') return null;
  if (fn._strictEqKind !== undefined) return fn._strictEqKind;
  if (fn.isAsync || fn.isGenerator || fn.usesArguments || fn.hasDirectEval ||
      !Array.isArray(fn.params) || fn.params.length < 2 ||
      fn.restParamIndex === 0 || fn.restParamIndex === 1 ||
      fn.params[0] == null || fn.params[1] == null ||
      !fn.cfg || !fn.cfg.blocks || fn.cfg.entry == null) {
    fn._strictEqKind = null;
    return null;
  }
  const blocks = fn.cfg.blocks;
  const blockCount = (blocks instanceof Map) ? blocks.size : Object.keys(blocks).length;
  if (blockCount === 0 || blockCount > 12) {
    fn._strictEqKind = null;
    return null;
  }
  const getBlk = (id) => (blocks instanceof Map) ? blocks.get(id) : blocks[id];
  const P0 = Symbol('p0');
  const P1 = Symbol('p1');
  const evalMode = (bothNaN) => {
    const env = new Map();
    env.set(fn.params[0], P0);
    env.set(fn.params[1], P1);
    let curBid = fn.cfg.entry;
    let prevBid = null;
    for (let step = 0; step < 16; step++) {
      const blk = getBlk(curBid);
      if (!blk) return false;
      const insList = blk.instructions || [];
      for (let i = 0; i < insList.length; i++) {
        const ins = insList[i];
        if (!ins) continue;
        if (ins.op === OP.CONST) {
          env.set(ins.dest, typeof ins.value === 'boolean' ? ins.value : null);
        } else if (ins.op === OP.PHI) {
          let matchedVal = null;
          if (Array.isArray(ins.incoming) && prevBid != null) {
            for (let j = 0; j < ins.incoming.length; j++) {
              const inc = ins.incoming[j];
              if (inc && inc.pred === prevBid) {
                matchedVal = env.has(inc.value) ? env.get(inc.value) : null;
                break;
              }
            }
          }
          env.set(ins.dest, matchedVal);
        } else if (ins.op === OP.BIN_OP) {
          const lv = env.has(ins.left) ? env.get(ins.left) : null;
          const rv = env.has(ins.right) ? env.get(ins.right) : null;
          const lIsP = lv === P0 || lv === P1;
          const rIsP = rv === P0 || rv === P1;
          let res = null;
          if (lIsP && rIsP) {
            if (ins.operator === '===' || ins.operator === '==') res = !bothNaN;
            else if (ins.operator === '!==' || ins.operator === '!=') res = bothNaN;
          } else if (typeof lv === 'boolean' && typeof rv === 'boolean') {
            if (ins.operator === '===' || ins.operator === '==') res = (lv === rv);
            else if (ins.operator === '!==' || ins.operator === '!=') res = (lv !== rv);
          }
          env.set(ins.dest, res);
        } else if (ins.op === OP.UN_OP) {
          const ov = env.has(ins.operand) ? env.get(ins.operand) : null;
          env.set(ins.dest, (ins.operator === '!' && typeof ov === 'boolean') ? !ov : null);
        } else if (OP.COPY && ins.op === OP.COPY) {
          env.set(ins.dest, env.has(ins.src) ? env.get(ins.src) : null);
        } else {
          return false;
        }
      }
      const term = blk.terminator;
      if (!term) return false;
      if (term.op === OP.RETURN) {
        return term.value != null && env.get(term.value) === true;
      }
      if (term.op === OP.JUMP) {
        prevBid = curBid;
        curBid = term.target;
      } else if (term.op === OP.BRANCH) {
        const cv = env.get(term.cond);
        if (typeof cv !== 'boolean') return false;
        prevBid = curBid;
        curBid = cv ? term.trueTarget : term.falseTarget;
      } else {
        return false;
      }
    }
    return false;
  };
  if (!evalMode(false)) {
    fn._strictEqKind = null;
    return null;
  }
  fn._strictEqKind = evalMode(true) ? 'sameValueZero' : 'strict';
  return fn._strictEqKind;
}

function valueCannotBeNaN(v) {
  if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.TOP) return false;
  const vars = D.disjunctVariants(v);
  if (vars.length === 0) return false;
  for (let i = 0; i < vars.length; i++) {
    const vv = vars[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.TOP) return false;
    if (vv.kind === D.V.CONCRETE) {
      if (typeof vv.value === 'number' && Number.isNaN(vv.value)) return false;
      continue;
    }
    if (vv.kind === D.V.ONE_OF) {
      if (!Array.isArray(vv.values) || vv.values.some(x => typeof x === 'number' && Number.isNaN(x))) return false;
      continue;
    }
    if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
        vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE ||
        vv.kind === D.V.BOUND_METHOD || vv.kind === D.V.KEY_LIST) {
      continue;
    }
    if (vv.kind === D.V.OPAQUE) {
      if (vv.typeNames && vv.typeNames.size > 0) {
        for (const tn of vv.typeNames) {
          if (!tn || tn === 'Number' || tn === 'number') return false;
        }
        continue;
      }
      if (vv.typeName && vv.typeName !== 'Number' && vv.typeName !== 'number') continue;
      if (vv.objectOrNull || vv.boundCall || vv.strPattern) continue;
    }
    return false;
  }
  return true;
}

function applySpecialStableInequality(state, defs, r1, r2, sameValueZero) {
  if (!state || !state.dynIdx || r1 == null || r2 == null) return state;
  const rctx = (defs && defs._ctx) || null;
  const nonNaN = sameValueZero || valueCannotBeNaN(D.getReg(state, r1)) || valueCannotBeNaN(D.getReg(state, r2));
  if (!nonNaN) return state;
  if (D.areSameValueRegs(rctx, state, r1, r2)) {
    return D.refineReg(state, r1, D.bottom());
  }
  const hits = D.findSpecialStableDynKeys(state, r1, r2);
  if (!hits || hits.length === 0) return state;
  for (let i = 0; i < hits.length; i++) {
    const h = hits[i];
    const exclProps = [];
    const facts = [];
    if (h.protoStable) { exclProps.push('__proto__'); facts.push('!__proto__'); }
    if (h.ctorStable) { exclProps.push('constructor'); facts.push('!constructor'); }
    if (h.stableProps && h.stableProps.length > 0) {
      for (let pi = 0; pi < h.stableProps.length; pi++) {
        exclProps.push(h.stableProps[pi]);
        facts.push('!' + h.stableProps[pi]);
      }
    }
    if (exclProps.length > 0) {
      const exclSet = new Set(exclProps);
      const curKey = D.getReg(state, h.keyReg);
      if (curKey && curKey.kind !== D.V.BOTTOM) {
        const dropExcludedAtom = (kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return kv;
          if (kv.kind === D.V.CONCRETE) {
            if (typeof kv.value !== 'symbol' &&
                (kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function')) &&
                exclSet.has(String(kv.value))) {
              return D.bottom();
            }
            return kv;
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            const rem = kv.values.filter(x =>
              typeof x === 'symbol' || (x !== null && (typeof x === 'object' || typeof x === 'function')) ||
              !exclSet.has(String(x)));
            if (rem.length === 0) return D.bottom();
            if (rem.length === kv.values.length) return kv;
            const base = rem.length === 1
              ? D.concrete(rem[0], rem[0] === null ? 'null' : typeof rem[0], kv.provenance, kv.labels)
              : D.oneOf(rem, kv.typeName, kv.provenance, kv.labels);
            return D.preserveValueMeta ? D.preserveValueMeta(kv, base) : base;
          }
          return kv;
        };
        const nextKey = curKey.kind === D.V.DISJUNCT
          ? D.disjunctMap(curKey, dropExcludedAtom)
          : dropExcludedAtom(curKey);
        if (nextKey !== curKey) {
          state = D.refineReg(state, h.keyReg, nextKey);
          state = refineClosureCellIfRead(state, defs, h.keyReg, nextKey);
          if (!nextKey || nextKey.kind === D.V.BOTTOM) return state;
        }
      }
      state = addGuardFacts(state, defs, h.keyReg, D.freezeSet(facts));
    }
  }
  return state;
}

function refineClosureCellIfRead(state, defs, reg, refinedVal) {
  if (!state || !defs) return state;
  const d = defs.get(reg);
  if (!d) return state;
  if (refinedVal && refinedVal.kind === D.V.BOTTOM) return state;
  if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
    const rctx = defs._ctx || null;
    let srcReg = null;
    const fb = state._fromBlock || defs._refineFromBlock || null;
    if (fb && fb !== '__backedge__') {
      let inCurBlock = !defs._refineBlocks || defs._refineCurBlockId == null;
      if (!inCurBlock) {
        const cb = defs._refineBlocks.get(defs._refineCurBlockId);
        if (cb && cb.instructions) {
          for (let i = 0; i < cb.instructions.length; i++) {
            const ins = cb.instructions[i];
            if (ins === d) { inCurBlock = true; break; }
            if (ins.op !== OP.PHI) break;
          }
        }
      }
      if (inCurBlock) {
        let matchCount = 0;
        for (let i = 0; i < d.incoming.length; i++) {
          const inc = d.incoming[i];
          if (inc && inc.pred === fb && inc.value != null) {
            srcReg = inc.value;
            matchCount++;
          }
        }
        if (matchCount !== 1) srcReg = null;
      }
    }
    if (srcReg == null) {
      let matchCount = 0;
      for (let i = 0; i < d.incoming.length; i++) {
        const inc = d.incoming[i];
        if (inc && inc.value != null &&
            (D.areSameValueRegs(rctx, state, reg, inc.value) ||
             (state.dynIdx && D.findSpecialStableDynKeys(state, reg, inc.value)))) {
          srcReg = inc.value;
          matchCount++;
        }
      }
      if (matchCount !== 1) srcReg = null;
    }
    if (srcReg != null && srcReg !== reg) {
      const curSrc = D.getReg(state, srcReg);
      if (curSrc && curSrc.kind !== D.V.BOTTOM) {
        if (refinedVal !== curSrc &&
            D.leq(refinedVal, curSrc, rctx && rctx.typeDB) &&
            !D.leq(curSrc, refinedVal, rctx && rctx.typeDB)) {
          const nextS = D.refineReg(state, srcReg, refinedVal);
          return refineClosureCellIfRead(nextS, defs, srcReg, refinedVal);
        }
        if (refinedVal && refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined &&
            curSrc.kind === D.V.CONCRETE && curSrc.value === undefined) {
          const srcDef = defs.get(srcReg);
          if (srcDef && (srcDef.op === OP.CALL || srcDef.op === OP.GET_INDEX)) {
            return refineClosureCellIfRead(state, defs, srcReg, refinedVal);
          }
        }
      }
    }
    return state;
  }
  if (d.op === OP.CALL && !(d.spreadIndices && d.spreadIndices.length > 0) &&
      d.callee != null && Array.isArray(d.args) && d.args.length > 0) {
    const rctx = defs._ctx || null;
    const calleeVal = rctx ? D.getReg(state, d.callee) : null;
    if (calleeVal && calleeVal.kind !== D.V.BOTTOM) {
      const cvars = D.disjunctVariants(calleeVal);
      let sharedPi = -2;
      for (let ci = 0; ci < cvars.length; ci++) {
        const cv = cvars[ci];
        if (!cv) { sharedPi = -1; break; }
        if (cv.kind === D.V.OPAQUE && cv.typeName === 'GlobalObjectCtor' &&
            !(cv.typeNames && cv.typeNames.size > 1) && d.args.length >= 1) {
          // ECMA-262 §20.1.1.1: Object(v) returns v unchanged whenever Type(v) is Object.
          const a0 = d.args[0] != null ? D.getReg(state, d.args[0]) : null;
          const allObj = !!(a0 && a0.kind !== D.V.BOTTOM && D.disjunctVariants(a0).every(av =>
            av && (av.kind === D.V.OBJECT || av.kind === D.V.CLOSURE || av.kind === D.V.BOUND_METHOD ||
              (av.kind === D.V.OPAQUE && !av.objectOrNull && (av.typeName === 'Object' || av.typeName === 'Array' ||
                av.typeName === 'Function' || (typeof av.typeName === 'string' && av.typeName.startsWith('Global')))))
          ));
          if (allObj) {
            if (sharedPi === -2) sharedPi = 0;
            else if (sharedPi !== 0) { sharedPi = -1; break; }
            continue;
          }
        }
        if (cv.kind !== D.V.CLOSURE || cv.functionId == null) { sharedPi = -1; break; }
        const cfn = lookupModuleFn(rctx, cv.functionId);
        const pi = fnReturnsParamIndex(cfn);
        if (pi < 0) { sharedPi = -1; break; }
        if (sharedPi === -2) sharedPi = pi;
        else if (sharedPi !== pi) { sharedPi = -1; break; }
      }
      if (sharedPi >= 0 && sharedPi < d.args.length) {
        const argReg = d.args[sharedPi];
        if (argReg != null && argReg !== reg) {
          const curArg = D.getReg(state, argReg);
          if (curArg && curArg.kind !== D.V.BOTTOM) {
            if (refinedVal !== curArg &&
                D.leq(refinedVal, curArg, rctx && rctx.typeDB) &&
                !D.leq(curArg, refinedVal, rctx && rctx.typeDB)) {
              let nextS = D.refineReg(state, argReg, refinedVal);
              return refineClosureCellIfRead(nextS, defs, argReg, refinedVal);
            }
            if (refinedVal && refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined &&
                curArg.kind === D.V.CONCRETE && curArg.value === undefined) {
              const argDef = defs.get(argReg);
              if (argDef && argDef.op === OP.GET_INDEX) {
                return refineClosureCellIfRead(state, defs, argReg, refinedVal);
              }
            }
          }
        }
      }
    }
    return state;
  }
  if (d.op === OP.GET_INDEX && !d.superProp && d.object != null && d.key != null) {
    const rctx = defs._ctx || null;
    const objVal = D.getReg(state, d.object);
    const keyVal = D.getReg(state, d.key);
    let outState = state;
    if (objVal && objVal.kind === D.V.OBJECT && objVal.objId && outState.heap &&
        keyVal && keyVal.kind === D.V.CONCRETE &&
        (typeof keyVal.value === 'string' || typeof keyVal.value === 'number')) {
      const propKey = String(keyVal.value);
      const cell = D.overlayGetField(outState.heap, objVal.objId, propKey);
      if (cell && cell.fields &&
          (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') &&
          Object.prototype.hasOwnProperty.call(cell.fields, propKey) &&
          !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(propKey)) &&
          !(cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, propKey)) &&
          !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'summary')) {
        const nf = Object.assign(Object.create(null), cell.fields);
        nf[propKey] = refinedVal;
        const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
        outState = D.withHeap(outState, D.overlaySet(outState.heap, objVal.objId, nextCell));
      }
    }
    if (refinedVal && refinedVal.kind === D.V.CONCRETE && refinedVal.value === undefined) {
      outState = refineKeyNotInheritedSpecial(outState, defs, d.object, d.key, rctx, true);
    } else if (D.truthiness(refinedVal) === false) {
      outState = refineKeyNotInheritedSpecial(outState, defs, d.object, d.key, rctx, false);
    }
    if (refinedVal && refinedVal.kind !== D.V.BOTTOM) {
      outState = refineKeyByExcludedSpecialRead(outState, defs, d.object, d.key, refinedVal, rctx);
    }
    const meta = D.dynIdxKeyAndMeta(
      rctx, outState, objVal, D.getReg(outState, d.key),
      resolveDynRef(outState, defs, d.object),
      resolveDynRef(outState, defs, d.key),
      false, null
    );
    if (meta) {
      const prevDyn = (outState.dynIdx && Object.prototype.hasOwnProperty.call(outState.dynIdx, meta.dynKey))
        ? outState.dynIdx[meta.dynKey]
        : null;
      if (prevDyn && rctx && rctx._entryDynIdxKeys && rctx._entryDynIdxKeys.has(meta.dynKey)) {
        rctx._entryDynIdxHit = true;
      }
      const aliasReg = (prevDyn && prevDyn.aliasReg && !meta.partial) ? prevDyn.aliasReg : null;
      const sameValRegs = (!meta.partial && prevDyn && prevDyn.sameValRegs) ? prevDyn.sameValRegs : null;
      let nextVal = refinedVal;
      let nextRegs = meta.regs;
      if (aliasReg) {
        const curAliasVal = D.getReg(outState, aliasReg);
        if (curAliasVal && curAliasVal.sanitizedFor && curAliasVal.sanitizedFor.size > 0 &&
            nextVal && nextVal.labels && nextVal.labels.size > 0) {
          const merged = nextVal.sanitizedFor && nextVal.sanitizedFor.size > 0
            ? D.freezeSet([...nextVal.sanitizedFor, ...curAliasVal.sanitizedFor])
            : curAliasVal.sanitizedFor;
          nextVal = D.withSanitizedFor(nextVal, merged);
        }
        outState = D.refineReg(outState, aliasReg, nextVal);
        if (nextRegs.indexOf(aliasReg) === -1) nextRegs = nextRegs.concat([aliasReg]);
      }
      outState = D.setDynIdx(outState, meta.dynKey, {
        val: nextVal,
        objIds: meta.objIds,
        coveredObjIds: meta.coveredObjIds,
        partial: meta.partial,
        regs: nextRegs,
        cells: meta.cells,
        aliasReg,
        sameValRegs,
      });
    }
    return outState;
  }
  if (d.op !== OP.GET_PROP || typeof d.propName !== 'string') return state;
  const recvVal = D.getReg(state, d.object);
  if (!recvVal) return state;
  const cellMayHaveGetterForProp = (c, prop) => {
    const seen = new Set();
    const stk = [c];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || seen.has(cur)) continue;
      seen.add(cur);
      if (cur.kind === 'Proxy' || cur.protoUnknown || D.cellMeta(cur, 'hasAccessor')) return true;
      if (cur.getters && Object.prototype.hasOwnProperty.call(cur.getters, prop)) return true;
      const pIds = D.cellProtoIds(cur);
      if (pIds.length > 0 && state.heap) {
        for (let pi = 0; pi < pIds.length; pi++) {
          const pc = D.overlayGet(state.heap, pIds[pi]);
          if (pc) stk.push(pc);
        }
      } else if (!cur.nullProto && state.heap) {
        const op = D.overlayGet(state.heap, 'builtin:Object.prototype');
        if (op) stk.push(op);
      }
    }
    return false;
  };
  const attachRefinedProp = (rctx, v, prop, val) => {
    if (!v || !rctx) return v;
    if (v.kind === D.V.OPAQUE) {
      const prevMap = GEN.refinementLive(rctx, v.refinedProps) ? v.refinedProps : null;
      const nextMap = Object.freeze(Object.assign(Object.create(null), prevMap, { [prop]: val }));
      GEN.noteRefinement(rctx, v, nextMap);
      return Object.freeze(Object.assign({}, v, { refinedProps: nextMap }));
    }
    if (v.kind === D.V.OBJECT && v.objId && state.heap) {
      const c = D.overlayGet(state.heap, v.objId);
      if (!c || c.kind === 'ClosureCell' || cellMayHaveGetterForProp(c, prop)) return v;
      const prevMap = GEN.refinementLive(rctx, v.refinedProps) ? v.refinedProps : null;
      const nextMap = Object.freeze(Object.assign(Object.create(null), prevMap, { [prop]: val }));
      GEN.noteRefinement(rctx, v, nextMap);
      rctx._refinedObj = true;
      return Object.freeze(Object.assign({}, v, { refinedProps: nextMap }));
    }
    return v;
  };
  if (recvVal.kind === D.V.OBJECT && recvVal.objId && state.heap) {
    const cell = D.overlayGetField(state.heap, recvVal.objId, d.propName);
    if (!cell || !cell.fields) return state;
    if (cell.kind === 'ClosureCell' && d.propName === 'v') {
      const nf = Object.assign(Object.create(null), cell.fields);
      nf.v = refinedVal;
      const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
      return D.withHeap(state, D.overlaySet(state.heap, recvVal.objId, nextCell));
    }
    if ((cell.kind === 'Object' || cell.kind === 'object') &&
        Object.prototype.hasOwnProperty.call(cell.fields, d.propName) &&
        !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(d.propName)) &&
        !(cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, d.propName)) &&
        !D.cellMeta(cell, 'widened')) {
      const nf = Object.assign(Object.create(null), cell.fields);
      nf[d.propName] = refinedVal;
      const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
      return D.withHeap(state, D.overlaySet(state.heap, recvVal.objId, nextCell));
    }
    const nextRecv = attachRefinedProp(defs._ctx || null, recvVal, d.propName, refinedVal);
    return nextRecv !== recvVal ? D.refineReg(state, d.object, nextRecv) : state;
  }
  if (recvVal.kind === D.V.OPAQUE) {
    const nextRecv = attachRefinedProp(defs._ctx || null, recvVal, d.propName, refinedVal);
    return nextRecv !== recvVal ? D.refineReg(state, d.object, nextRecv) : state;
  }
  if (recvVal.kind === D.V.DISJUNCT && Array.isArray(recvVal.variants) && recvVal.variants.length > 0) {
    const rctx = defs._ctx || null;
    if (rctx) {
      let changed = false;
      const nextVars = new Array(recvVal.variants.length);
      for (let vi = 0; vi < recvVal.variants.length; vi++) {
        const vv = recvVal.variants[vi];
        const nv = (vv && (vv.kind === D.V.OBJECT || vv.kind === D.V.OPAQUE))
          ? attachRefinedProp(rctx, vv, d.propName, refinedVal)
          : vv;
        if (nv !== vv) changed = true;
        nextVars[vi] = nv;
      }
      if (changed) return D.refineReg(state, d.object, D.joinMany(nextVars, rctx.typeDB));
    }
  }
  return state;
}

// ECMAScript primitive wrapper constructors.
const PRIMITIVE_WRAPPER_CTORS = new Set(['String', 'Number', 'Boolean', 'Symbol', 'BigInt']);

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

// The analysed program replaced a builtin method the guard refinements
// rely on — by assigning to the builtin prototype
// (`RegExp.prototype.test = …`) or to the receiver object itself
// (`re.test = …`). The worklist records such writes (it cannot model
// them); a guard call through a tampered method proves nothing.
function builtinMethodTampered(ctx, state, callDef) {
  if (!ctx || !callDef || typeof callDef.methodName !== 'string') return false;
  if (ctx._tamperedMethodNames && ctx._tamperedMethodNames.has(callDef.methodName)) return true;
  if (ctx._tamperedReceivers) {
    const regs = [callDef.thisArg];
    if (callDef.args && callDef.args.length > 0) regs.push(callDef.args[0]);
    for (let i = 0; i < regs.length; i++) {
      const v = regs[i] != null ? D.getReg(state, regs[i]) : null;
      if (v && v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object' &&
          ctx._tamperedReceivers.has(v.value)) {
        return true;
      }
    }
  }
  return false;
}

// Record a property write the engine cannot model that replaces a
// builtin method: on a concrete regex value (excluding ECMA-262 §22.2.6 own
// data property `lastIndex`), on a builtin object/prototype (`builtin:*` or
// `Global*`), or on an unmodeled opaque `.prototype` / `.__proto__`.
// Writes onto fresh user constructor prototypes (`O:fn:...:proto`, `O:cls:...:proto`)
// never mutate builtin prototypes and are resolved via heap prototype lookup.
function noteMethodTamper(ctx, state, defs, instr) {
  if (typeof instr.propName !== 'string') return;
  const recv = D.getReg(state, instr.object);
  if (!recv) return;
  const rDef = defs.get(instr.object);
  const isProtoGet = !!(rDef && rDef.op === OP.GET_PROP &&
    (rDef.propName === 'prototype' || rDef.propName === '__proto__'));
  const variants = D.disjunctVariants(recv);
  for (let vi = 0; vi < variants.length; vi++) {
    const v = variants[vi];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object') {
      if (instr.propName === 'lastIndex' && v.value instanceof RegExp) {
        const parsed = RX.parseValue(v.value);
        if (!parsed || !parsed.ok || RX.isStateful(parsed.flags)) {
          if (!ctx._mutatedLastIndexRegexes) ctx._mutatedLastIndexRegexes = new Set();
          ctx._mutatedLastIndexRegexes.add(v.value);
        }
        continue;
      }
      if (!ctx._tamperedReceivers) ctx._tamperedReceivers = new Set();
      if (!ctx._tamperedReceivers.has(v.value)) {
        ctx._tamperedReceivers.add(v.value);
        ctx._tamperEpoch = (ctx._tamperEpoch || 0) + 1;
      }
      continue;
    }
    const isBuiltinObj = v.kind === D.V.OBJECT && typeof v.objId === 'string' && v.objId.startsWith('builtin:');
    const isOpaqueBuiltinOrProto =
      (v.kind === D.V.OPAQUE && (isProtoGet || (typeof v.typeName === 'string' && v.typeName.startsWith('Global')))) ||
      (v.kind === D.V.TOP && isProtoGet);
    if (isBuiltinObj || isOpaqueBuiltinOrProto) {
      if (!ctx._tamperedMethodNames) ctx._tamperedMethodNames = new Set();
      if (!ctx._tamperedMethodNames.has(instr.propName)) {
        ctx._tamperedMethodNames.add(instr.propName);
        ctx._tamperEpoch = (ctx._tamperEpoch || 0) + 1;
      }
    }
  }
}

// True iff a call instruction's callee value is (or may be) a function
// defined by the analysed program. Guard refinements keyed on a builtin
// method's semantics must not fire for such callees.
function calleeIsUserFunction(state, callDef) {
  if (!callDef || callDef.callee == null) return false;
  const cv = D.getReg(state, callDef.callee);
  if (!cv) return false;
  const variants = D.disjunctVariants(cv);
  for (let i = 0; i < variants.length; i++) {
    if (variants[i] && variants[i].kind === D.V.CLOSURE) return true;
  }
  return false;
}

// True iff `v` is known to be a primitive string (so `v.startsWith` /
// `v.match` are String.prototype methods). Strictly iterative.
function isStringReceiver(root) {
  if (!root) return false;
  const stack = [root];
  let sawStr = false;
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v) return false;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      let pushedAny = false;
      for (let i = v.variants.length - 1; i >= 0; i--) {
        const vv = v.variants[i];
        if (vv && vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined)) continue;
        stack.push(vv);
        pushedAny = true;
      }
      if (!pushedAny) return false;
      continue;
    }
    const ok = !!(
      (v.kind === D.V.CONCRETE && typeof v.value === 'string') ||
      (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
        v.values.every(x => typeof x === 'string')) ||
      v.kind === D.V.STR_PATTERN ||
      (v.kind === D.V.OPAQUE && (v.typeName === 'String' || (v.formula && v.formula.stringResult)))
    );
    if (!ok) return false;
    sawStr = true;
  }
  return sawStr;
}

// ECMA-262 §22.1.3.28 (String.prototype.toString), §22.1.3.34
// (String.prototype.valueOf), and §22.1.1.1 (String(s) on a primitive string):
// on a definitely-primitive-string receiver whose builtin has not been tampered
// with, these calls are the exact identity function (`s.toString() === s`), so
// guard refinements proved on the call result hold identically on the inner
// string register. Objects (which may carry stateful custom `toString`/`valueOf`)
// and untyped `Opaque(null)` values never peel.
function peelStringIdentityReg(state, defs, reg) {
  if (!state || !defs || reg == null) return null;
  const ctx = defs._ctx || null;
  const d = defs.get(reg);
  if (!d || d.op !== OP.CALL) return null;
  if (calleeIsUserFunction(state, d) || builtinMethodTampered(ctx, state, d)) return null;
  let innerReg = null;
  let allowNullishStrip = false;
  if ((d.methodName === 'toString' || d.methodName === 'valueOf') &&
      d.thisArg != null && (!d.args || d.args.length === 0)) {
    innerReg = d.thisArg;
    allowNullishStrip = true;
  } else if (d.calleeName === 'String' && d.thisArg == null &&
             d.args && d.args.length === 1) {
    const cv = d.callee != null ? D.getReg(state, d.callee) : null;
    if (!cv || cv.kind !== D.V.OPAQUE || cv.typeName !== 'GlobalStringCtor') return null;
    innerReg = d.args[0];
    allowNullishStrip = false;
  }
  if (innerReg == null) return null;
  const innerVal = D.getReg(state, innerReg);
  if (!innerVal || innerVal.kind === D.V.BOTTOM) return null;
  if (!isStringReceiver(innerVal)) return null;
  if (!allowNullishStrip) {
    const vars = D.disjunctVariants(innerVal);
    if (vars.length === 0) return null;
    for (let i = 0; i < vars.length; i++) {
      const vv = vars[i];
      if (vv && vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined)) return null;
    }
  }
  return innerReg;
}

function getIndexByKeyMap(defs) {
  if (!defs) return null;
  if (defs._getIndexByKey !== undefined) return defs._getIndexByKey;
  let map = null;
  for (const [dest, d] of defs) {
    if (d && d.op === OP.GET_INDEX && !d.superProp && d.key != null) {
      if (!map) map = new Map();
      let arr = map.get(d.key);
      if (!arr) { arr = []; map.set(d.key, arr); }
      arr.push(dest);
    }
  }
  defs._getIndexByKey = map;
  return map;
}

// Retrospectively narrow live `y = t[k]` results when `k` is subsequently
// proven `!== '__proto__'`, `!== 'constructor'`, or `!== 'prototype'`.
// Sound because `implicitProtoKey` is attached ONLY when `k` is a primitive
// key and no own/prototype field or computed write produced that variant, so
// the variant could have arisen at `GET_INDEX(t, k)` iff `ToPropertyKey(k)`
// equaled that special name (independent of any later mutations to `t`).
function refineImplicitProtoKeyReads(state, defs, keyReg, tokens) {
  if (!state || !defs || keyReg == null || !tokens) return state;
  const exProto = tokens.has('!__proto__');
  const exCtor = tokens.has('!constructor');
  const exPrototype = tokens.has('!prototype');
  if (!exProto && !exCtor && !exPrototype) return state;
  const byKey = getIndexByKeyMap(defs);
  const intrDeps = byKey ? byKey.get(keyReg) : null;
  let deps = intrDeps;
  if (state.dynIdx) {
    const wantSuf = '\0r:' + keyReg;
    let extra = null;
    for (const dk in state.dynIdx) {
      if (!dk.endsWith(wantSuf)) continue;
      const e = state.dynIdx[dk];
      if (!e || (e.partial && !e.specialOnly)) continue;
      const pushDep = (r) => {
        if (r == null) return;
        if (intrDeps && intrDeps.indexOf(r) !== -1) return;
        if (!extra) extra = [];
        if (extra.indexOf(r) === -1) extra.push(r);
      };
      if (!e.partial && e.aliasReg != null) pushDep(e.aliasReg);
      if (e.sameValRegs) {
        for (let si = 0; si < e.sameValRegs.length; si++) pushDep(e.sameValRegs[si]);
      }
    }
    if (extra) deps = intrDeps ? intrDeps.concat(extra) : extra;
  }
  if (!deps || deps.length === 0) return state;
  const isExcluded = (v) => !!(v && v.implicitProtoKey && (
    (exProto && v.implicitProtoKey === '__proto__') ||
    (exCtor && v.implicitProtoKey === 'constructor') ||
    (exPrototype && v.implicitProtoKey === 'prototype')
  ));
  for (let i = 0; i < deps.length; i++) {
    const depReg = deps[i];
    const dv = D.getReg(state, depReg);
    if (!dv || dv.kind === D.V.BOTTOM) continue;
    if (dv.kind === D.V.DISJUNCT && Array.isArray(dv.variants)) {
      let dropped = false;
      const kept = [];
      for (let vi = 0; vi < dv.variants.length; vi++) {
        const vv = dv.variants[vi];
        if (isExcluded(vv)) dropped = true;
        else kept.push(vv);
      }
      if (dropped) {
        const nextDv = kept.length === 0
          ? D.bottom()
          : (kept.length === 1 ? kept[0] : D.disjunct(kept, dv.provenance));
        state = D.refineReg(state, depReg, nextDv);
        state = refineClosureCellIfRead(state, defs, depReg, nextDv);
      }
    } else if (isExcluded(dv)) {
      state = D.refineReg(state, depReg, D.bottom());
      state = refineClosureCellIfRead(state, defs, depReg, D.bottom());
    }
  }
  return state;
}

// Add guard-established fact tokens to the tainted value in `reg` (and
// to the property it was read from, so re-reads inside the guarded
// branch see them), peeling untampered primitive-string identity calls.
function isDefinitePrimitiveString(val) {
  if (!val || val.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(val);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const vv = vs[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
    if (vv.kind === D.V.STR_PATTERN) continue;
    if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') continue;
    if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
        vv.values.every(x => typeof x === 'string')) continue;
    return false;
  }
  return true;
}

// ECMA-262 §22.1.3.7 / §22.1.3.8 / §22.1.3.9: when a primitive string `s` does
// not contain non-empty concrete substring `needle` (`!s.includes(needle)` or
// `s.indexOf(needle) === -1` / `< 0` with no offset arg), neither `s` nor any
// contiguous substring of `s` (via `split`, `slice`, `substring`, `trim`, ...)
// can contain any special key that has `needle` as a substring.
function refineStringNotContains(state, defs, strReg, needleVal) {
  if (strReg == null || !needleVal || needleVal.kind !== D.V.CONCRETE ||
      typeof needleVal.value !== 'string' || needleVal.value.length === 0) {
    return state;
  }
  const strVal = D.getReg(state, strReg);
  if (!isDefinitePrimitiveString(strVal)) return state;
  const needle = needleVal.value;
  let facts = null;
  for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
    const sk = SPECIAL_KEY_NAMES[i];
    if (sk.indexOf(needle) !== -1) {
      if (!facts) facts = new Set();
      facts.add('!sub:' + sk);
      facts.add('!' + sk);
      facts.add('!str:' + sk);
    }
  }
  if (!facts) return state;
  return addGuardFacts(state, defs, strReg, facts);
}

function addGuardFacts(state, defs, reg, tokens) {
  const add = tokens instanceof Set ? tokens : new Set(tokens);
  if (add.size === 0) return state;
  let keyExclOnly = null;
  for (const tok of add) {
    if (tok === '!__proto__' || tok === '!constructor' || tok === '!prototype' ||
        tok === '!str:__proto__' || tok === '!str:constructor' || tok === '!str:prototype' ||
        tok === '!sub:__proto__' || tok === '!sub:constructor' || tok === '!sub:prototype') {
      if (!keyExclOnly) keyExclOnly = new Set();
      keyExclOnly.add(tok);
    }
  }
  const applyToAtom = (vv) => {
    if (!vv || vv.kind === D.V.BOTTOM) return vv;
    if (vv.labels && vv.labels.size > 0) {
      return D.withSanitizedFor(vv, TF.unionFacts(add, vv.sanitizedFor));
    }
    if (keyExclOnly && (vv.kind === D.V.OPAQUE || vv.kind === D.V.TOP || vv.kind === D.V.STR_PATTERN)) {
      return D.withSanitizedFor(vv, TF.unionFacts(keyExclOnly, vv.sanitizedFor));
    }
    return vv;
  };
  let curReg = reg;
  const seen = new Set();
  while (curReg != null && !seen.has(curReg)) {
    seen.add(curReg);
    const v = D.getReg(state, curReg);
    const hasTaint = !!(v && v.labels && v.labels.size > 0);
    if (v && (hasTaint || keyExclOnly)) {
      let next;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        next = D.disjunctMap(v, applyToAtom);
      } else {
        next = applyToAtom(v);
      }
      if (next !== v) {
        state = D.refineReg(state, curReg, next);
        state = refineClosureCellIfRead(state, defs, curReg, next);
      }
    }
    state = refineImplicitProtoKeyReads(state, defs, curReg, add);
    // ECMA-262 §22.1.3.23: `String.prototype.slice(p, -q)` on immutable strings
    // is pure and deterministic — if `x.slice(p, -q)` provably excludes special
    // keys `K`, then `x` itself satisfies `sliceExcl(p, q, K)` on this branch.
    const curDef = defs && defs.get(curReg);
    if (curDef && curDef.op === OP.CALL && curDef.methodName === 'slice' &&
        curDef.thisArg != null && Array.isArray(curDef.args) && curDef.args.length >= 2 &&
        !(curDef.spreadIndices && curDef.spreadIndices.length > 0) &&
        !calleeIsUserFunction(state, curDef) &&
        !builtinMethodTampered(defs._ctx || null, state, curDef)) {
      const a0 = D.getReg(state, curDef.args[0]);
      const a1 = D.getReg(state, curDef.args[1]);
      if (a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'number' && Number.isInteger(a0.value) && a0.value >= 0 &&
          a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number' && Number.isInteger(a1.value) && a1.value < 0) {
        const slKeys = [];
        if (add.has('!__proto__') || add.has('!str:__proto__')) slKeys.push('__proto__');
        if (add.has('!constructor') || add.has('!str:constructor')) slKeys.push('constructor');
        if (add.has('!prototype') || add.has('!str:prototype')) slKeys.push('prototype');
        if (slKeys.length > 0) {
          const p = a0.value;
          const q = -a1.value;
          const baseVal = D.getReg(state, curDef.thisArg);
          const applySliceExcl = (bv) => {
            if (!bv || bv.kind !== D.V.OPAQUE || (bv.typeName && bv.typeName !== 'String' && bv.typeName !== 'string')) return bv;
            const prev = bv.sliceExcl;
            let nextKeys;
            if (prev && prev.p === p && prev.q === q && prev.keys) {
              let allPresent = true;
              for (let ki = 0; ki < slKeys.length; ki++) if (!prev.keys.has(slKeys[ki])) { allPresent = false; break; }
              if (allPresent) return bv;
              const u = new Set(prev.keys);
              for (let ki = 0; ki < slKeys.length; ki++) u.add(slKeys[ki]);
              nextKeys = D.freezeSet(Array.from(u).sort());
            } else {
              nextKeys = D.freezeSet(slKeys.slice().sort());
            }
            return Object.freeze(Object.assign({}, bv, {
              sliceExcl: Object.freeze({ p, q, keys: nextKeys }),
            }));
          };
          if (baseVal && baseVal.kind !== D.V.BOTTOM) {
            const nextBase = baseVal.kind === D.V.DISJUNCT
              ? D.disjunctMap(baseVal, applySliceExcl)
              : applySliceExcl(baseVal);
            if (nextBase !== baseVal) {
              state = D.refineReg(state, curDef.thisArg, nextBase);
              state = refineClosureCellIfRead(state, defs, curDef.thisArg, nextBase);
            }
          }
        }
      }
    }
    curReg = peelStringIdentityReg(state, defs, curReg);
  }
  return state;
}

// A `URL` object passed a scheme check (`u.protocol === 'https:'`) or an
// origin check (`u.origin === location.origin`, `originProven`).
//
//   * `u.href` is the serialised absolute URL, so it BEGINS with the
//     proven scheme (and origin): a prefix fact that survives appending
//     and is ASCII-decided (`TF.U_ASCII`).
//   * The constructor's raw input (and any `String(...)` wrapper) is only
//     known to RESOLVE to such a URL as a whole — `"x"` resolves to
//     https but `"x" + ":…"` need not — so it gets the whole-value fact
//     (WITHOUT `U_ASCII`, and ONLY when `u` was not mutated after construction).
//
// A scheme check never establishes an origin fact.
function refineUrlObjectSafeProtocol(state, defs, uReg, litProtocol, originProven) {
  const uVal = D.getReg(state, uReg);
  if (!uVal || uVal.typeName !== 'URL') return state;
  const hrefFacts = TF.closeAtom([TF.U_PREFIX + (originProven ? 'O' : 'S'), TF.U_ASCII]);
  const rawFacts = TF.closeAtom([TF.U_PREFIX + (originProven ? 'Wo' : 'W')]);
  const addFacts = (val, facts) => {
    if (!val || !val.labels || val.labels.size === 0) return val;
    return D.withSanitizedFor(val, TF.unionFacts(facts, val.sanitizedFor));
  };
  let urlMutated = false;
  if (uVal.kind === D.V.OBJECT && uVal.objId && state.heap) {
    const cell = D.overlayGet(state.heap, uVal.objId);
    if (cell && cell.fields) {
      if (D.cellMeta(cell, 'urlMutated')) urlMutated = true;
      const nf = Object.assign(Object.create(null), cell.fields);
      if (nf.href) nf.href = addFacts(nf.href, hrefFacts);
      if (litProtocol) nf.protocol = D.concrete(litProtocol, 'string', cell.origin);
      const nextCell = Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) }));
      state = D.withHeap(state, D.overlaySet(state.heap, uVal.objId, nextCell));
    }
  }
  if (urlMutated) return state;
  const uDef = defs.get(uReg);
  if (uDef && (uDef.op === OP.NEW || uDef.op === OP.CALL) && uDef.args && uDef.args.length >= 1) {
    let curRawReg = uDef.args[0];
    const rawSeen = new Set();
    while (curRawReg != null && !rawSeen.has(curRawReg)) {
      rawSeen.add(curRawReg);
      const rvNow = D.getReg(state, curRawReg);
      const rvSan = addFacts(rvNow, rawFacts);
      if (rvSan !== rvNow) state = D.refineReg(state, curRawReg, rvSan);
      const rDef = defs.get(curRawReg);
      if (rDef && rDef.op === OP.CALL && rDef.calleeName === 'String' &&
          rDef.args && rDef.args.length >= 1) {
        const calleeV = rDef.callee != null ? D.getReg(state, rDef.callee) : null;
        if (!calleeV || calleeV.kind !== D.V.CLOSURE) {
          curRawReg = rDef.args[0];
          continue;
        }
      }
      break;
    }
  }
  return state;
}

// The parsed regex (src/regex.js) denoted by a concrete regex Value, or
// null when the value is not a regex or the pattern is outside what the
// front end understands (then NO fact may be drawn from it).
function parsedRegexOf(reVal) {
  if (!reVal || reVal.kind !== D.V.CONCRETE || !reVal.value || typeof reVal.value !== 'object') return null;
  const parsed = RX.parseValue(reVal.value);
  return parsed && parsed.ok ? parsed : null;
}

// True iff a successful match of `reVal` proves the WHOLE subject is
// exactly `http:` or `https:` (any ASCII case).
function isSafeUrlProtocolRegex(reVal) {
  const parsed = parsedRegexOf(reVal);
  if (!parsed) return false;
  const g = RX.guardSummary(parsed);
  if (!g.wholeString) return false;
  const lang = RX.enumerateLanguage(g.body, RX.REGEX_FINITE_LANGUAGE_LIMIT, parsed.flags);
  if (!lang || lang.length === 0) return false;
  for (let i = 0; i < lang.length; i++) {
    const l = lang[i].toLowerCase();
    if (l !== 'http:' && l !== 'https:') return false;
  }
  return true;
}

// Extract the exact finite list of concrete untainted primitive values from an
// exact Array, Set, or Map (keys) heap cell. Returns null if the collection is
// widened, imprecise, or contains any non-concrete or tainted entry.
//
// `methodName` is the membership method being called: it must be the
// builtin of that collection kind (`includes` / `indexOf` on an Array,
// `has` on a Set or Map) and must not be shadowed by an own property of
// the object (`list.includes = () => true`).
function extractExactConcreteCollectionValues(state, recvVal, methodName, mustContain) {
  if (!recvVal || recvVal.kind !== D.V.OBJECT || !recvVal.objId || !state.heap) return null;
  const cell = D.overlayGet(state.heap, recvVal.objId);
  if (!cell || !cell.fields || cell.kind === 'Proxy') return null;
  if (mustContain && cell.isSummary) return null;
  const fields = cell.fields;
  if (Object.prototype.hasOwnProperty.call(fields, methodName)) return null;
  if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, methodName)) return null;
  const isArrayCell = cell.kind === 'Array' || recvVal.typeName === 'Array';
  const isSetCell = !isArrayCell && (cell.kind === 'Set' || recvVal.typeName === 'Set');
  const isMapCell = !isArrayCell && !isSetCell && (cell.kind === 'Map' || recvVal.typeName === 'Map');
  if (methodName === 'has' ? !(isSetCell || isMapCell) : !isArrayCell) return null;
  const isCleanPrim = (v) =>
    v && v.kind === D.V.CONCRETE &&
    (!v.labels || v.labels.size === 0) &&
    (typeof v.value !== 'object' || v.value === null);

  const collectCleanPrims = (v, out) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(v);
    if (vs.length === 0) return false;
    for (let vi = 0; vi < vs.length; vi++) {
      const vv = vs[vi];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.labels && vv.labels.size > 0) return false;
      if (vv.kind === D.V.CONCRETE) {
        if (typeof vv.value === 'object' && vv.value !== null) return false;
        out.push(vv.value);
      } else if (!mustContain && vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
        for (let oi = 0; oi < vv.values.length; oi++) {
          const x = vv.values[oi];
          if (typeof x === 'object' && x !== null) return false;
          out.push(x);
        }
      } else {
        return false;
      }
    }
    return true;
  };

  if (cell.kind === 'Array' || recvVal.typeName === 'Array') {
    const anyV = D.cellMeta(cell, 'any');
    const isWidened = !!D.cellMeta(cell, 'widened');
    if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) return null;
    if (cell.proto || cell.protos || cell.protoUnknown) return null;
    const lenV = fields.length;
    if (mustContain) {
      if (anyV || isWidened) return null;
      if (!lenV || lenV.kind !== D.V.CONCRETE || typeof lenV.value !== 'number' ||
          !Number.isInteger(lenV.value) || lenV.value < 0) return null;
      const out = [];
      for (let i = 0; i < lenV.value; i++) {
        const k = String(i);
        if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, k)) return null;
        if (!Object.prototype.hasOwnProperty.call(fields, k)) return null;
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) return null;
        if (!isCleanPrim(fields[k])) return null;
        out.push(fields[k].value);
      }
      return out;
    }
    if (isWidened && !anyV) return null;
    // Over-approximation for allowlist membership (`arr.indexOf(x) !== -1` /
    // `arr.includes(x)`): when an Array has no opaqueSource/computedWrite and
    // any summary `meta.any` is itself a finite set of clean concrete primitives,
    // its possible elements are bounded by the union of its numeric-index fields
    // and `meta.any` (plus `undefined` on holes for `includes`).
    if (cell.getters) {
      for (const gk in cell.getters) {
        if (/^\d+$/.test(gk)) return null;
      }
    }
    const out = [];
    const seen = new Set();
    const pushUnique = (x) => {
      const tk = (typeof x) + ':' + String(x);
      if (!seen.has(tk)) { seen.add(tk); out.push(x); }
    };
    if (anyV) {
      const anyVals = [];
      if (!collectCleanPrims(anyV, anyVals)) return null;
      for (let vi = 0; vi < anyVals.length; vi++) pushUnique(anyVals[vi]);
    }
    const isExactConcLen = !anyV && !isWidened &&
      !!(lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
      Number.isInteger(lenV.value) && lenV.value >= 0);
    let anyHole = !!D.cellMeta(cell, 'hasHoles');
    if (isExactConcLen) {
      for (let i = 0; i < lenV.value; i++) {
        const k = String(i);
        if (!Object.prototype.hasOwnProperty.call(fields, k)) {
          anyHole = true;
          continue;
        }
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) anyHole = true;
        const vals = [];
        if (!collectCleanPrims(fields[k], vals)) return null;
        for (let vi = 0; vi < vals.length; vi++) pushUnique(vals[vi]);
      }
    } else {
      for (const k in fields) {
        if (!/^\d+$/.test(k)) continue;
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) anyHole = true;
        const vals = [];
        if (!collectCleanPrims(fields[k], vals)) return null;
        for (let vi = 0; vi < vals.length; vi++) pushUnique(vals[vi]);
      }
    }
    if (anyHole && methodName === 'includes') pushUnique(undefined);
    return out;
  }
  if (cell.kind === 'Set' || recvVal.typeName === 'Set') {
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'opaqueSource')) return null;
    const szV = fields.size;
    if (!szV || szV.kind !== D.V.CONCRETE || typeof szV.value !== 'number' ||
        !Number.isInteger(szV.value) || szV.value < 0) return null;
    if (mustContain && cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0) return null;
    const entries = cell.entries || Object.create(null);
    const numKeys = [];
    for (const k in entries) {
      if (!/^\d+$/.test(k)) return null;
      numKeys.push(Number(k));
    }
    numKeys.sort((a, b) => a - b);
    const out = [];
    for (let i = 0; i < numKeys.length; i++) {
      const v = entries[String(numKeys[i])];
      if (!isCleanPrim(v)) return null;
      out.push(v.value);
    }
    if (mustContain && out.length !== szV.value) return null;
    return out;
  }
  if (cell.kind === 'Map' || recvVal.typeName === 'Map') {
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'opaqueSource')) return null;
    if (mustContain) {
      if (cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0) return null;
      const szV = fields.size;
      if (!szV || szV.kind !== D.V.CONCRETE || typeof szV.value !== 'number' ||
          !Number.isInteger(szV.value) || szV.value < 0) return null;
    }
    const keysMeta = D.cellMeta(cell, 'keys');
    if (keysMeta) {
      if (keysMeta.labels && keysMeta.labels.size > 0) return null;
      const kvs = D.disjunctVariants(keysMeta);
      for (let i = 0; i < kvs.length; i++) {
        const kv = kvs[i];
        if (!kv) return null;
        if (kv.kind === D.V.CONCRETE) {
          if (typeof kv.value === 'object' && kv.value !== null) return null;
        } else if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
          if (kv.values.some(x => typeof x === 'object' && x !== null)) return null;
        } else {
          return null;
        }
      }
    }
    const entries = cell.entries || Object.create(null);
    const out = [];
    for (const k in entries) {
      if (k.startsWith('string:')) out.push(k.slice('string:'.length));
      else if (k.startsWith('number:')) out.push(Number(k.slice('number:'.length)));
      else if (k.startsWith('boolean:')) out.push(k.slice('boolean:'.length) === 'true');
      else return null;
    }
    if (mustContain && out.length !== fields.size.value) return null;
    return out;
  }
  return null;
}

// Extract the exact finite list of concrete own (and optionally inherited) keys
// from an exact non-widened plain object heap cell. Supports:
//   - `truthyOnly`: skip keys whose stored value is concrete falsy (`if (OK[k])`)
//   - `equalsLit`:  skip keys whose stored value cannot equal `equalsLit` (`if (OK[k] === true)`)
//   - `includeProto`: walk custom `cell.proto` chain and append standard
//     `Object.prototype` keys unless `cell.nullProto` is true
function extractExactConcreteObjectKeys(state, objVal, opts) {
  if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId || !state.heap) return null;
  if (D.disjunctVariants(objVal).length !== 1) return null;
  const cell = D.overlayGet(state.heap, objVal.objId);
  if (!cell || !cell.fields || (cell.kind !== 'object' && cell.kind !== 'Object')) return null;
  if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'urlParamsBacked') ||
      D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) return null;
  const keys = [];
  const keySet = new Set();
  const shadowed = new Set();
  const hasEqFilter = opts && Object.prototype.hasOwnProperty.call(opts, 'equalsLit');
  const pushKey = (k) => {
    if (!keySet.has(k)) { keySet.add(k); keys.push(k); }
  };
  const collectCellKeys = (c) => {
    const flds = c.fields;
    const maybeAbs = c.maybeAbsentFields || null;
    for (const k in flds) {
      if (shadowed.has(k)) continue;
      if (!maybeAbs || !maybeAbs.has(k)) shadowed.add(k);
      const v = flds[k];
      if (opts && opts.truthyOnly) {
        if (v && v.kind === D.V.CONCRETE && !v.value) continue;
      }
      if (hasEqFilter) {
        if (v && v.kind === D.V.CONCRETE && v.value !== opts.equalsLit) continue;
      }
      pushKey(k);
    }
    if (c.getters) {
      for (const k in c.getters) {
        if (shadowed.has(k)) continue;
        shadowed.add(k);
        // Getters can return arbitrary values, so never filter them out by truthyOnly/equalsLit.
        pushKey(k);
      }
    }
    if (c.setters && !(opts && opts.truthyOnly) && !hasEqFilter) {
      for (const k in c.setters) {
        if (shadowed.has(k)) continue;
        shadowed.add(k);
        pushKey(k);
      }
    }
  };
  collectCellKeys(cell);
  if (opts && (opts.includeProto || opts.includeCustomProto)) {
    if (cell.protoUnknown || cell.classChain) return null;
    const wantObjectProto = !!opts.includeProto;
    const appendObjectProto = () => {
      if (!wantObjectProto) return;
      for (let i = 0; i < OBJECT_PROTO_KEYS.length; i++) {
        const pk = OBJECT_PROTO_KEYS[i];
        if (!shadowed.has(pk)) pushKey(pk);
      }
    };
    const startProtos = D.cellProtos(cell);
    if (startProtos.length === 0) {
      if (!cell.nullProto) appendObjectProto();
    } else {
      const work = [];
      const visitedProto = new Set([objVal.objId]);
      for (let i = 0; i < startProtos.length; i++) {
        if (typeof startProtos[i] === 'string') work.push(startProtos[i]);
      }
      while (work.length > 0) {
        const protoId = work.pop();
        if (visitedProto.has(protoId)) continue;
        visitedProto.add(protoId);
        if (protoId === 'builtin:Object.prototype') {
          appendObjectProto();
          continue;
        }
        const pCell = D.overlayGet(state.heap, protoId);
        if (!pCell || !pCell.fields) return null;
        if (D.cellMeta(pCell, 'any') || D.cellMeta(pCell, 'widened') || D.cellMeta(pCell, 'urlParamsBacked') ||
            D.cellMeta(pCell, 'opaqueSource') || D.cellMeta(pCell, 'computedWrite') ||
            pCell.protoUnknown || pCell.classChain) return null;
        collectCellKeys(pCell);
        if (pCell.nullProto) continue;
        const nextProtos = D.cellProtos(pCell);
        if (nextProtos.length === 0) {
          appendObjectProto();
          continue;
        }
        for (let i = 0; i < nextProtos.length; i++) {
          const np = nextProtos[i];
          if (typeof np === 'string' && !visitedProto.has(np)) work.push(np);
        }
      }
    }
  }
  return keys;
}

function refineByConcreteAllowlist(state, defs, targetReg, allowedVals, opts) {
  if (targetReg == null || !Array.isArray(allowedVals)) return state;
  const targetVal = D.getReg(state, targetReg);
  if (!targetVal) return state;
  if (allowedVals.length === 0) {
    return D.refineReg(state, targetReg, D.bottom());
  }
  const coerceToString = !!(opts && opts.coerceToString);
  const valMatchesAllowed = (val) => allowedVals.some(v =>
    v === val || (Number.isNaN(v) && Number.isNaN(val)) ||
    (coerceToString && typeof v === 'string' && typeof val !== 'symbol' && v === String(val))
  );
  const tDef = defs.get(targetReg);
  if (tDef && tDef.op === OP.GET_PROP && tDef.propName === 'protocol') {
    // WHATWG URL.protocol always ends with ':'; non-colon Object.prototype
    // keys (e.g. 'toString') can never match a URL's protocol.
    const colonVals = allowedVals.filter(v => typeof v === 'string' && v.endsWith(':'));
    const allSafeProto = colonVals.length > 0 && colonVals.every(v => v === 'http:' || v === 'https:');
    if (allSafeProto) {
      state = refineUrlObjectSafeProtocol(
        state, defs, tDef.object, colonVals.length === 1 ? colonVals[0] : null, false
      );
    }
  } else if (tDef && tDef.op === OP.GET_PROP && tDef.propName === 'origin') {
    const origVals = allowedVals.filter(v => typeof v === 'string' && v.indexOf('://') !== -1);
    const allSafeOrigin = origVals.length > 0 && origVals.every(v => /^https?:\/\/[^/?#]+$/i.test(v));
    if (allSafeOrigin) {
      state = refineUrlObjectSafeProtocol(state, defs, tDef.object, null, true);
    }
  }
  if (targetVal.kind === D.V.CONCRETE) {
    return valMatchesAllowed(targetVal.value) ? state : D.refineReg(state, targetReg, D.bottom());
  }
  const allAllowedStrings = allowedVals.every(v => typeof v === 'string');
  const targetIsDefiniteString = (() => {
    const vs = D.disjunctVariants(targetVal);
    if (vs.length === 0) return false;
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.every(x => typeof x === 'string')) continue;
      if (vv.kind === D.V.STR_PATTERN) continue;
      if (vv.kind === D.V.OPAQUE && (vv.typeName === 'String' || vv.typeName === 'string')) continue;
      return false;
    }
    return true;
  })();
  const targetIsDefinitePrim = (() => {
    const vs = D.disjunctVariants(targetVal);
    if (vs.length === 0) return false;
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE && (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) continue;
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
      if (vv.kind === D.V.OPAQUE && (vv.typeName === 'String' || vv.typeName === 'string' ||
          vv.typeName === 'Number' || vv.typeName === 'number' ||
          vv.typeName === 'Boolean' || vv.typeName === 'boolean' ||
          vv.typeName === 'BigInt' || vv.typeName === 'bigint' ||
          vv.typeName === 'Symbol' || vv.typeName === 'symbol')) continue;
      return false;
    }
    return true;
  })();
  if (targetVal.kind === D.V.ONE_OF) {
    const kept = targetVal.values.filter(valMatchesAllowed);
    if (kept.length === 0) return D.refineReg(state, targetReg, D.bottom());
    let narrowed = kept.length === 1
      ? D.concrete(kept[0], targetVal.typeName, targetVal.provenance, targetVal.labels)
      : D.oneOf(kept, targetVal.typeName, targetVal.provenance, targetVal.labels);
    if (targetVal.formula) narrowed = D.withFormula(narrowed, targetVal.formula);
    if (targetVal.assumptionIds && targetVal.assumptionIds.length > 0) {
      narrowed = D.withAssumptionIds(narrowed, targetVal.assumptionIds);
    }
    if (targetVal.sanitizedFor && narrowed.labels && narrowed.labels.size > 0) {
      narrowed = D.withSanitizedFor(narrowed, targetVal.sanitizedFor);
    }
    state = D.refineReg(state, targetReg, narrowed);
    state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
  } else if ((!coerceToString || (allAllowedStrings && targetIsDefiniteString)) && allowedVals.length <= 32) {
    // ECMA-262 §23.1.3.13 / §23.1.3.14 / §24.1.3.7 / §24.2.3.6: exact membership
    // (`===` / `SameValueZero`) in a finite concrete primitive allowlist narrows
    // `targetVal` to the compatible subset of `allowedVals`, preserving taint
    // labels, provenance, formula, and assumption chain.
    const compat = [];
    const seenCompat = new Set();
    const primMatchesTypeName = (tn, litType) => {
      if (tn === 'String' || tn === 'string') return litType === 'string';
      if (tn === 'Number' || tn === 'number') return litType === 'number';
      if (tn === 'Boolean' || tn === 'boolean') return litType === 'boolean';
      if (tn === 'BigInt' || tn === 'bigint') return litType === 'bigint';
      if (tn === 'Symbol' || tn === 'symbol') return litType === 'symbol';
      if (tn === 'undefined') return litType === 'undefined';
      if (tn === 'null') return litType === 'null';
      return false;
    };
    const strictVariantMatchesPrim = (vv, av) => {
      if (!vv || vv.kind === D.V.BOTTOM) return false;
      const eq = D.refineEq(vv, av);
      if (!eq || eq.kind === D.V.BOTTOM) return false;
      const avIsPrim = av === null || (typeof av !== 'object' && typeof av !== 'function');
      if (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD || vv.kind === D.V.KEY_LIST) {
        return !avIsPrim;
      }
      const litType = av === null ? 'null' : (av === undefined ? 'undefined' : typeof av);
      if (vv.kind === D.V.INTERVAL) {
        return typeof av === 'number' && !Number.isNaN(av) &&
          av >= vv.lo && av <= vv.hi && (vv.isInt === false || Number.isInteger(av));
      }
      if (vv.kind === D.V.STR_PATTERN) {
        return typeof av === 'string' &&
          (!vv.prefix || av.startsWith(vv.prefix)) &&
          (!vv.suffix || av.endsWith(vv.suffix)) &&
          (!vv.prefix || !vv.suffix || av.length >= vv.prefix.length + vv.suffix.length) &&
          !(vv.sanitizedFor && vv.sanitizedFor.has('!' + av));
      }
      if (vv.kind === D.V.OPAQUE) {
        if (vv.typeName) {
          if (!primMatchesTypeName(vv.typeName, litType)) return false;
        } else if (vv.typeNames && vv.typeNames.size > 0) {
          let anyOk = false;
          for (const tn of vv.typeNames) {
            if (primMatchesTypeName(tn, litType)) { anyOk = true; break; }
          }
          if (!anyOk) return false;
        }
        if (typeof av === 'string') {
          if (vv.sanitizedFor && vv.sanitizedFor.has('!' + av)) return false;
          if (vv.strPattern) {
            const sp = vv.strPattern;
            if (sp.prefix && !av.startsWith(sp.prefix)) return false;
            if (sp.suffix && !av.endsWith(sp.suffix)) return false;
            if (sp.exactLength !== undefined && av.length !== sp.exactLength) return false;
            if (sp.minLength !== undefined && av.length < sp.minLength) return false;
            if (sp.maxLength !== undefined && av.length > sp.maxLength) return false;
          }
        }
      }
      return true;
    };
    const targetVariants = D.disjunctVariants(targetVal);
    const matchedVariants = new Set();
    for (let ai = 0; ai < allowedVals.length; ai++) {
      const av = allowedVals[ai];
      if (typeof av === 'string' && targetVal.sanitizedFor && targetVal.sanitizedFor.has('!' + av)) continue;
      let anyMatch = false;
      for (let vi = 0; vi < targetVariants.length; vi++) {
        if (strictVariantMatchesPrim(targetVariants[vi], av)) {
          anyMatch = true;
          matchedVariants.add(targetVariants[vi]);
        }
      }
      if (anyMatch) {
        const tk = (typeof av) + ':' + String(av);
        if (!seenCompat.has(tk)) { seenCompat.add(tk); compat.push(av); }
      }
    }
    if (compat.length === 0) {
      return D.refineReg(state, targetReg, D.bottom());
    }
    let narrowed = compat.length === 1
      ? D.concrete(compat[0], undefined, targetVal.provenance, targetVal.labels)
      : D.oneOf(compat, undefined, targetVal.provenance, targetVal.labels);
    let effFormula = targetVal.formula || null;
    if (!effFormula && matchedVariants.size > 0) {
      let commonF = undefined;
      for (const mv of matchedVariants) {
        const f = mv && mv.formula;
        if (!f) { commonF = null; break; }
        if (commonF === undefined) commonF = f;
        else if (commonF !== f && commonF.expr !== f.expr) { commonF = null; break; }
      }
      if (commonF) effFormula = commonF;
    }
    if (effFormula) narrowed = D.withFormula(narrowed, effFormula);
    if (targetVal.assumptionIds && targetVal.assumptionIds.length > 0) {
      narrowed = D.withAssumptionIds(narrowed, targetVal.assumptionIds);
    }
    if (targetVal.sanitizedFor && narrowed.labels && narrowed.labels.size > 0) {
      narrowed = D.withSanitizedFor(narrowed, targetVal.sanitizedFor);
    }
    state = D.refineReg(state, targetReg, narrowed);
    state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
  }
  // When membership is exact (or coerced from a primitive) and the allowlist
  // excludes prototype-pollution special keys, attach the corresponding
  // negative key facts even when the allowlist exceeds the OneOf width cap.
  if (!coerceToString || targetIsDefinitePrim) {
    const allowedStrSet = new Set();
    for (let ai = 0; ai < allowedVals.length; ai++) {
      const av = allowedVals[ai];
      if (typeof av === 'string') allowedStrSet.add(av);
      else if (coerceToString && typeof av !== 'symbol') allowedStrSet.add(String(av));
    }
    const specialAbsent = [];
    if (!allowedStrSet.has('__proto__')) specialAbsent.push('!__proto__');
    if (!allowedStrSet.has('constructor')) specialAbsent.push('!constructor');
    if (!allowedStrSet.has('prototype')) specialAbsent.push('!prototype');
    if (specialAbsent.length > 0) {
      state = addGuardFacts(state, defs, targetReg, D.freezeSet(specialAbsent));
    }
  }
  // The value is one of a finite set of developer-written literals: its
  // facts are whatever all of those literals satisfy.
  const literalFacts = TF.factsFromLiterals(allowedVals);
  if (literalFacts) state = addGuardFacts(state, defs, targetReg, literalFacts);
  // Record the membership in the path condition too, so it is visible to
  // the solver and to path-entailment checks (message-origin trust).
  const tv = D.getReg(state, targetReg);
  const tf = tv && tv.formula;
  if (tf && tf.stringResult && !tf.incompatible && allAllowedStrings) {
    const eqs = [];
    let ok = true;
    for (let i = 0; i < allowedVals.length; i++) {
      const eq = SMT.mkCmp('===', tf, SMT.mkConst(allowedVals[i]));
      if (!eq || eq.incompatible) { ok = false; break; }
      eqs.push(eq);
    }
    const member = ok ? SMT.mkOrMany(eqs) : null;
    if (member) state = D.withPath(state, state.path ? SMT.mkAnd(state.path, member) : member);
  }
  return state;
}

// What a successful `re.test(s)` / `re.exec(s)` / `s.match(re)` proves
// about the whole subject string, as fact tokens (src/taint-facts.js).
//
// The regex is parsed by the engine's regex front end and the facts are
// derived from its AST: only when EVERY top-level alternative is anchored
// at both ends (and the regex is not multiline) does a match constrain
// the whole string — `/^a|b$/` is `(^a)|(b$)` and proves nothing. A
// pattern the front end cannot classify yields no fact.
//
// A global / sticky regex resumes at `lastIndex`. Facts are only drawn
// from start-anchored patterns, and `^` (non-multiline) can only match
// at index 0, so a successful match implies the scan covered the whole
// string even when `lastIndex` was not 0.
function sanitizesForAnchoredRegex(reVal) {
  const parsed = parsedRegexOf(reVal);
  if (!parsed) return null;
  const facts = TF.factsFromRegexGuard(parsed);
  return facts ? Array.from(facts) : null;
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
  for (const [reg, value] of D.overlayEntries(refined.regs)) {
    if (value && value.kind === D.V.BOTTOM) {
      const orig = D.getReg(original, reg);
      if (!orig || orig.kind !== D.V.BOTTOM) return true;
    }
  }
  return false;
}
module.exports = {
  refineForBranch,
  refineClosureCellIfRead,
  refineImplicitProtoKeyReads,
  fnReturnsParamIndex,
  noteMethodTamper,
  refinementContradicts,
  resolveDynRef,
};
