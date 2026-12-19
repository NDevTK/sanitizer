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
        st = D.setReg(st, ins.dest, incVal);
        st = refineClosureCellIfRead(st, defs, ins.dest, incVal);
      }
    }
  }
  return st;
}

function refineForBranch(state, condReg, defs, taken, db, fromBlock, blocks, curBlockId, ctx) {
  const operands = [state];
  const ops = [{ k: 'eval', reg: condReg, taken, from: fromBlock, cur: curBlockId, sub: false }];
  while (ops.length > 0) {
    const op = ops.pop();
    if (op.k === 'eval') {
      const s = operands.pop();
      const provenPhis = [];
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
}

function refineSplit(mode, state, taken, lhsReg, lhsBlock, rhsReg, rhsBlock, syncPhi) {
  return { __refineSplit: true, mode, state, taken, lhsReg, lhsBlock, rhsReg, rhsBlock, syncPhi: syncPhi || null };
}

const FALSY_PRIMITIVES = Object.freeze([false, 0, -0, 0n, '', null, undefined, NaN]);
const FALSY_NUMBERS = Object.freeze([0, -0, NaN]);
const SPECIAL_KEY_NAMES = Object.freeze(['__proto__', 'constructor', 'prototype']);
const SPECIAL_KEY_FACT_SETS = new Map([
  ['__proto__', D.freezeSet(['!__proto__'])],
  ['constructor', D.freezeSet(['!constructor'])],
  ['prototype', D.freezeSet(['!prototype'])],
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
  'GlobalNumberCtor', 'GlobalBooleanCtor', 'GlobalRegExpCtor', 'GlobalDateCtor',
  'GlobalMapCtor', 'GlobalSetCtor', 'GlobalPromiseCtor', 'GlobalErrorCtor',
  'RegExp', 'Date', 'Map', 'Set', 'WeakMap', 'WeakSet', 'Promise', 'Error',
  'URL', 'URLSearchParams', 'FormData', 'Headers', 'Request', 'Response', 'Blob',
]);

function isDefiniteArray(state, v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.OBJECT && v.objId) {
    if (v.objId === 'builtin:Array.prototype') return true;
    if (state && state.heap) {
      const cell = D.overlayGet(state.heap, v.objId);
      return !!(cell && cell.kind === 'Array');
    }
  }
  return v.kind === D.V.OPAQUE && v.typeName === 'Array';
}

function isDefiniteNonArray(state, v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
      v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) {
    return true;
  }
  if (v.kind === D.V.OBJECT && v.objId) {
    if (v.objId === 'builtin:Array.prototype') return false;
    if (state && state.heap) {
      const cell = D.overlayGet(state.heap, v.objId);
      if (cell && cell.kind !== 'Array' && cell.kind !== 'Proxy') return true;
    }
  }
  if (v.kind === D.V.OPAQUE && v.typeName && NON_ARRAY_OPAQUE_TYPES.has(v.typeName)) {
    return true;
  }
  return false;
}

function hasCustomToStringTag(cell) {
  if (!cell || !cell.symbols) return false;
  return Object.prototype.hasOwnProperty.call(cell.symbols, 'toStringTag') ||
    Object.prototype.hasOwnProperty.call(cell.symbols, 'Symbol.toStringTag');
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
  if (v.kind === D.V.INTERVAL) return '[object Number]';
  if (v.kind === D.V.BOUND_METHOD) return '[object Function]';
  if (v.kind === D.V.CLOSURE) {
    if (v.objId && state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, v.objId))) {
      return null;
    }
    const fn = ctx && ctx.fnIndex && v.fnId ? ctx.fnIndex.get(v.fnId) : null;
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
    if (!cell || cell.kind === 'Proxy' || D.cellMeta(cell, 'opaqueSource')) return null;
    if (hasCustomToStringTag(cell)) return null;
    if (cell.protoUnknown || cell.protos) return null;
    if (cell.proto !== undefined && cell.proto !== null &&
        cell.proto !== 'builtin:Object.prototype' &&
        !(cell.kind === 'Array' && cell.proto === 'builtin:Array.prototype')) {
      return null;
    }
    if (cell.kind === 'Array') return '[object Array]';
    if (cell.kind === 'Object' || cell.kind === 'object') return '[object Object]';
    if (cell.kind === 'RegExp') return '[object RegExp]';
    if (cell.kind === 'Date') return '[object Date]';
    if (cell.kind === 'Map') return '[object Map]';
    if (cell.kind === 'Set') return '[object Set]';
    if (cell.kind === 'Arguments') return '[object Arguments]';
    if (cell.kind === 'Error') return '[object Error]';
    return null;
  }
  if (v.kind === D.V.OPAQUE && v.typeName) {
    if (v.typeName === 'String') return '[object String]';
    if (v.typeName === 'Number') return '[object Number]';
    if (v.typeName === 'Boolean') return '[object Boolean]';
    if (v.typeName === 'Function' || (v.typeName.startsWith('Global') && v.typeName.endsWith('Ctor'))) {
      return '[object Function]';
    }
    if (v.typeName === 'Array') return '[object Array]';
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
      if (!v.typeName && !v.domCell && !v.boundCall && !v.entityId && !v.formula) {
        return preserveMeta(D.oneOf(FALSY_PRIMITIVES, null, v.provenance, v.labels), null);
      }
    } else if (!v.typeName && !v.notNull) {
      // ECMA-262 §7.1.2: ToBoolean(null) is false, so any truthy value is !== null.
      return Object.freeze(Object.assign({}, v, { notNull: true }));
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
  let c = cell;
  const seen = new Set();
  let acc = null;
  while (c) {
    if (seen.has(c)) return null;
    seen.add(c);
    if (!c.fields || c.kind === 'Proxy' || c.protoUnknown || c.protos || c.builtinBase) return null;
    if (c.getters && Object.prototype.hasOwnProperty.call(c.getters, propName)) return null;
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'opaqueSource') ||
        D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'widened')) {
      return null;
    }
    if (Object.prototype.hasOwnProperty.call(c.fields, propName)) {
      const fv = c.fields[propName];
      const isMaybeAbsent = !!(c.maybeAbsentFields && c.maybeAbsentFields.has(propName));
      acc = acc ? D.join(acc, fv) : fv;
      if (!isMaybeAbsent) return acc;
    }
    if (!c.proto) {
      if (c.nullProto) {
        const undef = D.concrete(undefined, undefined, null);
        return acc ? D.join(acc, undef) : undef;
      }
      if (c.kind !== 'Object' && c.kind !== 'object') return null;
      if (OBJECT_PROTO_KEY_SET.has(propName)) return null;
      const objProto = D.overlayGet(state.heap, 'builtin:Object.prototype');
      if (objProto) {
        if ((objProto.fields && Object.prototype.hasOwnProperty.call(objProto.fields, propName)) ||
            (objProto.getters && Object.prototype.hasOwnProperty.call(objProto.getters, propName)) ||
            D.cellMeta(objProto, 'any') || D.cellMeta(objProto, 'computedWrite') ||
            D.cellMeta(objProto, 'widened') || D.cellMeta(objProto, 'opaqueSource')) {
          return null;
        }
      }
      const undef = D.concrete(undefined, undefined, null);
      return acc ? D.join(acc, undef) : undef;
    }
    c = D.overlayGet(state.heap, c.proto);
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
      const cell = D.overlayGet(state.heap, vv.objId);
      const fv = cell ? readExactVariantProp(state, cell, propDef.propName) : null;
      if (fv && !keepFieldFn(fv)) continue;
    }
    kept.push(vv);
  }
  if (kept.length > 0 && kept.length < recvVal.variants.length) {
    const narrowedRecv = D.disjunct(kept, recvVal.provenance);
    state = D.setReg(state, propDef.object, narrowedRecv);
    state = refineClosureCellIfRead(state, defs, propDef.object, narrowedRecv);
  }
  return state;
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
  const cwAllowsKey = (c, fact) => {
    const cw = D.cellMeta(c, 'computedWrite');
    if (!cw) return true;
    if (D.truthiness(cw) === true) return true;
    const cwKey = D.cellMeta(c, 'computedWriteKey');
    const cwKeyVars = cwKey ? D.disjunctVariants(cwKey) : [];
    return cwKeyVars.length > 0 &&
      cwKeyVars.every(kv => kv && kv.sanitizedFor && kv.sanitizedFor.has(fact));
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
    if (!cwAllowsKey(pc, '!__proto__')) protoInheritedOk = false;
    if (!cwAllowsKey(pc, '!constructor')) ctorInheritedOk = false;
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
  let excludeProto = true;
  let excludeCtor = true;
  let excludePrototype = true;
  let sawArrayProtoInherited = false;
  let sawArrayCtorInherited = false;
  const ownDefTruthy = (cell, k, fact) => {
    if (!cell || cell.kind === 'Proxy' || !cell.fields) return false;
    if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') ||
        D.cellMeta(cell, 'hasDeletedProp')) return false;
    if (!cwAllowsKey(cell, fact)) return false;
    if (!Object.prototype.hasOwnProperty.call(cell.fields, k)) return false;
    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) return false;
    if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, k)) return false;
    return D.truthiness(cell.fields[k]) === true;
  };
  for (let oi = 0; oi < objVars.length && (excludeProto || excludeCtor || excludePrototype); oi++) {
    const ov = objVars[oi];
    if (!ov || ov.kind === D.V.BOTTOM) continue;
    if (ov.kind !== D.V.OBJECT || !ov.objId) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; break;
    }
    if (ov.objId === 'builtin:Object.prototype') {
      // `Object.prototype.__proto__` is `null` (not `undefined`, but falsy),
      // while `Object.prototype.constructor` is truthy `%Object%`.
      if (!strictUndefinedOnly || !protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      excludePrototype = false;
      continue;
    }
    if (ov.objId === 'builtin:Array.prototype') {
      if (!protoInheritedOk) excludeProto = false;
      if (!ctorInheritedOk) excludeCtor = false;
      sawArrayProtoInherited = true;
      sawArrayCtorInherited = true;
      excludePrototype = false;
      continue;
    }
    if (ov.objId.startsWith('builtin:')) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; break;
    }
    const cell = D.overlayGet(state.heap, ov.objId);
    if (!cell || cell.kind === 'Proxy' ||
        (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) {
      excludeProto = false; excludeCtor = false; excludePrototype = false; break;
    }
    if (excludePrototype && !ownDefTruthy(cell, 'prototype', '!prototype')) {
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
      !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'any');
    if (excludeProto && !ownDefTruthy(cell, '__proto__', '!__proto__')) {
      const shadowed = (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, '__proto__')) ||
        (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, '__proto__'));
      if (!protoInheritedOk || !inheritsObjProto || shadowed || !cwAllowsKey(cell, '!__proto__')) {
        excludeProto = false;
      } else if (isArr) {
        sawArrayProtoInherited = true;
      }
    }
    if (excludeCtor && !ownDefTruthy(cell, 'constructor', '!constructor')) {
      const shadowed = (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, 'constructor')) ||
        (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, 'constructor'));
      if (!ctorInheritedOk || !inheritsObjProto || shadowed || !cwAllowsKey(cell, '!constructor')) {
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
  const facts = [];
  if (excludeProto) facts.push('!__proto__');
  if (excludeCtor) facts.push('!constructor');
  if (excludePrototype) facts.push('!prototype');
  if (facts.length === 0) return state;
  return addGuardFacts(state, defs, keyReg, D.freezeSet(facts));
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
      state = D.setReg(state, condReg, narrowed);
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
                  return D.setReg(state, condReg, D.bottom());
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
                  return D.setReg(state, condReg, D.bottom());
                }
              } else {
                if (lhsTr === false && rhsTr === false) {
                  return D.setReg(state, condReg, D.bottom());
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
                  return D.setReg(state, condReg, D.bottom());
                }
              } else {
                if (lhsTr === true && rhsTr === true) {
                  return D.setReg(state, condReg, D.bottom());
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
  if (curReg !== condReg && curVal) {
    const narrowedCur = narrowValByTruthiness(curVal, curTaken);
    if (narrowedCur !== curVal && !(sub && narrowedCur.kind === D.V.BOTTOM)) {
      state = D.setReg(state, curReg, narrowedCur);
      state = refineClosureCellIfRead(state, defs, curReg, narrowedCur);
      curVal = narrowedCur;
    }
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
      state = D.setReg(state, curReg, narrowed);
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
      state = D.setReg(state, curReg, narrowed);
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
          state = D.setReg(state, def.key, narrowed);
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
    if (def.methodName === 'hasOwn' && def.thisArg != null && def.args && def.args.length >= 2) {
      const recvVal = D.getReg(state, def.thisArg);
      if (TDB.builtinNameOf(db, recvVal) === 'Object') {
        hasOwnObjReg = def.args[0];
        hasOwnKeyReg = def.args[1];
      }
    } else if (def.methodName === 'hasOwnProperty' && def.thisArg != null && def.args && def.args.length >= 1) {
      hasOwnObjReg = def.thisArg;
      hasOwnKeyReg = def.args[0];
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
                D.cellMeta(hc, 'opaqueSource') || D.cellMeta(hc, 'any')) {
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
                    D.cellMeta(opCell, 'hasDeletedProp') || D.cellMeta(opCell, 'computedWrite') ||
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
                const excluded = cwKeyVars.length > 0 &&
                  cwKeyVars.every(kv => kv && kv.sanitizedFor && kv.sanitizedFor.has(fact));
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
      const ownVal = D.collectOwnObjectValues(nextState, hasOwnObjVal, db);
      if (ownVal) {
        if (ownVal.kind === D.V.BOTTOM) {
          return D.setReg(nextState, hasOwnKeyReg, D.bottom());
        }
        const meta = D.dynIdxKeyAndMeta(
          ctx, nextState, hasOwnObjVal, D.getReg(nextState, hasOwnKeyReg),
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
    } else if (def.callee != null && !def.methodName) {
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
          if (vv.typeName && vv.typeName !== 'Object') return vv;
          const copy = Object.assign({}, vv, { typeName: 'Array' });
          if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
          if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
          return Object.freeze(copy);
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
          state = D.setReg(state, targetReg, narrowed);
          return refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      } else if (targetVal && targetVal.kind === D.V.OPAQUE && !targetVal.domCell) {
        const narrowed = narrowOpaqueArray(targetVal);
        if (narrowed !== targetVal) {
          state = D.setReg(state, targetReg, narrowed);
          return refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      }
    }
  }
  // Negated collection membership (`!set.has(x)`, `!arr.includes(x)`, `!map.has(x)`),
  // negated own-property checks (`!Object.hasOwn(obj, 'k')`, `!obj.hasOwnProperty('k')`,
  // `!Object.prototype.hasOwnProperty.call(obj, 'k')`), and failed stateless `re.test(x)`:
  if (def.op === OP.CALL && curTaken === false && !calleeIsUserFunction(state, def) &&
      !builtinMethodTampered(ctx, state, def) &&
      def.thisArg != null && def.args && def.args.length >= 1) {
    let negHasOwnObjReg = null;
    let negHasOwnKeyReg = null;
    if (def.methodName === 'hasOwn' && def.args.length >= 2) {
      const recvVal = D.getReg(state, def.thisArg);
      if (TDB.builtinNameOf(db, recvVal) === 'Object') {
        negHasOwnObjReg = def.args[0];
        negHasOwnKeyReg = def.args[1];
      }
    } else if (def.methodName === 'hasOwnProperty' && def.args.length >= 1) {
      negHasOwnObjReg = def.thisArg;
      negHasOwnKeyReg = def.args[0];
    } else if (def.methodName === 'call' && def.args.length >= 2) {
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
    }
    if (negHasOwnObjReg != null && negHasOwnKeyReg != null && state.heap) {
      const negObjVal = D.getReg(state, negHasOwnObjReg);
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
            return D.setReg(state, negHasOwnObjReg, D.bottom());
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
              state = D.setReg(state, curArgReg, nextArg);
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
        }
      }
    } else if (def.methodName === 'test' || def.methodName === 'exec') {
      const parsed = parsedRegexOf(D.getReg(state, def.thisArg));
      if (parsed) {
        const negFacts = TF.factsFromNegatedRegexTest(parsed);
        if (negFacts && negFacts.size > 0) {
          return addGuardFacts(state, defs, def.args[0], negFacts);
        }
      }
    }
  }

  if (def.op !== OP.BIN_OP) return state;
  taken = curTaken;
  const op = def.operator;

  // --- `key in obj` object-dictionary allowlist refinement ---
  if (op === 'in' && taken === true) {
    const allowedKeys = extractExactConcreteObjectKeys(
      state, D.getReg(state, def.right), { includeProto: true }
    );
    if (allowedKeys !== null) {
      return refineByConcreteAllowlist(state, defs, def.left, allowedKeys, { coerceToString: true });
    }
    return state;
  }

  // --- instanceof refinement ---
  if (op === 'instanceof') {
    const ctorName = resolveCtorName(state, defs, def.right, db);
    if (!ctorName) return state;
    const varReg = def.left;
    const varValue = D.getReg(state, varReg);
    if (!varValue) return state;
    // `D.refineInstanceof` / `D.refineNotInstanceof` distinguish primitive
    // `V.OPAQUE('String'|...)` (never `instanceof` its wrapper) from boxed
    // `V.OBJECT('String'|...)` (always `instanceof` its wrapper).
    const refined = taken
      ? D.refineInstanceof(varValue, ctorName, db)
      : D.refineNotInstanceof(varValue, ctorName, db);
    if (refined === varValue) return state;
    return D.setReg(state, varReg, refined);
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
              if (refinedType !== innerVal) {
                state = D.setReg(state, innerReg, refinedType);
                state = refineClosureCellIfRead(state, defs, innerReg, refinedType);
              }
              const strVal = D.getReg(state, strVarReg);
              if (strVal) {
                let refinedStr = strVal;
                if (allowed.length === 0 || (refinedType && refinedType.kind === D.V.BOTTOM)) {
                  refinedStr = D.bottom();
                } else {
                  for (let ei = 0; ei < excluded.length; ei++) {
                    refinedStr = D.refineNeq(refinedStr, excluded[ei]);
                  }
                }
                if (refinedStr !== strVal) {
                  state = D.setReg(state, strVarReg, refinedStr);
                  state = refineClosureCellIfRead(state, defs, strVarReg, refinedStr);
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
            state = D.setReg(state, def.left, rL);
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
            state = D.setReg(state, def.right, rR);
            state = refineClosureCellIfRead(state, defs, def.right, rR);
          }
        }
      }
      return state;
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
      }
    }
    state = narrowDisjunctByProp(state, defs, blocks, varReg, (fv) => {
      const r = D.refineNumericRange(fv, effOp, lit, !taken);
      return !(r && r.kind === D.V.BOTTOM);
    });
    const refined = D.refineNumericRange(varValue, effOp, lit, !taken);
    if (refined === varValue) return state;
    state = D.setReg(state, varReg, refined);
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
        const arrV = D.getReg(state, lenDef.object);
        if (arrV && arrV.kind === D.V.OBJECT && arrV.objId &&
            !(ctx && ctx._escapedObjIds && ctx._escapedObjIds.has(arrV.objId))) {
          const ac = D.overlayGet(state.heap, arrV.objId);
          if (ac && ac.kind === 'Array' && ac.denseBounded && ac.fields &&
              ac.fields.length && D.leq(varValue, ac.fields.length) && D.leq(ac.fields.length, varValue) &&
              ac.maybeAbsentFields && ac.maybeAbsentFields.size > 0) {
            let removedAny = false;
            const keptMa = new Set();
            for (const mk of ac.maybeAbsentFields) {
              const ni = Number(mk);
              if (Number.isInteger(ni) && ni >= 0 && ni < newLo && String(ni) === mk) {
                removedAny = true;
              } else {
                keptMa.add(mk);
              }
            }
            if (removedAny) {
              const nf = Object.assign(Object.create(null), ac.fields);
              nf.length = refined;
              const nextCellObj = Object.assign({}, ac, { fields: Object.freeze(nf) });
              if (keptMa.size > 0) nextCellObj.maybeAbsentFields = D.freezeSet(keptMa);
              else delete nextCellObj.maybeAbsentFields;
              state = D.withHeap(state, D.overlaySet(state.heap, arrV.objId, Object.freeze(nextCellObj)));
            }
          }
        }
      }
    }
    return state;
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
    const sameReg = def.left === def.right;
    const sameSym = !!(lv && rv && lv.formula && rv.formula &&
      lv.formula.symName && rv.formula.symName &&
      lv.formula.symName === rv.formula.symName &&
      lv.formula.expr === rv.formula.expr);
    if (sameReg || sameSym) {
      const nanVal = D.withSanitizedFor(
        D.concrete(NaN, 'number', (lv && lv.provenance) || null, lv && lv.labels),
        TF.NUM_ATOM
      );
      state = D.setReg(state, def.left, nanVal);
      state = refineClosureCellIfRead(state, defs, def.left, nanVal);
      if (def.right !== def.left) {
        state = D.setReg(state, def.right, nanVal);
        state = refineClosureCellIfRead(state, defs, def.right, nanVal);
      }
      return state;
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
    // ECMA-262 §7.2.15 / §9.3: Realm singleton intrinsic identity narrowing
    // (`if (o === Object.prototype) throw ...`, `if (o === Reflect.getPrototypeOf({})) ...`,
    // `if (c !== Object)`).
    const isSingletonBuiltin = (v) => !!(
      v && ((v.kind === D.V.OBJECT && v.objId && v.objId.startsWith('builtin:')) ||
            (v.kind === D.V.OPAQUE && !v.typeNames && typeof v.typeName === 'string' &&
             v.typeName.startsWith('Global') && v.typeName.endsWith('Ctor')))
    );
    const tryNarrowSingleton = (targetReg, targetVal, singVal) => {
      if (!targetVal || targetVal.kind !== D.V.DISJUNCT || !Array.isArray(targetVal.variants)) return state;
      const wantEq = isEq ? taken : !taken;
      const strict = (op === '===' || op === '!==');
      const isBuiltinObj = singVal.kind === D.V.OBJECT;
      const kept = [];
      for (let i = 0; i < targetVal.variants.length; i++) {
        const vv = targetVal.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (!wantEq) {
          const same = isBuiltinObj
            ? (vv.kind === D.V.OBJECT && vv.objId === singVal.objId)
            : (vv.kind === D.V.OPAQUE && !vv.typeNames && vv.typeName === singVal.typeName);
          if (!same) kept.push(vv);
        } else if (strict) {
          if (isBuiltinObj) {
            const cell = (vv.kind === D.V.OBJECT && vv.objId && state.heap)
              ? D.overlayGet(state.heap, vv.objId) : null;
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              (vv.kind === D.V.OBJECT && vv.objId && vv.objId !== singVal.objId && !(cell && cell.kind === 'Proxy')) ||
              (vv.kind === D.V.OPAQUE && vv.typeName && vv.typeName !== 'Object');
            if (!disjoint) kept.push(vv);
          } else {
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              vv.kind === D.V.OBJECT ||
              (vv.kind === D.V.OPAQUE && !vv.typeNames && vv.typeName &&
               vv.typeName !== singVal.typeName && vv.typeName !== 'Function');
            if (!disjoint) kept.push(vv);
          }
        } else {
          kept.push(vv);
        }
      }
      if (kept.length === targetVal.variants.length) return state;
      const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
      const next = D.setReg(state, targetReg, narrowed);
      return refineClosureCellIfRead(next, defs, targetReg, narrowed);
    };
    if (isSingletonBuiltin(rv) && lv && lv.kind === D.V.DISJUNCT) {
      return tryNarrowSingleton(def.left, lv, rv);
    }
    if (isSingletonBuiltin(lv) && rv && rv.kind === D.V.DISJUNCT) {
      return tryNarrowSingleton(def.right, rv, lv);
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
      const refined = wantEq
        ? D.refineByType(innerValue, lit, db)
        : D.refineNotByType(innerValue, lit, db);
      if (refined && refined.kind === D.V.BOTTOM) innerBottom = true;
      if (refined !== innerValue) {
        state = D.setReg(state, innerReg, refined);
        state = refineClosureCellIfRead(state, defs, innerReg, refined);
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
        state = D.setReg(state, varReg, refinedVar);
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
    state = D.setReg(state, varReg, refined);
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
    const allSameType = varValue && varValue.kind !== D.V.BOTTOM &&
      D.disjunctVariants(varValue).every(sameTypeAsLit);
    if (!allSameType) {
      const wantEqLoose = isEq ? taken : !taken;
      if (!wantEqLoose && !(typeof lit === 'number' && Number.isNaN(lit))) {
        const rNeq = D.refineNeq(varValue, lit);
        if (rNeq !== varValue) {
          state = D.setReg(state, varReg, rNeq);
          state = refineClosureCellIfRead(state, defs, varReg, rNeq);
        }
        const sf = typeof lit === 'string' ? SPECIAL_KEY_FACT_SETS.get(lit) : null;
        if (sf && rNeq && rNeq.kind !== D.V.BOTTOM) {
          state = addGuardFacts(state, defs, varReg, sf);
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
        state = D.setReg(state, srcReg, refinedSrc);
        state = refineClosureCellIfRead(state, defs, srcReg, refinedSrc);
      }
      if ((varDef.methodName === 'toLowerCase' || varDef.methodName === 'toUpperCase') &&
          isStringReceiver(refinedSrc)) {
        const isLower = varDef.methodName === 'toLowerCase';
        const canonical = isLower ? lit.toLowerCase() : lit.toUpperCase();
        if (wantMatch) {
          if (canonical !== lit) {
            state = D.setReg(state, srcReg, D.bottom());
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
    if ((op === '===' || op === '!==') && refined && refined.kind !== D.V.BOTTOM &&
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
    if ((op === '===' || op === '!==') && typeof lit === 'string' && refined && refined.kind !== D.V.BOTTOM) {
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
    state = D.setReg(state, varReg, refined);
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
          state = D.setReg(state, curInner, nextIv);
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
          state = D.setReg(state, varReg, nextV);
        }
      }
    }
  } else if (typeof lit === 'string' && lit.startsWith('[object ') && lit.endsWith(']')) {
    const callDef = defs.get(varReg);
    if (callDef && callDef.op === OP.CALL && callDef.methodName === 'call' &&
        callDef.thisArg != null && callDef.args && callDef.args.length >= 1 &&
        !calleeIsUserFunction(state, callDef) && !builtinMethodTampered(ctx, state, callDef)) {
      const fnVal = D.getReg(state, callDef.thisArg);
      if (fnVal && fnVal.kind === D.V.BOUND_METHOD &&
          fnVal.ownerType === 'Object' && fnVal.methodName === 'toString') {
        const targetReg = callDef.args[0];
        const targetVal = D.getReg(state, targetReg);
        if (targetVal && targetVal.kind === D.V.DISJUNCT && Array.isArray(targetVal.variants)) {
          const kept = [];
          for (let i = 0; i < targetVal.variants.length; i++) {
            const vv = targetVal.variants[i];
            const tag = exactObjectToStringTag(state, vv, ctx);
            if (tag === null || (wantEq ? tag === lit : tag !== lit)) {
              kept.push(vv);
            }
          }
          if (kept.length !== targetVal.variants.length) {
            const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
            state = D.setReg(state, targetReg, narrowed);
            state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
          }
        } else if (targetVal && targetVal.kind !== D.V.BOTTOM) {
          const tag = exactObjectToStringTag(state, targetVal, ctx);
          if (tag !== null && (wantEq ? tag !== lit : tag === lit)) {
            state = D.setReg(state, targetReg, D.bottom());
          }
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
function refineClosureCellIfRead(state, defs, reg, refinedVal) {
  if (!state || !defs) return state;
  const d = defs.get(reg);
  if (!d) return state;
  if (refinedVal && refinedVal.kind === D.V.BOTTOM) return state;
  if (d.op === OP.GET_INDEX && !d.superProp && d.object != null && d.key != null) {
    const rctx = defs._ctx || null;
    const objVal = D.getReg(state, d.object);
    const keyVal = D.getReg(state, d.key);
    let outState = state;
    if (objVal && objVal.kind === D.V.OBJECT && objVal.objId && outState.heap &&
        keyVal && keyVal.kind === D.V.CONCRETE &&
        (typeof keyVal.value === 'string' || typeof keyVal.value === 'number')) {
      const propKey = String(keyVal.value);
      const cell = D.overlayGet(outState.heap, objVal.objId);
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
    const meta = D.dynIdxKeyAndMeta(
      rctx, outState, objVal, keyVal,
      resolveDynRef(outState, defs, d.object),
      resolveDynRef(outState, defs, d.key),
      false, null
    );
    if (meta) {
      const prevDyn = (outState.dynIdx && Object.prototype.hasOwnProperty.call(outState.dynIdx, meta.dynKey))
        ? outState.dynIdx[meta.dynKey]
        : null;
      const aliasReg = (prevDyn && prevDyn.aliasReg && !meta.partial) ? prevDyn.aliasReg : null;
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
        outState = D.setReg(outState, aliasReg, nextVal);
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
      });
    }
    return outState;
  }
  if (d.op !== OP.GET_PROP || typeof d.propName !== 'string') return state;
  const recvVal = D.getReg(state, d.object);
  if (!recvVal) return state;
  if (recvVal.kind === D.V.OBJECT && recvVal.objId && state.heap) {
    const cell = D.overlayGet(state.heap, recvVal.objId);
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
    return state;
  }
  if (recvVal.kind === D.V.OPAQUE) {
    const rctx = defs._ctx || null;
    const prevMap = GEN.refinementLive(rctx, recvVal.refinedProps) ? recvVal.refinedProps : null;
    const nextMap = Object.freeze(Object.assign(Object.create(null), prevMap, { [d.propName]: refinedVal }));
    GEN.noteRefinement(rctx, recvVal, nextMap);
    const nextRecv = Object.freeze(Object.assign({}, recvVal, { refinedProps: nextMap }));
    return D.setReg(state, d.object, nextRecv);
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
// builtin method: on a concrete regex value, or on `X.prototype`.
function noteMethodTamper(ctx, state, defs, instr) {
  if (typeof instr.propName !== 'string') return;
  const recv = D.getReg(state, instr.object);
  if (!recv) return;
  if (recv.kind === D.V.CONCRETE && recv.value && typeof recv.value === 'object') {
    if (!ctx._tamperedReceivers) ctx._tamperedReceivers = new WeakSet();
    ctx._tamperedReceivers.add(recv.value);
    ctx._tamperEpoch = (ctx._tamperEpoch || 0) + 1;
    return;
  }
  const rDef = defs.get(instr.object);
  const isProtoObject =
    (recv.kind === D.V.OBJECT && typeof recv.objId === 'string' && recv.objId.startsWith('builtin:')) ||
    (rDef && rDef.op === OP.GET_PROP && rDef.propName === 'prototype' && recv.kind !== D.V.CLOSURE);
  if (isProtoObject) {
    if (!ctx._tamperedMethodNames) ctx._tamperedMethodNames = new Set();
    ctx._tamperedMethodNames.add(instr.propName);
    ctx._tamperEpoch = (ctx._tamperEpoch || 0) + 1;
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
  if (!byKey) return state;
  const deps = byKey.get(keyReg);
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
        state = D.setReg(state, depReg, nextDv);
        state = refineClosureCellIfRead(state, defs, depReg, nextDv);
      }
    } else if (isExcluded(dv)) {
      state = D.setReg(state, depReg, D.bottom());
      state = refineClosureCellIfRead(state, defs, depReg, D.bottom());
    }
  }
  return state;
}

// Add guard-established fact tokens to the tainted value in `reg` (and
// to the property it was read from, so re-reads inside the guarded
// branch see them), peeling untampered primitive-string identity calls.
function addGuardFacts(state, defs, reg, tokens) {
  const add = tokens instanceof Set ? tokens : new Set(tokens);
  if (add.size === 0) return state;
  let curReg = reg;
  const seen = new Set();
  while (curReg != null && !seen.has(curReg)) {
    seen.add(curReg);
    const v = D.getReg(state, curReg);
    if (v && v.labels && v.labels.size > 0) {
      let next;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        // Calling a string guard method (`v.startsWith(...)` / `re.test(v)`)
        // succeeds on the non-nullish variant(s): propagate facts onto each
        // tainted variant.
        next = D.disjunctMap(v, (vv) => {
          if (!vv || !vv.labels || vv.labels.size === 0) return vv;
          return D.withSanitizedFor(vv, TF.unionFacts(add, vv.sanitizedFor));
        });
      } else {
        const merged = TF.unionFacts(add, v.sanitizedFor);
        next = D.withSanitizedFor(v, merged);
      }
      state = D.setReg(state, curReg, next);
      state = refineClosureCellIfRead(state, defs, curReg, next);
    }
    state = refineImplicitProtoKeyReads(state, defs, curReg, add);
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
      if (rvSan !== rvNow) state = D.setReg(state, curRawReg, rvSan);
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

  if (cell.kind === 'Array' || recvVal.typeName === 'Array') {
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) return null;
    if (cell.proto || cell.protos || cell.protoUnknown) return null;
    const lenV = fields.length;
    if (!lenV || lenV.kind !== D.V.CONCRETE || typeof lenV.value !== 'number' ||
        !Number.isInteger(lenV.value) || lenV.value < 0) return null;
    const out = [];
    for (let i = 0; i < lenV.value; i++) {
      const k = String(i);
      if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, k)) return null;
      if (!Object.prototype.hasOwnProperty.call(fields, k)) return null;
      if (mustContain && cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) return null;
      if (!isCleanPrim(fields[k])) return null;
      out.push(fields[k].value);
    }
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
    return D.setReg(state, targetReg, D.bottom());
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
    return valMatchesAllowed(targetVal.value) ? state : D.setReg(state, targetReg, D.bottom());
  }
  if (targetVal.kind === D.V.ONE_OF) {
    const kept = targetVal.values.filter(valMatchesAllowed);
    if (kept.length === 0) return D.setReg(state, targetReg, D.bottom());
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
    state = D.setReg(state, targetReg, narrowed);
    state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
  }
  // The value is one of a finite set of developer-written literals: its
  // facts are whatever all of those literals satisfy.
  const literalFacts = TF.factsFromLiterals(allowedVals);
  if (literalFacts) state = addGuardFacts(state, defs, targetReg, literalFacts);
  // Record the membership in the path condition too, so it is visible to
  // the solver and to path-entailment checks (message-origin trust).
  const tv = D.getReg(state, targetReg);
  const tf = tv && tv.formula;
  if (tf && tf.stringResult && !tf.incompatible && allowedVals.every(v => typeof v === 'string')) {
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
  noteMethodTamper,
  refinementContradicts,
  resolveDynRef,
};
