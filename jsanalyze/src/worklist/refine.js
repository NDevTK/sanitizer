// worklist/refine.js — branch-condition refinement, short-circuit splitting,
// type/equality/range/allowlist narrowing, and sanitizer-guard recognition.
//
// Orchestrator over strictly acyclic worklist/refine/* submodules.
// Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../ir.js");
const D = require("../domain.js");
const SMT = require("../smt.js");
const TF = require("../taint-facts.js");
const {
  SPECIAL_KEY_FACT_SETS,
  SPECIAL_KEY_NAMES,
  isGlobalCtorTypeName,
  isPrimitive,
  narrowValByTruthiness,
  refinementContradicts,
} = require("./refine/core-helpers.js");
const {
  OBJECT_PROTO_KEY_SET,
  addGuardFacts,
  applySpecialStableInequality,
  builtinMethodTampered,
  calleeIsUserFunction,
  fnReturnsParamIndex,
  isStringReceiver,
  noteMethodTamper,
  peelStringIdentityReg,
  refineClosureCellIfRead,
  refineImplicitProtoKeyReads,
  refineKeyNotInheritedSpecial,
  resolveDynRef,
  strictEqVariantsDisjoint,
} = require("./refine/closure-and-guards.js");
const {
  extractExactConcreteCollectionValues,
  extractExactConcreteObjectKeys,
  extractStrictNumRange,
  narrowDisjunctByProp,
  propagateNarrowedNumericTruthiness,
  refineByConcreteAllowlist,
  refineUrlObjectSafeProtocol,
} = require("./refine/allowlists-and-loops.js");
const { refineCallPredicates, refineInAndInstanceof } = require("./refine/call-predicates.js");
const { RANGE_OPS, refineRangePredicates } = require("./refine/range-predicates.js");
const { refineSpecialAndToStringEq } = require("./refine/tostring-equality.js");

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
    const cell = D.overlayGetField(curState.heap, objVal.objId, propName);
    if (!cell || !cell.fields || cell.isSummary || cell.isDomCell) return curState;
    if (cell.kind !== 'Array' && cell.kind !== 'Object' && cell.kind !== 'object') return curState;
    if (cell.proto !== undefined || cell.protos || cell.protoUnknown) return curState;
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) {
      return curState;
    }
    if (OBJECT_PROTO_KEY_SET.has(propName)) return curState;
    if (cell.kind === 'Array' && typeof Array.prototype[propName] !== 'undefined') return curState;
    const objProto = D.overlayGetField(curState.heap, 'builtin:Object.prototype', propName);
    if (objProto && objProto.fields && Object.prototype.hasOwnProperty.call(objProto.fields, propName)) return curState;
    if (cell.kind === 'Array') {
      const arrProto = D.overlayGetField(curState.heap, 'builtin:Array.prototype', propName);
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
  if (def.op === OP.CALL) {
    return refineCallPredicates(state, def, defs, curTaken, db, ctx);
  }
  if (def.op !== OP.BIN_OP) return state;
  taken = curTaken;
  const op = def.operator;
  if (op === 'in' || op === 'instanceof') {
    return refineInAndInstanceof(state, def, defs, op, taken, db, ctx);
  }
  if (RANGE_OPS[op]) {
    return refineRangePredicates(state, def, defs, op, taken, db, blocks, ctx);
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
    if (ctx && ctx.caches.filterMeta && state.heap &&
        lDef && lDef.op === OP.GET_PROP && lDef.propName === 'length' &&
        rDef && rDef.op === OP.GET_PROP && rDef.propName === 'length') {
      const tryNarrowFilterLen = (filtObjReg, srcObjReg) => {
        const fv = D.getReg(state, filtObjReg);
        const sv = D.getReg(state, srcObjReg);
        if (!fv || fv.kind !== D.V.OBJECT || !fv.objId ||
            !sv || sv.kind !== D.V.OBJECT || !sv.objId) return null;
        const fc = D.overlayGet(state.heap, fv.objId);
        const fm = fc ? ctx.caches.filterMeta.get(fc) : null;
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

  // IEEE-754 self-inequality (`x !== x`, `x != x` for identical registers per
  // ECMA-262 §7.2.14 step 1, or `a !== e.data` where both sides denote the
  // same SMT source symbol): holds if and only if `x` is `NaN`.
  const isStrictSelfNeq = (op === '!==' && taken) || (op === '===' && !taken);
  const isLooseSelfNeq = (op === '!=' && taken) || (op === '==' && !taken);
  if (isStrictSelfNeq || isLooseSelfNeq) {
    const sameReg = def.left === def.right || D.areSameValueRegs(ctx, state, def.left, def.right);
    const sameSym = isStrictSelfNeq && !!(lv && rv && lv.formula && rv.formula &&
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
    if (isStrictSelfNeq && state.dynIdx) {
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
        (ctx && ctx.alloc && ctx.alloc.singletonObjIds.has(v.objId) &&
         !ctx.alloc.multiAllocObjIds.has(v.objId))
      )
    );
    const isVerifiedSingletonFn = (v) => !!(
      v && v.kind === D.V.CLOSURE && v.fnCell &&
      ctx && ctx.alloc && ctx.alloc.singletonFnCells.has(v.fnCell) &&
      !ctx.alloc.multiAllocFnCells.has(v.fnCell)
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
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              (vv.kind === D.V.OBJECT && vv.objId && vv.objId !== singVal.objId &&
                !D.isDomCellKey(vv.objId) && !D.isDomCellKey(singVal.objId)) ||
              (vv.kind === D.V.OPAQUE && (vv.jsonDecoded || (vv.typeName && vv.typeName !== 'Object')));
            if (!disjoint) kept.push(vv);
          } else if (isFn) {
            const disjoint = vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
              vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.BOUND_METHOD ||
              vv.kind === D.V.OBJECT ||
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
  let narrowStrictForVal = null;
  if (wantEq) {
    refined = D.refineEq(varValue, lit);
    if ((op === '===' || op === '!==' || looseAllSameType) && refined && refined.kind !== D.V.BOTTOM) {
      if (typeof lit === 'number' && Number.isNaN(lit)) {
        refined = D.bottom();
      } else {
        const isZeroLit = typeof lit === 'number' && lit === 0;
        const litType = lit === null ? 'null' : (lit === undefined ? 'undefined' : typeof lit);
        const typeNameMatchesLit = (tn) => {
          if (tn === 'String' || tn === 'string') return litType === 'string';
          if (tn === 'Number' || tn === 'number') return litType === 'number';
          if (tn === 'Boolean' || tn === 'boolean') return litType === 'boolean';
          if (tn === 'BigInt' || tn === 'bigint') return litType === 'bigint';
          if (tn === 'Symbol' || tn === 'symbol') return litType === 'symbol';
          if (tn === 'undefined') return litType === 'undefined';
          if (tn === 'null') return litType === 'null';
          return false;
        };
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
            if (v.typeNames && v.typeNames.size > 0) {
              let anyCompat = false;
              for (const tn of v.typeNames) {
                if (typeNameMatchesLit(tn)) { anyCompat = true; break; }
              }
              if (!anyCompat) return D.bottom();
            } else if (v.typeName) {
              if (!typeNameMatchesLit(v.typeName)) return D.bottom();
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
            if (v.keyFresh) extra.keyFresh = true;
            if (v._via && v._via.length > 0) extra._via = v._via;
            if (v._keySourceSym) extra._keySourceSym = v._keySourceSym;
            return Object.freeze(Object.assign({}, o, extra));
          }
          let c = isZeroLit
            ? D.oneOf([0, -0], 'number', v.provenance, v.labels)
            : D.concrete(lit, litType === 'null' || litType === 'undefined' ? undefined : litType, v.provenance, v.labels);
          if (v.formula) c = D.withFormula(c, v.formula);
          if (v.assumptionIds && v.assumptionIds.length > 0) c = D.withAssumptionIds(c, v.assumptionIds);
          if (v.sanitizedFor && c.labels && c.labels.size > 0) {
            c = D.withSanitizedFor(c, v.sanitizedFor);
          }
          if (v._via && v._via.length > 0) c = D.withVia(c, v._via);
          if (v._keySourceSym) c = Object.freeze(Object.assign({}, c, { _keySourceSym: v._keySourceSym }));
          return c;
        };
        narrowStrictForVal = (val) => {
          let r = D.refineEq(val, lit);
          if (!r || r.kind === D.V.BOTTOM) return r;
          if (r.kind === D.V.DISJUNCT && Array.isArray(r.variants)) {
            let acc = D.bottom();
            let changed = false;
            for (let vi = 0; vi < r.variants.length; vi++) {
              const vv = r.variants[vi];
              const nv = narrowStrictAtom(vv);
              if (nv !== vv) changed = true;
              if (nv && nv.kind !== D.V.BOTTOM) acc = D.join(acc, nv);
            }
            if (changed) r = acc;
          } else {
            const nv = narrowStrictAtom(r);
            if (nv !== r) r = nv;
          }
          return r;
        };
        refined = narrowStrictForVal(varValue);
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
  // ECMA-262 §7.2.15 transitivity: if an immediate single-predecessor dominating
  // branch proved `varReg === peerReg` (e.g. `n === t ? 0 !== n || 1/n == 1/t`),
  // narrowing `varReg === lit` also narrows `peerReg === lit`.
  if (wantEq && narrowStrictForVal && refined && refined.kind !== D.V.BOTTOM &&
      blocks && defs && defs._refineCurBlockId != null) {
    let walkId = defs._refineCurBlockId;
    const seenWalk = new Set([walkId]);
    while (true) {
      const wb = blocks.get(walkId);
      if (!wb || !Array.isArray(wb.preds) || wb.preds.length !== 1) break;
      const pid = wb.preds[0];
      if (seenWalk.has(pid)) break;
      seenWalk.add(pid);
      const pb = blocks.get(pid);
      const pTerm = pb && pb.terminator;
      if (pTerm && pTerm.op === OP.BRANCH && pTerm.cond != null) {
        const pDef = defs.get(pTerm.cond);
        if (pDef && pDef.op === OP.BIN_OP &&
            ((pDef.operator === '===' && pTerm.trueTarget === walkId) ||
             (pDef.operator === '!==' && pTerm.falseTarget === walkId))) {
          const peerReg = pDef.left === varReg ? pDef.right : (pDef.right === varReg ? pDef.left : null);
          if (peerReg != null && peerReg !== varReg) {
            const pv = D.getReg(state, peerReg);
            if (pv && pv.kind !== D.V.BOTTOM) {
              const npv = narrowStrictForVal(pv);
              if (npv !== pv) {
                state = D.refineReg(state, peerReg, npv);
                state = refineClosureCellIfRead(state, defs, peerReg, npv);
              }
            }
          }
        }
      }
      walkId = pid;
    }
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
  return refineSpecialAndToStringEq(state, ctx, defs, varReg, lit, op, wantEq, refined, specialFact);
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
