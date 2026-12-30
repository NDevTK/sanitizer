// worklist/refine.js — branch-condition refinement, short-circuit splitting,
// type/equality/range/allowlist narrowing, and sanitizer-guard recognition.
//
// Orchestrator over strictly acyclic worklist/refine/* submodules.
// Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../ir.js");
const D = require("../domain.js");
const {
  narrowValByTruthiness,
  refinementContradicts,
} = require("./refine/core-helpers.js");
const {
  OBJECT_PROTO_KEY_SET,
  addGuardFacts,
  fnReturnsParamIndex,
  noteMethodTamper,
  refineClosureCellIfRead,
  refineImplicitProtoKeyReads,
  refineKeyNotInheritedSpecial,
  resolveDynRef,
} = require("./refine/closure-and-guards.js");
const {
  extractExactConcreteObjectKeys,
  extractStrictNumRange,
  propagateNarrowedNumericTruthiness,
  refineByConcreteAllowlist,
} = require("./refine/allowlists-and-loops.js");
const { refineCallPredicates, refineInAndInstanceof } = require("./refine/call-predicates.js");
const { RANGE_OPS, refineRangePredicates } = require("./refine/range-predicates.js");
const { refineEqualityBinOp } = require("./refine/equality-predicates.js");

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

function getPhiBlockMap(defs, blocks) {
  let map = defs && defs._phiBlockByDest;
  if (map) return map;
  map = new Map();
  if (blocks) {
    for (const [bid, blk] of blocks) {
      if (!blk || !blk.instructions) continue;
      for (let ii = 0; ii < blk.instructions.length; ii++) {
        const ins = blk.instructions[ii];
        if (!ins || ins.op !== OP.PHI) break;
        if (ins.dest != null) map.set(ins.dest, bid);
      }
    }
  }
  if (defs) defs._phiBlockByDest = map;
  return map;
}

function refineOwnFieldPresenceByTruthiness(curState, objVal, propName, branchTaken) {
  if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId || !curState.heap) return curState;
  if (typeof propName !== 'string') return curState;
  const cell = D.overlayGetField(curState.heap, objVal.objId, propName);
  if (!cell || !cell.fields || cell.isDomCell) return curState;
  if (!cell.maybeAbsentFields || !cell.maybeAbsentFields.has(propName)) return curState;
  if (!Object.prototype.hasOwnProperty.call(cell.fields, propName)) return curState;
  if (cell.kind !== 'Array' && cell.kind !== 'Object' && cell.kind !== 'object') return curState;
  if (cell.proto !== undefined || cell.protos || cell.protoUnknown) return curState;
  if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
      D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) {
    return curState;
  }
  if (OBJECT_PROTO_KEY_SET.has(propName)) return curState;
  if (cell.kind === 'Array' && typeof Array.prototype[propName] !== 'undefined') return curState;
  if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, propName)) return curState;
  const objProto = D.overlayGetField(curState.heap, 'builtin:Object.prototype', propName);
  if (objProto && (D.cellMeta(objProto, 'any') || D.cellMeta(objProto, 'widened') ||
      D.cellMeta(objProto, 'opaqueSource') || D.cellMeta(objProto, 'computedWrite') ||
      (objProto.fields && Object.prototype.hasOwnProperty.call(objProto.fields, propName)) ||
      (objProto.getters && Object.prototype.hasOwnProperty.call(objProto.getters, propName)))) {
    return curState;
  }
  if (cell.kind === 'Array') {
    const arrProto = D.overlayGetField(curState.heap, 'builtin:Array.prototype', propName);
    if (arrProto && (D.cellMeta(arrProto, 'any') || D.cellMeta(arrProto, 'widened') ||
        D.cellMeta(arrProto, 'opaqueSource') || D.cellMeta(arrProto, 'computedWrite') ||
        (arrProto.fields && Object.prototype.hasOwnProperty.call(arrProto.fields, propName)) ||
        (arrProto.getters && Object.prototype.hasOwnProperty.call(arrProto.getters, propName)))) {
      return curState;
    }
  }
  D.noteAuxMetaRead(curState.heap, objVal.objId, D.AUX_META_IS_SUMMARY);
  if (cell.isSummary) return curState;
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
    if (cell.denseUpToLength && !nextCell.denseUpToLength) {
      nextCell = Object.freeze(Object.assign({}, nextCell, { denseUpToLength: true }));
    }
    return D.deriveState(curState, {
      heap: D.overlaySet(curState.heap, objVal.objId, nextCell),
      denseRel: curState.denseRel,
    });
  }
  if (D.truthiness(fv) === true) {
    const nextCell = D.cellDeleteMap(cell, 'fields', propName);
    return D.withHeap(curState, D.overlaySet(curState.heap, objVal.objId, nextCell));
  }
  return curState;
}

const _rootProvenPhisScratch = [];

function refineForBranch(state, condReg, defs, taken, db, fromBlock, blocks, curBlockId, ctx) {
  const prevFrom = defs ? defs._refineFromBlock : undefined;
  const prevCur = defs ? defs._refineCurBlockId : undefined;
  const prevBlocks = defs ? defs._refineBlocks : undefined;
  if (defs) {
    defs._refineFromBlock = fromBlock;
    defs._refineCurBlockId = curBlockId;
    defs._refineBlocks = blocks;
  }
  try {
    _rootProvenPhisScratch.length = 0;
    const r0 = refineStep(state, condReg, defs, taken, db, fromBlock, blocks, curBlockId, ctx, false, _rootProvenPhisScratch);
    if (!r0 || r0.__refineSplit !== true) {
      if (_rootProvenPhisScratch.length > 0) {
        const phisCopy = _rootProvenPhisScratch.slice();
        _rootProvenPhisScratch.length = 0;
        return syncSiblingPhis(r0, state, phisCopy, blocks, defs, db);
      }
      return r0;
    }
    const initPhis = _rootProvenPhisScratch.slice();
    _rootProvenPhisScratch.length = 0;
    const operands = [];
    const ops = [];
    if (r0.syncPhi) initPhis.push(r0.syncPhi);
    if (initPhis.length > 0) {
      ops.push({ k: 'syncPhi', base: state, phis: initPhis });
    }
    if (r0.mode === 'seq') {
      operands.push(r0.state);
      ops.push({ k: 'eval', reg: r0.rhsReg, taken: r0.taken, from: null, cur: r0.rhsBlock, sub: true });
      ops.push({ k: 'eval', reg: r0.lhsReg, taken: r0.taken, from: null, cur: r0.lhsBlock, sub: true });
    } else {
      operands.push(r0.state);
      ops.push({ k: 'join', base: r0.state });
      ops.push({ k: 'evalWith', base: r0.state, reg: r0.rhsReg, taken: r0.taken, cur: r0.rhsBlock });
      ops.push({ k: 'eval', reg: r0.lhsReg, taken: r0.taken, from: null, cur: r0.lhsBlock, sub: true });
    }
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
      state = refineClosureCellIfRead(state, defs, condReg, narrowed);
    }
  }
  let seenFirst = null;
  let seen = null;
  while (curReg != null) {
    if (seenFirst === null) {
      seenFirst = curReg;
    } else if (curReg === seenFirst) {
      break;
    } else {
      if (!seen) seen = new Set([seenFirst]);
      if (seen.has(curReg)) break;
      seen.add(curReg);
    }
    const d = defs.get(curReg);
    if (!d) break;
    if (d.op === OP.PHI) {
      const phiBlockMap = blocks ? getPhiBlockMap(defs, blocks) : null;
      const dBlockId = phiBlockMap ? (phiBlockMap.get(d.dest) ?? null) : null;
      if (fromBlock != null) {
        const inCurBlock = !blocks || curBlockId == null || dBlockId === curBlockId;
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
        const phiBlockId = dBlockId;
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
              if (curReg !== condReg) {
                const cv = D.getReg(state, curReg);
                if (cv) {
                  const nv = narrowValByTruthiness(cv, curTaken);
                  if (nv !== cv && !(sub && nv.kind === D.V.BOTTOM)) {
                    state = D.refineReg(state, curReg, nv);
                    state = refineClosureCellIfRead(state, defs, curReg, nv);
                  }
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
              if (curReg !== condReg) {
                const cv = D.getReg(state, curReg);
                if (cv) {
                  const nv = narrowValByTruthiness(cv, curTaken);
                  if (nv !== cv && !(sub && nv.kind === D.V.BOTTOM)) {
                    state = D.refineReg(state, curReg, nv);
                    state = refineClosureCellIfRead(state, defs, curReg, nv);
                  }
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
      break;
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
  // Narrow DISJUNCT / ONE_OF condition register by branch truthiness when
  // `sub` suppressed BOTTOM narrowing above (`narrowValByTruthiness` already
  // performed the exact narrowing for `!sub`).
  if (sub && curVal && curVal.kind === D.V.DISJUNCT && Array.isArray(curVal.variants)) {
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
  } else if (sub && curVal && curVal.kind === D.V.ONE_OF && Array.isArray(curVal.values)) {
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

  // --- Dictionary truthiness allowlist (`if (OK[k])`) and memoization
  //     exclusion (`if (!cache[k]) cache[k] = ...`): when `cache[k]` is falsy
  //     and `k` is a finite `OneOf`, drop any candidate key whose `cache[s]`
  //     is already definitely truthy so memoization writes don't overwrite
  //     existing exact cache entries. ---
  if (def.op === OP.GET_PROP && typeof def.propName === 'string') {
    const objVal = D.getReg(state, def.object);
    state = refineOwnFieldPresenceByTruthiness(state, objVal, def.propName, curTaken);
    // WHATWG DOM §4.4 (`Node.prototype.ownerDocument`): returns `null` if and
    // only if `this` is a `Document`; for every non-Document `Node` it returns
    // that node's non-null `Document` (truthy). Narrow Disjunct receivers across
    // truthiness branches of `x.ownerDocument` (e.g. `e.ownerDocument || e`).
    if (def.propName === 'ownerDocument' && db &&
        objVal && objVal.kind === D.V.DISJUNCT && Array.isArray(objVal.variants)) {
      const kept = [];
      for (let vi = 0; vi < objVal.variants.length; vi++) {
        const v = objVal.variants[vi];
        if (v && v.kind === D.V.OPAQUE && v.typeName) {
          const isDoc = v.typeName === 'Document' || D.typeChainIncludes(db, v.typeName, 'Document');
          if (curTaken && isDoc) continue;
          if (!curTaken && !isDoc && D.typeChainIncludes(db, v.typeName, 'Node') &&
              (v.typeName !== 'Node' || v.domMainDoc === true)) {
            continue;
          }
        }
        kept.push(v);
      }
      if (kept.length !== objVal.variants.length) {
        const narrowedObj = kept.length === 0 ? D.bottom() : D.joinMany(kept, db);
        if (!(sub && narrowedObj.kind === D.V.BOTTOM)) {
          state = D.refineReg(state, def.object, narrowedObj);
          state = refineClosureCellIfRead(state, defs, def.object, narrowedObj);
        }
      }
    }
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
  return refineEqualityBinOp(state, def, defs, op, taken, db, blocks, ctx);
}

module.exports = {
  addGuardFacts,
  refineForBranch,
  refineClosureCellIfRead,
  refineImplicitProtoKeyReads,
  fnReturnsParamIndex,
  noteMethodTamper,
  refinementContradicts,
  resolveDynRef,
};
