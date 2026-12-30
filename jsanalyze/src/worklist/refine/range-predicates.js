// worklist/refine/range-predicates.js — relational numeric-range refinement
// (<, <=, >, >=) and dense-array / index-lt-length bound propagation.
//
// Layer 3 (depends only on Layers 0-2). Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../../ir.js");
const D = require("../../domain.js");
const { SPECIAL_KEY_NAMES, specialKeyFactsFromExcluded } = require("./core-helpers.js");
const {
  addGuardFacts,
  builtinMethodTampered,
  calleeIsUserFunction,
  refineArrayElementsExclude,
  refineClosureCellIfRead,
  refineKeyNotInheritedSpecial,
  refineStringContains,
  refineStringNotContains,
} = require("./closure-and-guards.js");
const {
  applyDenseArrayLenLowerBound,
  extractExactConcreteCollectionValues,
  extractStrictNumRange,
  isObjIdAliasedInState,
  narrowDisjunctByProp,
  refineByConcreteAllowlist,
  refineObjectKeysArgNonEmpty,
  withNumericBoundsFacet,
} = require("./allowlists-and-loops.js");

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
const RANGE_OPS = Object.freeze({
  '<':  Object.freeze({ taken: '<',  notTaken: '>=' }),
  '<=': Object.freeze({ taken: '<=', notTaken: '>'  }),
  '>':  Object.freeze({ taken: '>',  notTaken: '<=' }),
  '>=': Object.freeze({ taken: '>=', notTaken: '<'  }),
});

function refineRangePredicates(state, def, defs, op, taken, db, blocks, ctx) {
  const rangeOps = RANGE_OPS;
  if (rangeOps[op]) {
    const activeRangeOp = taken ? rangeOps[op].taken : rangeOps[op].notTaken;
    const stampIdxLtLenBounds = (st) => {
      if ((activeRangeOp !== '<' && activeRangeOp !== '<=' &&
           activeRangeOp !== '>' && activeRangeOp !== '>=') || !st.heap) return st;
      const isStrict = activeRangeOp === '<' || activeRangeOp === '>';
      const idxReg = (activeRangeOp === '<' || activeRangeOp === '<=') ? def.left : def.right;
      const lenReg = (activeRangeOp === '<' || activeRangeOp === '<=') ? def.right : def.left;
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
      let subOffset = 0;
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
        if (lenDef.op === OP.BIN_OP && lenDef.operator === '-' &&
            lenDef.left != null && lenDef.right != null && !seenLen.has(lenDef.left)) {
          const rhsRange = extractStrictNumRange(D.getReg(st, lenDef.right));
          if (rhsRange && Number.isFinite(rhsRange.lo) && rhsRange.lo >= 0) {
            subOffset += rhsRange.lo;
            seenLen.add(lenDef.left);
            lenDef = defs.get(lenDef.left);
            continue;
          }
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
      if (!isStrict && subOffset < 1) return st;
      if (!lenDef || lenDef.op !== OP.GET_PROP || lenDef.propName !== 'length' || lenDef.object == null) return st;
      const arrReg = lenDef.object;
      st = refineObjectKeysArgNonEmpty(st, defs, arrReg, blocks, db, ctx);
      const arrV = D.getReg(st, arrReg);
      if (!arrV || arrV.kind === D.V.BOTTOM) return st;
      const singleObj = arrV.kind === D.V.OBJECT && arrV.objId ? arrV : null;
      const singleCell = singleObj ? D.overlayGetField(st.heap, singleObj.objId, 'length') : null;
      const curShrinkEp = (ctx && ctx.epochs.arrShrink) || 0;
      const lenReadEp = (ctx && ctx.frame && ctx.frame.lenReadShrinkEpoch && lenDef.dest != null) ? ctx.frame.lenReadShrinkEpoch.get(lenDef.dest) : undefined;
      const lenEpFresh = (typeof lenReadEp === 'number' && lenReadEp === curShrinkEp);
      if (singleCell && singleCell.kind === 'Array') {
        D.noteAuxMetaRead(st.heap, singleObj.objId, D.AUX_META_IS_SUMMARY | D.AUX_META_LENGTH_SHRUNK);
      }
      const singleDenseNoHoles = !!(singleCell && singleCell.kind === 'Array' && !singleCell.isSummary &&
        singleCell.fields && singleCell.fields.length &&
        !D.cellMeta(singleCell, 'hasDeletedProp') && !D.cellMeta(singleCell, 'hasHoles'));
      const singleShrunk = !!(singleDenseNoHoles && D.cellMeta(singleCell, 'lengthShrunk'));
      const singleDenseNonSummary = singleDenseNoHoles && !singleShrunk;
      const singleDenseForBounds = singleDenseNonSummary || (singleDenseNoHoles && lenEpFresh);
      let boundsTok = singleDenseForBounds ? singleObj.objId : null;
      let summaryNeedsShrinkEpoch = false;
      if (!boundsTok && ctx && ctx.walk.fnStack && ctx.walk.fnActStack &&
          ctx.walk.fnStack.length > 0 && ctx.walk.fnStack.length === ctx.walk.fnActStack.length) {
        let curR = arrReg;
        const seenR = new Set();
        while (curR != null && !seenR.has(curR)) {
          seenR.add(curR);
          const rd = defs.get(curR);
          if (rd && rd.op === OP.COPY && rd.src != null) { curR = rd.src; continue; }
          break;
        }
        const rootDef = defs.get(curR);
        const isRegInvariant = (r, rDef) => {
          if (!rDef || rDef.op === OP.PARAM) return true;
          if (rDef.op !== OP.PHI && blocks instanceof Map && blocks.size > 0) {
            const entryBlk = blocks.values().next().value;
            const entryHasPred = !!(entryBlk && Array.isArray(entryBlk.preds) && entryBlk.preds.length > 0);
            if (entryBlk && !entryHasPred && Array.isArray(entryBlk.instructions)) {
              for (let ii = 0; ii < entryBlk.instructions.length; ii++) {
                if (entryBlk.instructions[ii] && entryBlk.instructions[ii].dest === r) {
                  return true;
                }
              }
            }
          }
          return false;
        };
        const isOpaqueWebIdlCol = (av) => {
          if (!av || av.kind !== D.V.OPAQUE || av.innerType || !av.typeName || av.typeName === 'ReadableStream') return false;
          if (!db || !db.types || !Object.prototype.hasOwnProperty.call(db.types, av.typeName)) return false;
          const td = db.types[av.typeName];
          return !!(td && typeof td.iteratesType === 'string');
        };
        const invariant = isRegInvariant(curR, rootDef);
        if (invariant && D.disjunctVariants(arrV).some((av) => {
          if (!av) return false;
          if (av.kind === D.V.OPAQUE && av.typeName === 'Array' && av.jsonDecoded && !av.domCell &&
              !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated))) {
            return true;
          }
          if (isOpaqueWebIdlCol(av)) return true;
          if (av.kind !== D.V.OBJECT || !av.objId) return false;
          const acv = D.overlayGetField(st.heap, av.objId, 'length');
          if (!(acv && acv.kind === 'Array' && acv.fields && acv.fields.length &&
              !D.cellMeta(acv, 'hasDeletedProp') && !D.cellMeta(acv, 'hasHoles'))) return false;
          D.noteAuxMetaRead(st.heap, av.objId, D.AUX_META_LENGTH_SHRUNK);
          if (D.cellMeta(acv, 'lengthShrunk')) {
            if (!lenEpFresh) return false;
            summaryNeedsShrinkEpoch = true;
          }
          return true;
        })) {
          const curFn = ctx.walk.fnStack[ctx.walk.fnStack.length - 1];
          const actId = ctx.walk.fnActStack[ctx.walk.fnActStack.length - 1];
          if (curFn && actId != null) {
            boundsTok = 'sreg:' + curFn.id + '#' + actId + ':' + curR;
            if (ctx.epochs) ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
          }
        } else if (rootDef && rootDef.op === OP.GET_PROP && rootDef.object != null && typeof rootDef.propName === 'string' &&
            D.disjunctVariants(arrV).some(isOpaqueWebIdlCol)) {
          let ownerR = rootDef.object;
          const seenO = new Set();
          while (ownerR != null && !seenO.has(ownerR)) {
            seenO.add(ownerR);
            const od = defs.get(ownerR);
            if (od && od.op === OP.COPY && od.src != null) { ownerR = od.src; continue; }
            break;
          }
          if (isRegInvariant(ownerR, defs.get(ownerR))) {
            const curFn = ctx.walk.fnStack[ctx.walk.fnStack.length - 1];
            const actId = ctx.walk.fnActStack[ctx.walk.fnActStack.length - 1];
            if (curFn && actId != null) {
              boundsTok = 'sprop:' + curFn.id + '#' + actId + ':' + ownerR + '.' + rootDef.propName;
              if (ctx.epochs) ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
            }
          }
        }
      }
      if (!boundsTok) return st;
      if (singleShrunk || summaryNeedsShrinkEpoch) {
        boundsTok = boundsTok + '@se:' + curShrinkEp;
        if (ctx && ctx.epochs) ctx.epochs.seTokMint = (ctx.epochs.seTokMint || 0) + 1;
      }
      const stamped = withNumericBoundsFacet(curIdxVal, 'inBoundsOf', boundsTok);
      if (stamped !== curIdxVal) {
        st = D.refineReg(st, idxReg, stamped);
        st = refineClosureCellIfRead(st, defs, idxReg, stamped);
      }
      if (singleDenseNonSummary) {
        const effLo = isStrict ? (Math.floor(idxRange.lo + subOffset) + 1) : Math.ceil(idxRange.lo + subOffset);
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
      } else if (indexInAllowlist &&
          !calleeIsUserFunction(state, idxDef) && !builtinMethodTampered(ctx, state, idxDef)) {
        const needle = D.getReg(state, idxDef.args[0]);
        if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
          state = refineStringContains(state, defs, idxDef.thisArg, needle);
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
          const ac = D.overlayGetField(state.heap, arrV.objId, 'length');
          const escaped = !!(ctx && ctx.alloc && ctx.alloc.escapedObjIds.has(arrV.objId));
          if (ac && ac.kind === 'Array') {
            D.noteAuxMetaRead(state.heap, arrV.objId, D.AUX_META_IS_SUMMARY | D.AUX_META_ARRAY_ANY);
          }
          if (ac && ac.kind === 'Array' && !ac.isSummary && ac.fields &&
              ac.fields.length && D.leq(varValue, ac.fields.length) && D.leq(ac.fields.length, varValue) &&
              !D.cellMeta(ac, 'hasDeletedProp') && !D.cellMeta(ac, 'hasHoles') &&
              ((ac.denseBounded && ac.maybeAbsentFields && ac.maybeAbsentFields.size > 0) ||
                (D.cellMeta(ac, 'any') && !D.leq(ac.fields.length, refined))) &&
              (!escaped || !isObjIdAliasedInState(state, arrV.objId, arrReg, ctx))) {
            D.overlayGet(state.heap, arrV.objId);
            state = applyDenseArrayLenLowerBound(state, arrV, ac, newLo, refined);
          }
        }
      }
    }
    return stampIdxLtLenBounds(state);
  }
  return state;
}

module.exports = {
  RANGE_OPS,
  refineRangePredicates,
};
