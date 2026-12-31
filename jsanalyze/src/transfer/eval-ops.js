// transfer/eval-ops.js — Expression, binary/unary operator, key-enumeration,
// ToPrimitive, instanceof, URLSearchParams serialization, and custom-iterable
// evaluation orchestrator.
//
// Extracted from `src/transfer.js` and wired via the shared frozen
// `TransferRegistry` view (`deps`). Strictly iterative; zero catch clauses.

'use strict';

const D = require('../domain.js');
const GEN = require('../generations.js');
const SMT = require('../smt.js');
const TF = require('../taint-facts.js');
const { OP } = require('../ir.js');
const { REASONS } = require('../assumptions.js');
const { computeBinOp, binOpThrowInfo } = require('./operators.js');
const { getFunctionById, siteObjId } = require('./primitives.js');
const { createHasKey } = require('./eval-ops/has-key.js');
const { createInstanceof } = require('./eval-ops/instanceof.js');
const { createCoercionIter } = require('./eval-ops/coercion-iter.js');

const { OBJECT_PROTO_KEYS } = D;

function createEvalOps(deps) {
  const {
    hasOwn,
    dbType,
    unwrapPromiseValue,
    markMayThrow,
    markDefiniteThrow,
    instrLoc,
    extractValueFormula,
    propLookupForVariant,
    resolveProxyChain,
    invokeCalleeValue,
  } = deps;

  const {
    extractExactOwnObjectKeys,
    forInKeys,
    collectProtoChainKeys,
    inheritedOrHiddenMember,
    evalObjectHasKey,
  } = createHasKey(deps);

  const {
    evalProtoInstanceof,
  } = createInstanceof(deps);

  const {
    serializeUrlSearchParamsValue,
    coerceObjectToPrimitive,
    materializeCustomIterable,
  } = createCoercionIter(deps);

  function applyBinOp(ctx, state, instr) {
    const left = D.getReg(state, instr.left);
    const rawLeft = instr.left ? D.overlayGet(state.regs, instr.left) : undefined;
    const rawRight = instr.right ? D.overlayGet(state.regs, instr.right) : undefined;
    const right = D.getReg(state, instr.right);
    const loc = instrLoc(ctx, instr);
    const op = instr.operator;
    if ((rawLeft && rawLeft.kind === D.V.BOTTOM) ||
        (rawRight && rawRight.kind === D.V.BOTTOM && op !== '||' && op !== '&&' && op !== '??')) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    const throwInfo = binOpThrowInfo(op, left, right);
    if (throwInfo) {
      if (throwInfo.kind === 'definite') {
        state = markDefiniteThrow(ctx, state, D.opaque([], throwInfo.errorType, loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      state = markMayThrow(state);
    }
    if (op === 'in') {
      if (instr.isWithCheck && right && (right.kind === D.V.OPAQUE || right.kind === D.V.TOP)) {
        return D.setReg(state, instr.dest, D.concrete(false, 'boolean', loc));
      }
      if (!instr.isPrivateIn && right && right.kind === D.V.OBJECT && right.objId) {
        const rCell = D.overlayGetStruct(state.heap, right.objId);
        let proxyObj = (rCell && rCell.kind === 'Proxy') ? right : null;
        if (!proxyObj && rCell) {
          const ownRes = evalObjectHasKey(state, right, left, false, loc, ctx.typeDB, ctx, instr.left);
          if (!(ownRes && ownRes.kind === D.V.CONCRETE && ownRes.value === true)) {
            const pSeen = new Set([right.objId]);
            let curP = rCell;
            for (let hop = 0; hop < 8 && curP; hop++) {
              const pList = D.cellProtos(curP);
              if (pList.length !== 1 || !pList[0] || pSeen.has(pList[0])) break;
              const pid = pList[0];
              pSeen.add(pid);
              const pc = D.overlayGetStruct(state.heap, pid);
              if (!pc) break;
              if (pc.kind === 'Proxy') { proxyObj = D.objectRef(pid, 'Object', loc); break; }
              curP = pc;
            }
          }
        }
        if (proxyObj) {
          D.overlayGet(state.heap, proxyObj.objId);
          return (async () => {
            let curSt = state;
            let curRight = proxyObj;
            const chain = resolveProxyChain(curSt, curRight, 'has');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              curSt = markDefiniteThrow(ctx, curSt, D.opaque([], 'TypeError', loc), loc);
              return D.setReg(curSt, instr.dest, D.bottom());
            }
            if (chain.revoked) curSt = markMayThrow(curSt);
            let trapOut = null;
            let trapKey = left || D.concrete(undefined, undefined, loc);
            if (trapKey.kind === D.V.CONCRETE && typeof trapKey.value !== 'string' && typeof trapKey.value !== 'symbol') {
              let sk = D.concrete(String(trapKey.value), 'string', loc, trapKey.labels);
              if (trapKey.assumptionIds && trapKey.assumptionIds.length > 0) {
                sk = D.withAssumptionIds(sk, trapKey.assumptionIds);
              }
              trapKey = sk;
            } else if (trapKey.kind === D.V.ONE_OF && Array.isArray(trapKey.values) &&
                trapKey.values.length > 0 && trapKey.values.every(x => typeof x !== 'symbol') &&
                !trapKey.values.every(x => typeof x === 'string')) {
              let sk = D.oneOf(trapKey.values.map(x => String(x)), 'string', loc, trapKey.labels);
              if (trapKey.assumptionIds && trapKey.assumptionIds.length > 0) {
                sk = D.withAssumptionIds(sk, trapKey.assumptionIds);
              }
              trapKey = sk;
            } else if (trapKey.kind === D.V.INTERVAL) {
              trapKey = D.opaque(trapKey.assumptionIds || [], 'String', loc, trapKey.labels);
            } else if (trapKey.kind === D.V.OPAQUE && trapKey.typeName !== 'String' && trapKey.typeName !== 'Symbol' &&
                (trapKey.jsonDecoded || trapKey.typeName === 'Number' || trapKey.typeName === 'Boolean' ||
                 trapKey.typeName === 'BigInt')) {
              trapKey = D.opaque(trapKey.assumptionIds || [], 'String', loc, trapKey.labels);
            }
            let anyTrapBottom = false;
            for (const trEntry of chain.traps) {
              const r = await invokeCalleeValue(ctx, curSt, instr, trEntry.trap, trEntry.handler, [trEntry.target, trapKey], loc);
              curSt = r.state;
              if (!r.value || r.value.kind === D.V.BOTTOM) { anyTrapBottom = true; continue; }
              const tr = D.truthiness(r.value);
              const outB = tr !== null
                ? D.withFormula(D.concrete(tr, 'boolean', loc), SMT.mkConst(tr))
                : D.opaque(r.value && r.value.assumptionIds ? r.value.assumptionIds : [], 'Boolean', loc, r.value && r.value.labels);
              trapOut = trapOut ? D.join(trapOut, outB, ctx.typeDB) : outB;
            }
            if (chain.targets.length === 0) {
              return D.setReg(curSt, instr.dest, trapOut || (anyTrapBottom ? D.bottom() : D.opaque([], 'Boolean', loc)));
            }
            curRight = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
            if (trapOut) {
              const res = evalObjectHasKey(curSt, curRight, left, false, loc, ctx.typeDB, ctx, instr.left);
              const combined = res ? D.join(trapOut, res, ctx.typeDB) : D.opaque([], 'Boolean', loc);
              return D.setReg(curSt, instr.dest, combined);
            }
            const inRes = evalObjectHasKey(curSt, curRight, left, true, loc, ctx.typeDB, ctx, instr.left);
            if (inRes) return D.setReg(curSt, instr.dest, inRes);
            return applyBinOpPostCoerce(ctx, curSt, instr, left, curRight, loc, op);
          })();
        }
      }
      if (instr.isPrivateIn && left && left.kind === D.V.CONCRETE && typeof left.value === 'string') {
        // ES2022 `#priv in obj`: checks own private field/method/accessor directly on heap cell.
        const privKey = left.value;
        const rVars = D.disjunctVariants(unwrapPromiseValue(right));
        let acc = null;
        let allKnown = rVars.length > 0;
        for (const rv of rVars) {
          if (rv && rv.kind === D.V.OBJECT && rv.objId) {
            const cell = D.overlayGet(state.heap, rv.objId);
            if (cell) {
              const has = D.cellMapGet(cell, 'privates', privKey) !== undefined ||
                D.cellMapGet(cell, 'privateGetters', privKey) !== undefined ||
                D.cellMapGet(cell, 'privateSetters', privKey) !== undefined;
              const bVal = D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
              acc = acc ? D.join(acc, bVal, ctx.typeDB) : bVal;
              continue;
            }
          }
          allKnown = false;
          break;
        }
        if (allKnown && acc) return D.setReg(state, instr.dest, acc);
      }
      const inRes = evalObjectHasKey(state, right, left, !instr.isPrivateIn, loc, ctx.typeDB, ctx, instr.left, instr.right);
      if (inRes) return D.setReg(state, instr.dest, inRes);
      return applyBinOpPostCoerce(ctx, state, instr, left, right, loc, op);
    }
    if (op === 'instanceof') {
      return (async () => {
        let curSt = state;
        const rVars = D.disjunctVariants(unwrapPromiseValue(right));
        let hasCustomHook = false;
        let allCustomHook = rVars.length > 0;
        let hookResult = null;
        let anyHookBottom = false;
        for (let ri = 0; ri < rVars.length; ri++) {
          const rv = rVars[ri];
          const symFn = rv && (rv.kind === D.V.OBJECT || rv.kind === D.V.CLOSURE || rv.boundCall)
            ? propLookupForVariant(ctx, curSt, rv, { propName: 'hasInstance', propKind: 'symbol' }, loc)
            : null;
          const callables = symFn
            ? D.disjunctVariants(symFn).filter(v => v && (v.kind === D.V.CLOSURE || v.boundCall))
            : [];
          if (callables.length > 0) {
            hasCustomHook = true;
            for (let ci = 0; ci < callables.length; ci++) {
              const hr = await invokeCalleeValue(ctx, curSt, instr, callables[ci], rv, [left], loc);
              curSt = hr.state;
              if (!hr.value || hr.value.kind === D.V.BOTTOM) { anyHookBottom = true; continue; }
              const tr = D.truthiness(hr.value);
              const bv = tr !== null
                ? D.withFormula(D.concrete(tr, 'boolean', loc), SMT.mkConst(tr))
                : D.opaque([], 'Boolean', loc);
              hookResult = hookResult ? D.join(hookResult, bv, ctx.typeDB) : bv;
            }
          } else {
            allCustomHook = false;
          }
        }
        if (hasCustomHook) {
          if (allCustomHook && (hookResult || anyHookBottom)) return D.setReg(curSt, instr.dest, hookResult || D.bottom());
          const io = await evalProtoInstanceof(ctx, curSt, left, right, loc, instr);
          curSt = io.state;
          if (io.threw && !hookResult) return D.setReg(curSt, instr.dest, D.bottom());
          const combined = (io.value && hookResult) ? D.join(hookResult, io.value, ctx.typeDB) : (hookResult || io.value);
          if (combined) return D.setReg(curSt, instr.dest, combined);
        }
        const io = await evalProtoInstanceof(ctx, curSt, left, right, loc, instr);
        curSt = io.state;
        if (io.threw) return D.setReg(curSt, instr.dest, D.bottom());
        if (io.value) return D.setReg(curSt, instr.dest, io.value);
        return applyBinOpPostCoerce(ctx, curSt, instr, left, right, loc, op);
      })();
    }
    const needsObjectCoercion = (v) => {
      if (!v) return false;
      if (v.kind === D.V.OBJECT) return true;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) {
          if (v.variants[i] && v.variants[i].kind === D.V.OBJECT) return true;
        }
      }
      return false;
    };
    // ECMA-262 implicit ToPrimitive coercions on Object operands:
    if (op === '+') {
      const needL = needsObjectCoercion(left);
      const needR = needsObjectCoercion(right);
      if (needL || needR) {
        const hint = instr.isTemplateConcat ? 'string' : 'default';
        const finishR = (curSt, l, rr) => {
          if (rr && typeof rr.then === 'function') {
            return rr.then((r2) => applyBinOpPostCoerce(ctx, r2.state, instr, l, r2.value, loc, op));
          }
          return applyBinOpPostCoerce(ctx, rr.state, instr, l, rr.value, loc, op);
        };
        const afterL = (curSt, l) => {
          if (!needR) return applyBinOpPostCoerce(ctx, curSt, instr, l, right, loc, op);
          return finishR(curSt, l, coerceObjectToPrimitive(ctx, curSt, instr, right, hint, loc));
        };
        if (needL) {
          const lr = coerceObjectToPrimitive(ctx, state, instr, left, hint, loc);
          if (lr && typeof lr.then === 'function') {
            return lr.then((l2) => afterL(l2.state, l2.value));
          }
          return afterL(lr.state, lr.value);
        }
        return afterL(state, left);
      }
    } else if (op === '-' || op === '*' || op === '/' || op === '%' || op === '**' ||
               op === '&' || op === '|' || op === '^' || op === '<<' || op === '>>' || op === '>>>' ||
               op === '<' || op === '<=' || op === '>' || op === '>=') {
      const needL = needsObjectCoercion(left);
      const needR = needsObjectCoercion(right);
      if (needL || needR) {
        const finishR = (curSt, l, rr) => {
          if (rr && typeof rr.then === 'function') {
            return rr.then((r2) => applyBinOpPostCoerce(ctx, r2.state, instr, l, r2.value, loc, op));
          }
          return applyBinOpPostCoerce(ctx, rr.state, instr, l, rr.value, loc, op);
        };
        const afterL = (curSt, l) => {
          if (!needR) return applyBinOpPostCoerce(ctx, curSt, instr, l, right, loc, op);
          return finishR(curSt, l, coerceObjectToPrimitive(ctx, curSt, instr, right, 'number', loc));
        };
        if (needL) {
          const lr = coerceObjectToPrimitive(ctx, state, instr, left, 'number', loc);
          if (lr && typeof lr.then === 'function') {
            return lr.then((l2) => afterL(l2.state, l2.value));
          }
          return afterL(lr.state, lr.value);
        }
        return afterL(state, left);
      }
    } else if ((op === '==' || op === '!=') &&
               !D.areSameValueRegs(ctx, state, instr.left, instr.right)) {
      const isNonNullishPrim = (v) => {
        if (!v) return false;
        if (v.kind === D.V.CONCRETE) return v.value != null && typeof v.value !== 'object';
        if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          return v.values.every(x => x != null && typeof x !== 'object');
        }
        if (v.kind === D.V.OPAQUE) {
          const tn = v.typeName;
          return tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol';
        }
        return false;
      };
      const hasCoercibleObj = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return false;
        const vs = D.disjunctVariants(v);
        for (let i = 0; i < vs.length; i++) {
          const vv = vs[i];
          if (!vv) continue;
          if (vv.kind === D.V.OBJECT) return true;
          if (vv.kind === D.V.OPAQUE && vv.jsonDecoded && vv.refinedProps &&
              GEN.refinementLive(ctx, vv.refinedProps) &&
              (hasOwn(vv.refinedProps, 'toString') || hasOwn(vv.refinedProps, 'valueOf'))) {
            return true;
          }
        }
        return false;
      };
      const lIsObj = hasCoercibleObj(left);
      const rIsObj = hasCoercibleObj(right);
      if (lIsObj && !rIsObj && isNonNullishPrim(right)) {
        return (async () => {
          const lr = await coerceObjectToPrimitive(ctx, state, instr, left, 'default', loc);
          if (D.isDefiniteThrow(lr.state)) return D.setReg(lr.state, instr.dest, D.bottom());
          return applyBinOpPostCoerce(ctx, lr.state, instr, lr.value, right, loc, op);
        })();
      }
      if (rIsObj && !lIsObj && isNonNullishPrim(left)) {
        return (async () => {
          const rr = await coerceObjectToPrimitive(ctx, state, instr, right, 'default', loc);
          if (D.isDefiniteThrow(rr.state)) return D.setReg(rr.state, instr.dest, D.bottom());
          return applyBinOpPostCoerce(ctx, rr.state, instr, left, rr.value, loc, op);
        })();
      }
    }
    return applyBinOpPostCoerce(ctx, state, instr, left, right, loc, op);
  }

  function applyBinOpPostCoerce(ctx, state, instr, left, right, loc, op) {
    if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
        left && left.kind !== D.V.BOTTOM && right && right.kind !== D.V.BOTTOM &&
        D.areSameValueRegs(ctx, state, instr.left, instr.right)) {
      const isDefNotNaN = (v) => {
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
            if (vv.jsonDecoded) continue;
            if (vv.typeNames && vv.typeNames.size > 0) {
              for (const tn of vv.typeNames) {
                if (!tn || tn === 'Number' || tn === 'number') return false;
              }
              continue;
            }
            if (vv.typeName && vv.typeName !== 'Number' && vv.typeName !== 'number') continue;
            if (vv.objectOrNull || vv.boundCall || vv.strPattern) continue;
            return false;
          }
          return false;
        }
        return true;
      };
      if (isDefNotNaN(left) || isDefNotNaN(right)) {
        const resBool = (op === '===' || op === '==');
        return D.setReg(state, instr.dest, D.withFormula(D.concrete(resBool, 'boolean', loc), SMT.mkConst(resBool)));
      }
    }
    let result = computeBinOp(op, left, right, loc, ctx.typeDB, ctx);
    if (op === '+' && result &&
        (result.kind === D.V.CONCRETE || result.kind === D.V.ONE_OF || result.kind === D.V.INTERVAL)) {
      const nextSet = (left && left.inBoundsNextOf && left.inBoundsNextOf.size > 0 &&
          right && right.kind === D.V.CONCRETE && right.value === 1)
        ? left.inBoundsNextOf
        : ((right && right.inBoundsNextOf && right.inBoundsNextOf.size > 0 &&
            left && left.kind === D.V.CONCRETE && left.value === 1)
          ? right.inBoundsNextOf : null);
      if (nextSet) {
        const mergedSet = (result.inBoundsOf && result.inBoundsOf.size > 0)
          ? D.freezeSet([...result.inBoundsOf, ...nextSet])
          : nextSet;
        result = Object.freeze(Object.assign({}, result, { inBoundsOf: mergedSet }));
      }
    }
    // ECMA-262 §10.4.2: for a dense zero-hole array `a`, `a.length - k` with
    // integer `k >= 1` and `a.length - k >= 0` is strictly in `[0, a.length)`.
    if (op === '-' && result &&
        (result.kind === D.V.CONCRETE || result.kind === D.V.ONE_OF || result.kind === D.V.INTERVAL) &&
        right && right.kind === D.V.CONCRETE && typeof right.value === 'number' &&
        Number.isInteger(right.value) && right.value >= 1 &&
        D.isPositiveNumVal(left) && D.isNonNegativeIntVal(result) &&
        instr && instr.left != null && state.heap &&
        ctx && ctx.module && ctx.step.currentFnId != null) {
      const curFn = getFunctionById(ctx.module, ctx.step.currentFnId);
      const defs = curFn && curFn._defs;
      if (defs) {
        let lenDef = defs.get(instr.left);
        const seenLen = new Set([instr.left]);
        while (lenDef) {
          if (lenDef.op === OP.COPY && lenDef.src != null && !seenLen.has(lenDef.src)) {
            seenLen.add(lenDef.src);
            lenDef = defs.get(lenDef.src);
            continue;
          }
          if (lenDef.op === OP.UN_OP && lenDef.operator === '+' &&
              lenDef.operand != null && !seenLen.has(lenDef.operand)) {
            seenLen.add(lenDef.operand);
            lenDef = defs.get(lenDef.operand);
            continue;
          }
          break;
        }
        if (lenDef && lenDef.op === OP.GET_PROP && lenDef.propName === 'length' && lenDef.object != null) {
          const arrReg = lenDef.object;
          const arrV = D.getReg(state, arrReg);
          if (arrV && arrV.kind !== D.V.BOTTOM) {
            const singleObj = arrV.kind === D.V.OBJECT && arrV.objId ? arrV : null;
            const singleCell = singleObj ? D.overlayGetField(state.heap, singleObj.objId, 'length') : null;
            const curShrinkEp = (ctx.epochs && ctx.epochs.arrShrink) || 0;
            const lenReadEp = (ctx.frame && ctx.frame.lenReadShrinkEpoch && lenDef.dest != null)
              ? ctx.frame.lenReadShrinkEpoch.get(lenDef.dest)
              : undefined;
            const lenEpFresh = (typeof lenReadEp === 'number' && lenReadEp === curShrinkEp);
            if (singleCell && singleCell.kind === 'Array') {
              D.noteAuxMetaRead(state.heap, singleObj.objId, D.AUX_META_IS_SUMMARY | D.AUX_META_LENGTH_SHRUNK);
            }
            const singleDenseNoHoles = !!(singleCell && singleCell.kind === 'Array' && !singleCell.isSummary &&
              singleCell.fields && singleCell.fields.length &&
              !D.cellMeta(singleCell, 'hasDeletedProp') && !D.cellMeta(singleCell, 'hasHoles'));
            const singleShrunk = !!(singleDenseNoHoles && D.cellMeta(singleCell, 'lengthShrunk'));
            const singleDenseForBounds = (singleDenseNoHoles && !singleShrunk) || (singleDenseNoHoles && lenEpFresh);
            let boundsTok = singleDenseForBounds ? singleObj.objId : null;
            let summaryNeedsShrinkEpoch = false;
            if (!boundsTok && ctx.walk && ctx.walk.fnStack && ctx.walk.fnActStack &&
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
              let invariant = !rootDef || rootDef.op === OP.PARAM;
              const blocks = curFn.cfg && curFn.cfg.blocks;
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
                    !(ctx.opaque && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated))) {
                  return true;
                }
                if (av.kind !== D.V.OBJECT || !av.objId) return false;
                const acv = D.overlayGetField(state.heap, av.objId, 'length');
                if (!(acv && acv.kind === 'Array' && acv.fields && acv.fields.length &&
                    !D.cellMeta(acv, 'hasDeletedProp') && !D.cellMeta(acv, 'hasHoles'))) return false;
                D.noteAuxMetaRead(state.heap, av.objId, D.AUX_META_LENGTH_SHRUNK);
                if (D.cellMeta(acv, 'lengthShrunk')) {
                  if (!lenEpFresh) return false;
                  summaryNeedsShrinkEpoch = true;
                }
                return true;
              })) {
                const actId = ctx.walk.fnActStack[ctx.walk.fnActStack.length - 1];
                if (actId != null) {
                  boundsTok = 'sreg:' + curFn.id + '#' + actId + ':' + curR;
                  if (ctx.epochs) ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
                }
              }
            }
            if (boundsTok) {
              if (singleShrunk || summaryNeedsShrinkEpoch) {
                boundsTok = boundsTok + '@se:' + curShrinkEp;
                if (ctx && ctx.epochs) ctx.epochs.seTokMint = (ctx.epochs.seTokMint || 0) + 1;
              }
              const mergedSet = (result.inBoundsOf && result.inBoundsOf.size > 0)
                ? D.freezeSet([...result.inBoundsOf, boundsTok])
                : D.freezeSet([boundsTok]);
              result = Object.freeze(Object.assign({}, result, { inBoundsOf: mergedSet }));
            }
          }
        }
      }
    }
    const canMintSk = !!(op === '+' && result && result.kind === D.V.OPAQUE && result.typeName === 'String' &&
        !(result.labels && result.labels.size > 0) && ctx && instr && instr._id != null && (
          result.freshExpando ||
          (result.strPattern && (result.strPattern.prefix || result.strPattern.suffix) &&
           !(ctx.step && ctx.step.inLoopBlock) &&
           !(state.callStack && state.callStack.some(f => f && f.inLoop)))
        ));
    if (canMintSk) {
      const skId = siteObjId(ctx, state, instr, 'sk');
      if (ctx.alloc.seenSingletonKeyIds.has(skId)) {
        ctx.alloc.multiSingletonKeyIds.add(skId);
      } else {
        ctx.alloc.seenSingletonKeyIds.add(skId);
        if (result.strPattern) {
          ctx.alloc.singletonKeyPatterns.set(skId, result.strPattern);
        }
        if (ctx.alloc.fnMintedSkIds && ctx.walk && Array.isArray(ctx.walk.fnStack)) {
          for (let fi = 0; fi < ctx.walk.fnStack.length; fi++) {
            const fObj = ctx.walk.fnStack[fi];
            if (!fObj || !fObj.id) continue;
            let s = ctx.alloc.fnMintedSkIds.get(fObj.id);
            if (!s) { s = new Set(); ctx.alloc.fnMintedSkIds.set(fObj.id, s); }
            s.add(skId);
          }
        }
        result = Object.freeze(Object.assign({}, result, { singletonKeyId: skId }));
      }
    }
    const preDr = state.denseRel;
    let outState = D.setReg(state, instr.dest, result);
    if (result && result.kind !== D.V.BOTTOM) {
      if (op === '+' && D.isDefinitelyNumberVal(result)) {
        const baseReg = (right && right.kind === D.V.CONCRETE && right.value === 1)
          ? instr.left
          : ((left && left.kind === D.V.CONCRETE && left.value === 1) ? instr.right : null);
        if (baseReg != null && baseReg !== instr.dest) {
          outState = D.setDenseInc(outState, baseReg, instr.dest);
        }
      } else if (op === '-' && right && right.kind === D.V.CONCRETE && right.value === 1 &&
          instr.left != null && instr.left !== instr.dest &&
          D.isPositiveNumVal(left) && D.isNonNegativeIntVal(result)) {
        outState = D.setDenseInc(outState, instr.dest, instr.left);
        if (preDr && preDr.lenReg && preDr.lenReg[instr.left]) {
          const lr = preDr.lenReg[instr.left];
          if (lr && lr.delta === 0) {
            outState = D.setDenseLenReg(outState, instr.dest, lr.objId, -1);
          }
        }
      }
    }
    return outState;
  }

  function applyUnOp(ctx, state, instr) {
    const rawOperand = instr.operand ? D.overlayGet(state.regs, instr.operand) : undefined;
    if (rawOperand && rawOperand.kind === D.V.BOTTOM) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    const operand = D.getReg(state, instr.operand);
    const loc = instrLoc(ctx, instr);
    const op = instr.operator;
    if ((op === '+' || op === '-' || op === '~') && operand &&
        (operand.kind === D.V.OBJECT ||
         (operand.kind === D.V.DISJUNCT && Array.isArray(operand.variants) &&
          operand.variants.some(v => v && v.kind === D.V.OBJECT)))) {
      return (async () => {
        const cr = await coerceObjectToPrimitive(ctx, state, instr, operand, 'number', loc);
        return applyUnOpPostCoerce(ctx, cr.state, instr, cr.value, loc, op);
      })();
    }
    return applyUnOpPostCoerce(ctx, state, instr, operand, loc, op);
  }

  function applyUnOpPostCoerce(ctx, state, instr, operand, loc, op) {
    const preUnDr = (op === '+' && instr.operand != null && D.isDefinitelyNumberVal(operand))
      ? state.denseRel
      : null;
    const setNumericPlusAlias = (st, val) => {
      let out = D.setReg(st, instr.dest, val);
      if (preUnDr && val && val.kind !== D.V.BOTTOM) {
        out = D.aliasDenseRelReg(out, instr.operand, instr.dest, preUnDr);
      }
      return out;
    };
    if ((op === '+' || op === '-' || op === '~') && operand && operand.kind === D.V.DISJUNCT) {
      const vars = D.disjunctVariants(operand);
      let anyThrow = false;
      let allThrow = vars.length > 0;
      for (let i = 0; i < vars.length; i++) {
        const v = vars[i];
        const vThrows = !!(v && (
          (v.kind === D.V.OPAQUE && (v.typeName === 'Symbol' || (op === '+' && v.typeName === 'BigInt'))) ||
          (op === '+' && v.kind === D.V.CONCRETE && typeof v.value === 'bigint') ||
          (op === '+' && v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.every(x => typeof x === 'bigint'))
        ));
        if (vThrows) anyThrow = true;
        else allThrow = false;
      }
      if (allThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (anyThrow) state = markMayThrow(state);
    }
    const opLabels = (operand && operand.labels) || D.EMPTY_LABELS;
    const opIds = (operand && operand.assumptionIds) ? operand.assumptionIds.slice() : [];
    const opSan = (op === '~' && opLabels.size > 0)
      ? TF.NUM_ATOM
      : (op === '!' ? null : ((operand && operand.sanitizedFor) || null));
    const preserveTaint = (op !== 'void' && op !== 'typeof');

    const attachUnOpMeta = (val) => {
      let out = val;
      if (preserveTaint && opLabels.size > 0) {
        if (!out.labels || out.labels.size === 0) out = D.withLabels(out, opLabels);
        if (opSan) out = D.withSanitizedFor(out, opSan);
      }
      if (opIds.length > 0) out = D.withAssumptionIds(out, opIds);
      return out;
    };

    if (op === 'void') {
      return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
    }
    if (op === '+' && operand && operand.kind === D.V.OPAQUE && operand.validDateNow &&
        opLabels.size === 0 && !(ctx && ctx.tamper && ctx.tamper.builtinProtoTouched)) {
      return D.setReg(state, instr.dest, attachUnOpMeta(D.interval(0, 8640000000000000, loc, undefined, true)));
    }
    if (operand && operand.kind === D.V.INTERVAL) {
      if (op === '+') {
        return setNumericPlusAlias(state, operand);
      }
      if (op === '-') {
        if (opLabels.size > 0) {
          return D.setReg(state, instr.dest, attachUnOpMeta(D.opaque(opIds, 'Number', loc, opLabels)));
        }
        return D.setReg(state, instr.dest, attachUnOpMeta(
          D.interval(-operand.hi, -operand.lo, loc, undefined, operand.isInt !== false)
        ));
      }
    }
    if (operand && operand.kind === D.V.ONE_OF && Array.isArray(operand.values) && operand.values.length > 0 &&
        (op === '+' || op === '-' || op === '~' || op === '!')) {
      if (op === '+' && operand.values.every(x => typeof x === 'number')) {
        return setNumericPlusAlias(state, operand);
      }
      const outVals = [];
      let mayBigIntThrow = false;
      let allBigIntThrow = true;
      for (let i = 0; i < operand.values.length; i++) {
        const v = operand.values[i];
        if (op === '+' && typeof v === 'bigint') {
          mayBigIntThrow = true;
          continue;
        }
        allBigIntThrow = false;
        if (op === '+') outVals.push(+v);
        else if (op === '-') outVals.push(-v);
        else if (op === '~') outVals.push(~v);
        else if (op === '!') outVals.push(!v);
      }
      if (allBigIntThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (mayBigIntThrow) state = markMayThrow(state);
      if (outVals.length > 0) {
        if (preserveTaint && opLabels.size > 0) {
          const allBig = outVals.every(x => typeof x === 'bigint');
          const resType = op === '!' ? 'Boolean' : (allBig ? 'BigInt' : 'Number');
          return D.setReg(state, instr.dest, attachUnOpMeta(D.opaque(opIds, resType, loc, opLabels)));
        }
        const val = outVals.length === 1
          ? D.concrete(outVals[0], undefined, loc)
          : D.oneOf(outVals, undefined, loc);
        return D.setReg(state, instr.dest, attachUnOpMeta(val));
      }
    }
    if (operand && operand.kind === D.V.CONCRETE) {
      const v = operand.value;
      if (op === '+' && typeof v === 'number') {
        return setNumericPlusAlias(state, operand);
      }
      let r;
      switch (op) {
        case '-':      r = -v; break;
        case '+':
          // Unary `+` on a BigInt throws TypeError in JS.
          if (typeof v === 'bigint') {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return D.setReg(state, instr.dest, D.bottom());
          }
          r = +v;
          break;
        case '!':      r = !v; break;
        case '~':      r = ~v; break;
        case 'typeof': r = typeof v; break;
        default:
          return D.setReg(state, instr.dest, attachUnOpMeta(D.top(loc, preserveTaint ? opLabels : D.EMPTY_LABELS, opIds)));
      }
      return D.setReg(state, instr.dest, attachUnOpMeta(D.concrete(r, undefined, loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
    }
    if (op === '!' && operand) {
      const tr = D.truthiness(operand);
      if (tr !== null) {
        return D.setReg(state, instr.dest, attachUnOpMeta(D.concrete(!tr, 'boolean', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
      }
    }
    if (op === 'typeof' && operand) {
      const typeofSingle = (v) => {
        if (!v) return null;
        if (v.kind === D.V.CONCRETE) return D.concrete(typeof v.value, undefined, loc);
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          let acc = null;
          for (let i = 0; i < v.values.length; i++) {
            const t = D.concrete(typeof v.values[i], undefined, loc);
            acc = acc ? D.join(acc, t, ctx.typeDB) : t;
          }
          return acc;
        }
        if (v.kind === D.V.OBJECT) {
          if (v.objId) {
            const oc = D.overlayGetRaw(state.heap, v.objId);
            if (oc && oc.kind === 'Proxy') {
              D.overlayGet(state.heap, v.objId);
              const chain = resolveProxyChain(state, v, null);
              if (chain.targets.length === 0) return D.concrete('object', undefined, loc);
              let acc = null;
              for (let ti = 0; ti < chain.targets.length; ti++) {
                const tv = chain.targets[ti];
                const tVal = typeofSingle(tv);
                acc = acc ? D.join(acc, tVal, ctx.typeDB) : tVal;
              }
              return acc || D.concrete('object', undefined, loc);
            }
          }
          const t = ((v.typeName && v.typeName.startsWith('class:')) || v.objId === 'builtin:Function.prototype') ? 'function' : 'object';
          return D.concrete(t, undefined, loc);
        }
        if (v.kind === D.V.KEY_LIST) return D.concrete('object', undefined, loc);
        if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) {
          return D.concrete('function', undefined, loc);
        }
        if (v.kind === D.V.INTERVAL)    return D.concrete('number', undefined, loc);
        if (v.kind === D.V.STR_PATTERN) return D.concrete('string', undefined, loc);
        if (v.kind === D.V.OPAQUE) {
          if (v.objectOrNull && !v.typeName) return D.concrete('object', undefined, loc);
          const typeofForTypeName = (tn) => {
            if (tn === 'String') return 'string';
            if (tn === 'Boolean') return 'boolean';
            if (tn === 'Number') return 'number';
            if (tn === 'Function') return 'function';
            if (tn === 'Symbol') return 'symbol';
            if (tn === 'BigInt') return 'bigint';
            if (tn === 'null' || tn === 'Null') return 'object';
            if (tn === 'undefined' || tn === 'Undefined') return 'undefined';
            if (ctx.typeDB && dbType(ctx.typeDB, tn)) {
              const td = dbType(ctx.typeDB, tn);
              return (td && (td.call || td.construct || td.prototypeName)) ? 'function' : 'object';
            }
            return null;
          };
          if (v.typeNames && v.typeNames.size > 0) {
            const tns = D.allTypeNames(v);
            let accT = null;
            let allKnown = tns && tns.size > 0;
            if (tns) {
              for (const tn of tns) {
                const ts = typeofForTypeName(tn);
                if (!ts) { allKnown = false; break; }
                const tv = D.concrete(ts, undefined, loc);
                accT = accT ? D.join(accT, tv, ctx.typeDB) : tv;
              }
            }
            if (allKnown && accT) return accT;
          } else if (v.typeName) {
            const ts = typeofForTypeName(v.typeName);
            if (ts) return D.concrete(ts, undefined, loc);
          }
          // ECMA-262 §25.5.1: JSON.parse only produces null, boolean, number,
          // string, plain Object, or Array (`typeof null === 'object'`).
          if (v.jsonDecoded) {
            return D.oneOf(['boolean', 'number', 'string', 'object'], 'string', loc);
          }
          if (v.jsonOrProto) {
            return D.oneOf(['undefined', 'boolean', 'number', 'string', 'function', 'object'], 'string', loc);
          }
          return D.oneOf(['undefined', 'boolean', 'number', 'bigint', 'string', 'symbol', 'function', 'object'], 'string', loc);
        }
        if (v.kind === D.V.TOP) {
          return D.oneOf(['undefined', 'boolean', 'number', 'bigint', 'string', 'symbol', 'function', 'object'], 'string', loc);
        }
        return null;
      };
      const vars = D.disjunctVariants(operand);
      let typeofAcc = null;
      let allResolved = vars.length > 0;
      for (let i = 0; i < vars.length; i++) {
        const tv = typeofSingle(vars[i]);
        if (!tv) { allResolved = false; break; }
        typeofAcc = typeofAcc ? D.join(typeofAcc, tv, ctx.typeDB) : tv;
      }
      if (allResolved && typeofAcc) {
        return D.setReg(state, instr.dest, typeofAcc);
      }
    }
    if ((op === '+' || op === '-' || op === '~') && operand) {
      if (operand.kind === D.V.INTERVAL) {
        if (op === '+') return D.setReg(state, instr.dest, attachUnOpMeta(operand));
        if (op === '-') {
          return D.setReg(state, instr.dest, attachUnOpMeta(
            D.interval(-operand.hi, -operand.lo, loc, preserveTaint ? opLabels : D.EMPTY_LABELS, operand.isInt !== false)
          ));
        }
        return D.setReg(state, instr.dest, attachUnOpMeta(
          D.interval(-2147483648, 2147483647, loc, preserveTaint ? opLabels : D.EMPTY_LABELS, true)
        ));
      }
      if (operand.kind === D.V.ONE_OF && Array.isArray(operand.values) && operand.values.length > 0) {
        const mapped = [];
        let anyThrow = false;
        let allPrim = true;
        for (let i = 0; i < operand.values.length; i++) {
          const pv = operand.values[i];
          if (pv !== null && typeof pv === 'object') { allPrim = false; break; }
          if (typeof pv === 'symbol' || (op === '+' && typeof pv === 'bigint')) {
            anyThrow = true;
            continue;
          }
          const rv = op === '+' ? +pv : (op === '-' ? -pv : ~pv);
          mapped.push(rv);
        }
        if (allPrim) {
          if (mapped.length === 0 && anyThrow) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return D.setReg(state, instr.dest, D.bottom());
          }
          if (anyThrow) state = markMayThrow(state);
          if (mapped.length > 0) {
            let acc = null;
            for (let i = 0; i < mapped.length; i++) {
              const cv = D.concrete(mapped[i], undefined, loc, preserveTaint ? opLabels : D.EMPTY_LABELS);
              acc = acc ? D.join(acc, cv, ctx.typeDB) : cv;
            }
            return D.setReg(state, instr.dest, attachUnOpMeta(acc));
          }
        }
      }
    }
    if (operand && operand.kind === D.V.OPAQUE) {
      if ((op === '+' || op === '-' || op === '~') && operand.typeName === 'Symbol') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (op === '+' && operand.typeName === 'BigInt') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if ((op === '+' || op === '-' || op === '~') && operand.typeName === 'Boolean' &&
          !(operand.typeNames && operand.typeNames.size > 1) && !(preserveTaint && opLabels.size > 0)) {
        const vals = op === '+' ? [0, 1] : (op === '-' ? [-1, -0] : [-2, -1]);
        return D.setReg(state, instr.dest, attachUnOpMeta(D.oneOf(vals, 'number', loc)));
      }
      const chainIds = opIds.slice();
      // Formula preservation: translate '-', '+', '!' to SMT
      // primitives when the operand has a formula. Other unary ops
      // (~ / typeof / void) don't have clean SMT mappings and drop
      // the formula — we announce via unsolvable-math when that
      // matters.
      let resultFormula = null;
      const operandFormula = extractValueFormula(operand);
      if (operandFormula) {
        if (op === '!') {
          if (operandFormula.isBool || operand.typeName === 'Boolean' ||
              operand.typeName === 'String' || operand.typeName === 'Number') {
            resultFormula = SMT.mkNot(operandFormula);
          }
        } else if (op === '-') {
          resultFormula = SMT.mkArith('-', SMT.mkConst(0), operandFormula);
        } else if (op === '+') {
          const sort = SMT._internals.sortOf(operandFormula);
          if (sort === 'Int') resultFormula = operandFormula;
        } else {
          const a = ctx.assumptions.raise(
            REASONS.UNSOLVABLE_MATH,
            'unary `' + op + '` on symbolic value ' +
            'not translated to SMT; formula dropped',
            loc,
            { chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(a.id);
        }
      }
      const resType = (op === '!') ? 'Boolean'
        : (op === 'typeof') ? 'String'
        : (op === '-' || op === '+' || op === '~')
          ? (operand.typeName === 'BigInt' ? 'BigInt' : 'Number')
          : null;
      let v = D.opaque(chainIds, resType, loc, preserveTaint ? opLabels : D.EMPTY_LABELS);
      if (preserveTaint && opSan && v.labels && v.labels.size > 0) {
        v = D.withSanitizedFor(v, opSan);
      }
      const outVal = resultFormula ? D.withFormula(v, resultFormula) : v;
      if (op === '+' && preUnDr) return setNumericPlusAlias(state, outVal);
      return D.setReg(state, instr.dest, outVal);
    }
    if (op === '!') {
      return D.setReg(state, instr.dest,
        attachUnOpMeta(D.opaque(opIds, 'Boolean', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
    }
    if (op === 'typeof') {
      return D.setReg(state, instr.dest,
        attachUnOpMeta(D.opaque(opIds, 'String', loc, D.EMPTY_LABELS)));
    }
    if (op === '+') {
      return D.setReg(state, instr.dest,
        attachUnOpMeta(D.opaque(opIds, 'Number', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
    }
    if (op === '-' || op === '~') {
      const mayBeBigInt = !!(operand && D.disjunctVariants(operand).some(v =>
        !v || v.kind === D.V.TOP ||
        (v.kind === D.V.CONCRETE && typeof v.value === 'bigint') ||
        (v.kind === D.V.ONE_OF && v.typeName === 'bigint') ||
        (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'BigInt'))
      ));
      if (!mayBeBigInt) {
        return D.setReg(state, instr.dest,
          attachUnOpMeta(D.opaque(opIds, 'Number', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
      }
    }
    return D.setReg(state, instr.dest,
      attachUnOpMeta(D.top(loc, preserveTaint ? opLabels : D.EMPTY_LABELS, opIds.length > 0 ? opIds : null)));
  }

  return {
    OBJECT_PROTO_KEYS,
    extractExactOwnObjectKeys,
    forInKeys,
    collectProtoChainKeys,
    inheritedOrHiddenMember,
    evalObjectHasKey,
    serializeUrlSearchParamsValue,
    evalProtoInstanceof,
    coerceObjectToPrimitive,
    materializeCustomIterable,
    applyBinOp,
    applyUnOp,
  };
}

module.exports = { createEvalOps, OBJECT_PROTO_KEYS };
