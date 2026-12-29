// transfer/interproc/recursion-cutoff.js — handles recursive call-stack
// cutoffs inside invokeUserFunction: conservative argument-label taint,
// return-spec shape inference, SCC delegation, and Tarski pass-2+ summary
// replay.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const { REASONS } = require('../../assumptions.js');
const { effectSummaryOf } = require('../effects.js');
const { collectReachableHeapTaintForCutoff } = require('../primitives.js');
const { buildComputedWriteMetaPatch } = require('../props/helpers.js');
const { valueMayBeCallable } = require('../props/json-closure.js');
const {
  delegateSccMember,
  findMutualRecHeadForCutoff,
  resolveEffectiveHeadRf,
} = require('./recursion-helpers.js');
const { materializeRecSummaryVal } = require('./rec-obs-widen.js');
const {
  canParamBeMutatedAtCall,
  collectParamReadPropsAtCall,
  projectArgTaintRootsByReadProps,
} = require('./param-analysis.js');

function handleRecursionCutoff(args) {
  let {
    ctx, state, calleeFn, calleeVariant, thisValue, effArgsForCall, loc,
    argObjIds, existingRecRoot, enclosingSccHead, recMemberKey,
    recursionFrame, markMayThrow, parentExtraAncNeededFns,
  } = args;
  if (ctx.gens.hasRefinements) {
    let hasRp = !!(thisValue && thisValue.refinedProps);
    if (!hasRp && effArgsForCall) {
      for (let ai = 0; ai < effArgsForCall.length; ai++) {
        if (effArgsForCall[ai] && effArgsForCall[ai].refinedProps) { hasRp = true; break; }
      }
    }
    if (hasRp) ctx.epochs.mutCount = (ctx.epochs.mutCount || 0) + 1;
  }
  const a = ctx.assumptions.raise(
    REASONS.UNIMPLEMENTED,
    'recursive call to `' + (calleeFn.name || calleeFn.id) +
      '` with the same argument fingerprint already on the call stack — return value conservatively inherits all argument labels',
    loc
  );
  if (ctx.alloc && ctx.alloc.recCutoffAssumptionIds) ctx.alloc.recCutoffAssumptionIds.add(a.id);
  let _reachedCache = null;
  let _recChainCache = null;
  let _recTaintCache = null;
  const getReached = () => {
    if (_reachedCache) return _reachedCache;
    const taintRoots = [];
    if (thisValue) taintRoots.push(thisValue);
    if (effArgsForCall) {
      for (let ai = 0; ai < effArgsForCall.length; ai++) {
        const av = effArgsForCall[ai];
        if (!av || av.kind === D.V.BOTTOM) continue;
        const readProps = collectParamReadPropsAtCall(ctx, state, calleeFn, calleeVariant, ai, av);
        projectArgTaintRootsByReadProps(state, av, readProps, taintRoots);
      }
    }
    _reachedCache = collectReachableHeapTaintForCutoff(ctx, state, taintRoots);
    return _reachedCache;
  };
  const getRecChain = () => {
    if (!_recChainCache) _recChainCache = [a.id, ...getReached().chainIds];
    return _recChainCache;
  };
  const getRecTaint = () => {
    if (!_recTaintCache) _recTaintCache = D.opaque(getRecChain(), null, loc, getReached().labels);
    return _recTaintCache;
  };
  let retSpec = calleeFn._returnSpec;
  if (retSpec === undefined) {
    retSpec = null;
    if (!calleeFn.isAsync && !calleeFn.isGenerator &&
        calleeFn.cfg && calleeFn.cfg.blocks &&
        Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
      const exitBid = calleeFn.cfg.exit;
      const defsByReg = new Map();
      const defCounts = new Map();
      const restReg = (typeof calleeFn.restParamIndex === 'number' && calleeFn.restParamIndex >= 0)
        ? calleeFn.params[calleeFn.restParamIndex] : null;
      let restMutated = false;
      const restMutOrEscapeBlocks = new Set();
      const restReadSites = [];
      for (const [bid, block] of calleeFn.cfg.blocks) {
        for (let ii = 0; ii < block.instructions.length; ii++) {
          const ins = block.instructions[ii];
          if (ins.dest != null) {
            defsByReg.set(ins.dest, { ins, bid, idx: ii });
            defCounts.set(ins.dest, (defCounts.get(ins.dest) || 0) + 1);
            if (restReg && ins.dest === restReg) restMutated = true;
          }
          if (restReg) {
            if ((ins.op === OP.SET_PROP || ins.op === OP.SET_INDEX ||
                 ins.op === OP.DELETE_PROP || ins.op === OP.DELETE_INDEX) &&
                ins.object === restReg) {
              restMutated = true;
            } else if (ins.op === OP.CALL || ins.op === OP.NEW || ins.op === OP.CONSTRUCT ||
                       ins.op === OP.SET_GLOBAL || ins.op === OP.STORE_CELL) {
              const args = ins.args;
              if (ins.callee === restReg || ins.thisArg === restReg || ins.value === restReg ||
                  (Array.isArray(args) && args.indexOf(restReg) !== -1)) {
                restMutOrEscapeBlocks.add(bid);
                restReadSites.push({ bid, idx: ii, isEscape: true });
              }
            }
          }
        }
      }
      const evalConstPrim = (startReg) => {
        const unOps = [];
        const seenR = new Set();
        let cur = startReg;
        let base = null;
        let foundBase = false;
        while (cur != null && !seenR.has(cur)) {
          seenR.add(cur);
          if ((defCounts.get(cur) || 0) !== 1) return { ok: false };
          const d = defsByReg.get(cur);
          if (!d) return { ok: false };
          const ins = d.ins;
          if (ins.op === OP.CONST) {
            const v = ins.value;
            if (v === null || (typeof v !== 'object' && typeof v !== 'function')) {
              base = v;
              foundBase = true;
              break;
            }
            return { ok: false };
          }
          if (ins.op === OP.COPY && ins.src != null) { cur = ins.src; continue; }
          if (ins.op === OP.UN_OP && ins.operand != null &&
              (ins.operator === '!' || ins.operator === 'void' ||
               ins.operator === '-' || ins.operator === '+' || ins.operator === '~')) {
            unOps.push(ins.operator);
            cur = ins.operand;
            continue;
          }
          return { ok: false };
        }
        if (!foundBase) return { ok: false };
        let outV = base;
        for (let ui = unOps.length - 1; ui >= 0; ui--) {
          const op = unOps[ui];
          if (op === '!') outV = !outV;
          else if (op === 'void') outV = undefined;
          else if (op === '-') outV = -outV;
          else if (op === '+') outV = +outV;
          else if (op === '~') outV = ~outV;
        }
        return { ok: true, value: outV };
      };
      let _predsOf = null;
      const getPredsOf = () => {
        if (_predsOf) return _predsOf;
        _predsOf = new Map();
        for (const [bid, blk] of calleeFn.cfg.blocks) {
          const t = blk.terminator;
          if (!t) continue;
          const addE = (to) => {
            if (to == null) return;
            let arr = _predsOf.get(to);
            if (!arr) { arr = []; _predsOf.set(to, arr); }
            arr.push(bid);
          };
          if (t.op === OP.JUMP) addE(t.target);
          else if (t.op === OP.BRANCH) { addE(t.trueTarget); addE(t.falseTarget); }
          else if (t.op === OP.SWITCH) {
            for (let ci = 0; ci < (t.cases || []).length; ci++) addE(t.cases[ci].target);
            addE(t.defaultTarget);
          }
        }
        return _predsOf;
      };
      const unwrapCopies = (startReg) => {
        let r = startReg;
        const seen = new Set();
        while (r != null && !seen.has(r)) {
          seen.add(r);
          const d = defsByReg.get(r);
          if (d && (defCounts.get(r) || 0) === 1 && d.ins.op === OP.COPY && d.ins.src != null) {
            r = d.ins.src;
            continue;
          }
          break;
        }
        return r;
      };
      const matchDefaultParamPhi = (phiDef) => {
        if (!phiDef || phiDef.ins.op !== OP.PHI) return -1;
        const inc = phiDef.ins.incoming;
        if (!Array.isArray(inc) || inc.length !== 2) return -1;
        const predsOf = getPredsOf();
        const phiPreds = predsOf.get(phiDef.bid);
        if (!phiPreds || phiPreds.length !== 2) return -1;
        const entryBid = calleeFn.cfg.entry;
        for (let di = 0; di < 2; di++) {
          const directInc = inc[di];
          const defInc = inc[1 - di];
          if (!directInc || !defInc || directInc.pred == null || defInc.pred == null) continue;
          if ((phiPreds[0] !== directInc.pred || phiPreds[1] !== defInc.pred) &&
              (phiPreds[0] !== defInc.pred || phiPreds[1] !== directInc.pred)) continue;
          const pReg = unwrapCopies(directInc.value);
          const pIdx = calleeFn.params.indexOf(pReg);
          if (pIdx < 0 || pIdx === calleeFn.restParamIndex || (defCounts.get(pReg) || 0) !== 0) continue;
          const directBlk = calleeFn.cfg.blocks.get(directInc.pred);
          if (!directBlk || !directBlk.terminator || directBlk.terminator.op !== OP.BRANCH) continue;
          const condReg = directBlk.terminator.cond;
          const condDef = defsByReg.get(condReg);
          if (!condDef || (defCounts.get(condReg) || 0) !== 1 || condDef.ins.op !== OP.BIN_OP) continue;
          const bop = condDef.ins.operator;
          if (bop !== '===' && bop !== '!==') continue;
          const lReg = unwrapCopies(condDef.ins.left);
          const rReg = unwrapCopies(condDef.ins.right);
          let undefReg = null;
          if (lReg === pReg) undefReg = condDef.ins.right;
          else if (rReg === pReg) undefReg = condDef.ins.left;
          else continue;
          const uc = evalConstPrim(undefReg);
          if (!uc.ok || uc.value !== undefined) continue;
          const nonUndefTarget = bop === '===' ? directBlk.terminator.falseTarget : directBlk.terminator.trueTarget;
          const undefTarget = bop === '===' ? directBlk.terminator.trueTarget : directBlk.terminator.falseTarget;
          if (nonUndefTarget !== phiDef.bid || undefTarget == null || undefTarget === phiDef.bid) continue;
          const uPreds = predsOf.get(undefTarget);
          if (!uPreds || uPreds.length !== 1 || uPreds[0] !== directInc.pred) continue;
          // Verify `defInc.pred` is strictly dominated by `undefTarget` (cannot
          // be reached from function entry or any block outside `undefTarget`).
          let domOk = true;
          if (defInc.pred !== undefTarget) {
            const seenB = new Set([undefTarget, phiDef.bid]);
            const q = [defInc.pred];
            for (let qi = 0; qi < q.length; qi++) {
              const curB = q[qi];
              if (seenB.has(curB)) continue;
              seenB.add(curB);
              if (curB === entryBid) { domOk = false; break; }
              const ps = predsOf.get(curB);
              if (!ps || ps.length === 0) { domOk = false; break; }
              for (let pi = 0; pi < ps.length; pi++) q.push(ps[pi]);
            }
          }
          if (domOk) return pIdx;
        }
        return -1;
      };
      const restCleanBefore = (targetBid, targetIdx) => {
        if (!restReg || restMutated) return false;
        if (restMutOrEscapeBlocks.size === 0) return true;
        for (let ri = 0; ri < restReadSites.length; ri++) {
          const rs = restReadSites[ri];
          if (rs.bid === targetBid && rs.idx < targetIdx) return false;
        }
        // BFS backwards from predecessors of targetBid to verify no escape
        // block can reach targetBid before targetIdx.
        const predsOf = getPredsOf();
        const seen = new Set([targetBid]);
        const queue = (predsOf.get(targetBid) || []).slice();
        for (let qi = 0; qi < queue.length; qi++) {
          const pb = queue[qi];
          if (seen.has(pb)) continue;
          seen.add(pb);
          if (restMutOrEscapeBlocks.has(pb)) return false;
          const pps = predsOf.get(pb);
          if (pps) {
            for (let pi = 0; pi < pps.length; pi++) queue.push(pps[pi]);
          }
        }
        return true;
      };
      const items = [];
      const seenKeys = new Set();
      let hasReturn = false;
      let ok = true;
      for (const [bid, block] of calleeFn.cfg.blocks) {
        if (bid === exitBid) continue;
        const term = block.terminator;
        if (!term) continue;
        if (term.op === OP.RETURN) {
          hasReturn = true;
          if (term.value == null) {
            const k = 'c:undefined:undefined';
            if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'const', value: undefined }); }
            continue;
          }
          let cur = term.value;
          const seenCopy = new Set();
          while (cur != null && !seenCopy.has(cur)) {
            seenCopy.add(cur);
            const d = defsByReg.get(cur);
            if (!d || (defCounts.get(cur) || 0) !== 1) break;
            if (d.ins.op === OP.COPY && d.ins.src != null) {
              cur = d.ins.src;
              continue;
            }
            if (d.ins.op === OP.PHI && Array.isArray(d.ins.incoming) && d.ins.incoming.length > 0) {
              // Unwrap loop-invariant PHIs whose every incoming edge is either
              // a self-cycle back to `cur` (directly or via COPY/self-PHI) or
              // the same single value `uniq`.
              let uniq = null;
              let okPhi = true;
              for (let pi = 0; pi < d.ins.incoming.length; pi++) {
                let iv = d.ins.incoming[pi] && d.ins.incoming[pi].value;
                if (iv == null) { okPhi = false; break; }
                iv = unwrapCopies(iv);
                if (iv === cur) continue;
                const ivd = defsByReg.get(iv);
                if (ivd && (defCounts.get(iv) || 0) === 1 && ivd.ins.op === OP.PHI &&
                    Array.isArray(ivd.ins.incoming) && ivd.ins.incoming.length > 0) {
                  let allSelfOrCur = true;
                  for (let ji = 0; ji < ivd.ins.incoming.length; ji++) {
                    const jv = unwrapCopies(ivd.ins.incoming[ji] && ivd.ins.incoming[ji].value);
                    if (jv !== iv && jv !== cur) { allSelfOrCur = false; break; }
                  }
                  if (allSelfOrCur) continue;
                }
                if (uniq === null) uniq = iv;
                else if (uniq !== iv) { okPhi = false; break; }
              }
              if (okPhi && uniq !== null) {
                cur = uniq;
                continue;
              }
            }
            break;
          }
          const pIdx = calleeFn.params.indexOf(cur);
          if (pIdx >= 0 && pIdx !== calleeFn.restParamIndex && (defCounts.get(cur) || 0) === 0) {
            const k = 'p:' + pIdx;
            if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'param', index: pIdx }); }
            continue;
          }
          const d = defsByReg.get(cur);
          if (d && (defCounts.get(cur) || 0) === 1 && d.ins.op === OP.PHI) {
            const defParamIdx = matchDefaultParamPhi(d);
            if (defParamIdx >= 0) {
              const k = 'pnu:' + defParamIdx;
              if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'paramNonUndef', index: defParamIdx }); }
              continue;
            }
          }
          const cp = evalConstPrim(cur);
          if (cp.ok) {
            const k = 'c:' + typeof cp.value + ':' + String(cp.value);
            if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'const', value: cp.value }); }
            continue;
          }
          if (restReg && d && (defCounts.get(cur) || 0) === 1 &&
              d.ins.op === OP.GET_INDEX && d.ins.object === restReg) {
            const kc = evalConstPrim(d.ins.key);
            if (kc.ok && typeof kc.value === 'number' && Number.isInteger(kc.value) && kc.value >= 0 &&
                restCleanBefore(d.bid, d.idx)) {
              const fullIdx = calleeFn.restParamIndex + kc.value;
              const k = 'p:' + fullIdx;
              if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'param', index: fullIdx }); }
              continue;
            }
          }
          ok = false;
          break;
        } else if ((term.op === OP.JUMP && term.target === exitBid) ||
                   (term.op === OP.BRANCH && (term.trueTarget === exitBid || term.falseTarget === exitBid))) {
          hasReturn = true;
          const k = 'c:undefined:undefined';
          if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'const', value: undefined }); }
        }
      }
      if (ok && hasReturn && items.length > 0 &&
          (items.some(it => it.kind === 'param' || it.kind === 'paramNonUndef') ||
           items.every(it => it.kind === 'const' && it.value === undefined))) {
        retSpec = items;
      }
    }
    calleeFn._returnSpec = retSpec;
  }
  const rootRecFrame = existingRecRoot;
  let rf = null;
  let cutoffSummary = null;
  if (enclosingSccHead) {
    rf = resolveEffectiveHeadRf(enclosingSccHead);
    cutoffSummary = (rf && rf.sccSummaries) ? (rf.sccSummaries.get(recMemberKey) || null) : null;
  } else if (rootRecFrame && rootRecFrame.recFixpoint) {
    const mutualHead = findMutualRecHeadForCutoff(state.callStack, rootRecFrame);
    if (mutualHead && mutualHead !== rootRecFrame.recFixpoint) {
      const rootMKey = rootRecFrame.argBoolKey
        ? (rootRecFrame.funcId + '|' + (rootRecFrame.argFnKey || '') + '|b:' + rootRecFrame.argBoolKey)
        : (rootRecFrame.funcId + '|' + (rootRecFrame.argFnKey || ''));
      rf = delegateSccMember(mutualHead, rootRecFrame.recFixpoint, rootMKey, ctx.typeDB);
      cutoffSummary = (rf && rf.sccSummaries) ? (rf.sccSummaries.get(rootMKey) || null) : null;
    } else {
      rf = resolveEffectiveHeadRf(rootRecFrame.recFixpoint);
      if (rf && rf !== rootRecFrame.recFixpoint) {
        const dmk = rootRecFrame.recFixpoint.delegatedMemberKey || '';
        cutoffSummary = (rf.sccSummaries && rf.sccSummaries.get(dmk)) || null;
      } else {
        cutoffSummary = rf ? rf.summary : null;
      }
    }
  }
  if (rf) {
    rf.cutoffHit = true;
    rf.cutoffCount++;
    if (rf.pass >= 2 && rf.passCutoffSubsumeOk) {
      const hf = rf.headFrame;
      const isDirectHeadCutoff = !!(hf && !enclosingSccHead && rootRecFrame === hf &&
        cutoffSummary === rf.summary);
      let subOk = isDirectHeadCutoff;
      const headHeap = isDirectHeadCutoff && hf.rootHeap ? D.overlayWithoutReadLog(hf.rootHeap) : null;
      const cutHeap = state && state.heap ? D.overlayWithoutReadLog(state.heap) : null;
      const valSubsumed = (cutV, headV) => {
        if (cutV === headV) return true;
        if (!cutV || cutV.kind === D.V.BOTTOM) return true;
        if (!headV || headV.kind === D.V.BOTTOM) return false;
        if (!D.leq(cutV, headV, ctx.typeDB, null, true)) return false;
        const cVars = D.disjunctVariants(cutV);
        for (let vi = 0; vi < cVars.length; vi++) {
          const cv = cVars[vi];
          if (!cv || cv.kind !== D.V.OBJECT || !cv.objId) continue;
          const cc = cutHeap ? D.overlayGetRaw(cutHeap, cv.objId) : undefined;
          const hc = headHeap ? D.overlayGetRaw(headHeap, cv.objId) : undefined;
          if (cc !== hc && !D.cellsEquivalentForCache(cc, hc)) return false;
        }
        return true;
      };
      if (subOk && hf.usesThis && !valSubsumed(thisValue, hf.thisVal)) {
        subOk = false;
      }
      if (subOk && (hf.capVals || (recursionFrame && recursionFrame.capVals))) {
        const hCaps = hf.capVals || [];
        const cCaps = (recursionFrame && recursionFrame.capVals) || [];
        if (hCaps.length !== cCaps.length) {
          subOk = false;
        } else {
          for (let ci = 0; ci < hCaps.length; ci++) {
            if (!valSubsumed(cCaps[ci], hCaps[ci])) { subOk = false; break; }
          }
        }
      }
      if (subOk) {
        const hArgs = hf.argVals || [];
        const cArgs = effArgsForCall || [];
        const maxLen = Math.max(hArgs.length, cArgs.length);
        for (let ai = 0; ai < maxLen; ai++) {
          const cv = ai < cArgs.length ? cArgs[ai] : D.concrete(undefined, undefined, loc);
          const hv = ai < hArgs.length ? hArgs[ai] : D.concrete(undefined, undefined, loc);
          if (!valSubsumed(cv, hv)) { subOk = false; break; }
        }
      }
      if (!subOk) {
        rf.passCutoffSubsumeOk = false;
      } else if (headHeap && cutHeap && headHeap !== cutHeap) {
        const dk = D.overlaysDelta(headHeap, cutHeap).keys;
        if (dk && dk.size > 0) {
          if (!rf.passCutoffMutatedKeys) rf.passCutoffMutatedKeys = new Set();
          for (const k of dk) {
            if (D.overlayGetRaw(headHeap, k) !== D.overlayGetRaw(cutHeap, k)) {
              rf.passCutoffMutatedKeys.add(k);
            }
          }
        }
      }
    }
  }
  const isDefinitelyNotUndefinedVal = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(v);
    let sawNonBot = false;
    const isNonUndefTn = (tn) => !!tn && (
      tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
      tn === 'BigInt' || tn === 'Symbol' || tn === 'Function' ||
      tn.startsWith('Global') || D.isTruthyOpaqueType(tn)
    );
    for (let i = 0; i < vs.length; i++) {
      const u = vs[i];
      if (!u || u.kind === D.V.BOTTOM) continue;
      sawNonBot = true;
      if (u.kind === D.V.CONCRETE) {
        if (u.value === undefined) return false;
        continue;
      }
      if (u.kind === D.V.ONE_OF) {
        if (!Array.isArray(u.values) || u.values.length === 0) return false;
        for (let j = 0; j < u.values.length; j++) {
          if (u.values[j] === undefined) return false;
        }
        continue;
      }
      if (u.kind === D.V.OBJECT || u.kind === D.V.CLOSURE || u.kind === D.V.BOUND_METHOD ||
          u.kind === D.V.KEY_LIST || u.kind === D.V.INTERVAL || u.kind === D.V.STR_PATTERN) {
        continue;
      }
      if (u.kind === D.V.OPAQUE) {
        if (u.boundCall || u.strPattern || D.truthiness(u) === true) continue;
        if (u.typeNames && u.typeNames.size > 0) {
          let allOk = true;
          for (const tn of u.typeNames) { if (!isNonUndefTn(tn)) { allOk = false; break; } }
          if (allOk) continue;
        } else if (isNonUndefTn(u.typeName)) {
          continue;
        }
        return false;
      }
      return false;
    }
    return sawNonBot;
  };
  let hasRetSpec = !!(retSpec && retSpec.length > 0);
  if (hasRetSpec) {
    for (let ri = 0; ri < retSpec.length; ri++) {
      const it = retSpec[ri];
      if (it.kind === 'paramNonUndef') {
        const av = (effArgsForCall && it.index < effArgsForCall.length)
          ? effArgsForCall[it.index] : null;
        if (!isDefinitelyNotUndefinedVal(av)) { hasRetSpec = false; break; }
      }
    }
  }
  const recEff = effectSummaryOf(ctx, calleeFn);
  const mayMutateArgObj = !!(recEff && recEff.mutatesHeap && argObjIds.size > 0);
  // Soundness check for Tarski pass-1/pass-2+ substitution: replacing a cut-off
  // recursive call `f(cutArgs)` with `⊥` (Pass 1) and then `cutoffSummary.ret`
  // (Pass 2+, computed from walked frames of `f`) is only sound when every
  // non-empty object argument passed to the cut-off call has its structural
  // shape (own keys, dynamic `computedWrite`/`any`/`opaqueSource`, and nested
  // object/closure fields) covered by at least one walked ancestor frame of `f`
  // on `state.callStack`. When a cut-off call passes an object with unvisited
  // fields or dynamic maps (e.g. a cloned child summary cell `c2.d` containing
  // `{ y: [..., { z: taint }] }` cut off beneath `c2 = { a, b, d }`), `f`'s
  // walked frames never read those fields, so returning a closed Tarski object
  // drops `.y` to `undefined`; fall back directly to sound `recTaint`.
  let hasUncoveredCutInput = false;
  if (rf && !rf.topFallback && (!hasRetSpec || mayMutateArgObj) && rf.headFrame && rf.headFrame.rootHeap &&
      state && state.heap && Array.isArray(state.callStack)) {
    const headHeapRaw = D.overlayWithoutReadLog(rf.headFrame.rootHeap);
    const sameFnAncs = [];
    for (let si = 0; si < state.callStack.length; si++) {
      const af = state.callStack[si];
      if (af && af.funcId === calleeFn.id) sameFnAncs.push(af);
    }
    const isEmptyInputCell = (c) => {
      if (!c) return true;
      if (c.meta && (c.meta.computedWrite || c.meta.any || c.meta.opaqueSource)) return false;
      if (c.getters && Object.keys(c.getters).length > 0) return false;
      if (c.setters && Object.keys(c.setters).length > 0) return false;
      if (c.fields) {
        const isArr = c.kind === 'Array' || c.kind === 'TypedArray' || c.kind === 'Arguments';
        for (const k in c.fields) {
          if (isArr && k === 'length') continue;
          return false;
        }
      }
      return true;
    };
    const hasNonPrimVariant = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      for (let i = 0; i < vs.length; i++) {
        const x = vs[i];
        if (!x) continue;
        if (x.kind === D.V.OBJECT || x.kind === D.V.CLOSURE || x.kind === D.V.BOUND_METHOD ||
            x.kind === D.V.OPAQUE || x.kind === D.V.TOP) return true;
      }
      return false;
    };
    const cellStructCoveredBy = (cc, ac) => {
      if (!ac) return false;
      if (cc === ac) return true;
      const acMeta = ac.meta || null;
      const acHasDyn = !!(acMeta && (acMeta.computedWrite || acMeta.any || acMeta.opaqueSource));
      const ccMeta = cc.meta || null;
      if (ccMeta) {
        if (ccMeta.opaqueSource && !(acMeta && acMeta.opaqueSource)) return false;
        if (ccMeta.computedWrite && !acHasDyn) return false;
        if (ccMeta.any && !(acMeta && (acMeta.any || acMeta.computedWrite || acMeta.opaqueSource))) return false;
      }
      if (cc.fields && !acHasDyn) {
        const isArr = cc.kind === 'Array' || cc.kind === 'TypedArray' || cc.kind === 'Arguments';
        for (const fk in cc.fields) {
          if (isArr && fk === 'length') continue;
          const cv = cc.fields[fk];
          if (!cv || cv.kind === D.V.BOTTOM) continue;
          if (!ac.fields || !Object.prototype.hasOwnProperty.call(ac.fields, fk)) return false;
          if (hasNonPrimVariant(cv) && !hasNonPrimVariant(ac.fields[fk])) return false;
        }
      }
      return true;
    };
    let usedInnerAncCoverage = false;
    const isSlotObjCovered = (slotIdx, cc) => {
      for (let ai = 0; ai < sameFnAncs.length; ai++) {
        const af = sameFnAncs[ai];
        const av = slotIdx === -1 ? (af.usesThis ? af.thisVal : null)
          : (af.argVals && slotIdx < af.argVals.length ? af.argVals[slotIdx] : null);
        if (!av || av.kind === D.V.BOTTOM) continue;
        const afHeap = af.rootHeap ? D.overlayWithoutReadLog(af.rootHeap) : headHeapRaw;
        const avs = D.disjunctVariants(av);
        for (let vi = 0; vi < avs.length; vi++) {
          const avv = avs[vi];
          if (!avv) continue;
          if (avv.kind === D.V.OPAQUE || avv.kind === D.V.TOP) {
            if (ai > 0) usedInnerAncCoverage = true;
            return true;
          }
          if (avv.kind === D.V.OBJECT && avv.objId) {
            const ac = afHeap ? D.overlayGetRaw(afHeap, avv.objId) : null;
            if (cellStructCoveredBy(cc, ac)) {
              if (ai > 0) usedInnerAncCoverage = true;
              return true;
            }
          }
        }
      }
      return false;
    };
    const checkCutSlot = (slotIdx, val) => {
      if (!val || val.kind === D.V.BOTTOM) return;
      const vs = D.disjunctVariants(val);
      for (let vi = 0; vi < vs.length; vi++) {
        const vv = vs[vi];
        if (!vv || vv.kind !== D.V.OBJECT || !vv.objId) continue;
        if (typeof vv.objId === 'string' && (vv.objId.startsWith('builtin:') || vv.objId.startsWith('dom:'))) continue;
        // Inspect the cell's pre-existing state in `headHeapRaw` so objects
        // allocated or mutated by `rf` itself (e.g. `clone = {}` accumulators
        // in `jQuery.extend`) are not mistaken for unvisited external inputs.
        const cc = D.overlayGetRaw(headHeapRaw, vv.objId);
        if (isEmptyInputCell(cc)) continue;
        if (!isSlotObjCovered(slotIdx, cc)) {
          hasUncoveredCutInput = true;
          return;
        }
      }
    };
    if (thisValue && sameFnAncs.some(af => af.usesThis)) checkCutSlot(-1, thisValue);
    if (!hasUncoveredCutInput && effArgsForCall) {
      for (let ai = 0; ai < effArgsForCall.length && !hasUncoveredCutInput; ai++) {
        checkCutSlot(ai, effArgsForCall[ai]);
      }
    }
    if (parentExtraAncNeededFns && (hasUncoveredCutInput || usedInnerAncCoverage)) {
      parentExtraAncNeededFns.add(calleeFn.id);
    }
  }
  const cutoffNeedsUnderApprox = !!(rf && !rf.topFallback && !hasUncoveredCutInput && (rf.pass === 1 || !cutoffSummary));
  let recRet;
  if (hasRetSpec) {
    const retParts = [];
    for (let ri = 0; ri < retSpec.length; ri++) {
      const it = retSpec[ri];
      if (it.kind === 'param' || it.kind === 'paramNonUndef') {
        const av = (effArgsForCall && it.index < effArgsForCall.length)
          ? effArgsForCall[it.index]
          : D.concrete(undefined, undefined, loc);
        if (av && av.kind !== D.V.BOTTOM) retParts.push(av);
      } else {
        retParts.push(D.concrete(it.value, it.value === null ? 'null' : typeof it.value, loc));
      }
    }
    recRet = retParts.length > 0 ? D.joinMany(retParts, ctx.typeDB) : getRecTaint();
  } else if (cutoffNeedsUnderApprox) {
    rf.cutoffUsedRet = true;
    recRet = D.bottom();
  } else if (rf && !rf.topFallback && !hasUncoveredCutInput && rf.pass >= 2 && cutoffSummary) {
    if (cutoffSummary.ret && cutoffSummary.ret.kind !== D.V.BOTTOM) {
      const mat = materializeRecSummaryVal(state, cutoffSummary.ret, cutoffSummary.cells, getRecChain(), getReached().labels);
      state = mat.state;
      recRet = mat.value;
    } else if (!cutoffSummary.hadNormalReturn) {
      recRet = D.bottom();
    } else {
      recRet = getRecTaint();
    }
  } else {
    recRet = getRecTaint();
  }
  // Soundly over-approximate mutations to freshly allocated empty Array/Object
  // output accumulators passed into a truncated recursive call (e.g.
  // recursive-descent parsers `blockTokens(src, [])` pushing into `outArr`,
  // or deep-clone/extend helpers `extend({}, src)`).
  if (mayMutateArgObj) {
    const applyEmptyAccWrite = (oid, writeVal, writeKeyVal, protoMut, symMut, callableKeyVal) => {
      if (typeof oid === 'string' && oid.startsWith('builtin:')) return false;
      const c = D.overlayGet(state.heap, oid);
      if (!c || c.frozen) return false;
      const applyProtoDelta = (cellIn) => {
        if (!protoMut) return cellIn;
        const pSet = new Set(D.cellProtos(cellIn));
        if (pSet.size === 0 && !cellIn.nullProto) {
          pSet.add(cellIn.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
        }
        for (const pid of protoMut.protoIds) pSet.add(pid);
        const nextObj = Object.assign({}, cellIn);
        const nextUnknown = !!(cellIn.protoUnknown || protoMut.protoUnknown);
        D.applyProtoSet(nextObj, pSet, nextUnknown);
        const unbounded = !!(
          (cellIn.protoUnknown && !D.cellMeta(cellIn, 'protoOpaque')) ||
          protoMut.protoUnbounded ||
          (protoMut.protoUnknown && !(protoMut.protoOpaque && protoMut.protoOpaque.kind !== D.V.BOTTOM))
        );
        if (unbounded && nextObj.meta && Object.prototype.hasOwnProperty.call(nextObj.meta, 'protoOpaque')) {
          const nm = Object.assign(Object.create(null), nextObj.meta);
          delete nm.protoOpaque;
          if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
          else delete nextObj.meta;
        }
        let resC = Object.freeze(nextObj);
        if (!unbounded && protoMut.protoOpaque && protoMut.protoOpaque.kind !== D.V.BOTTOM) {
          const prevPO = D.cellMeta(resC, 'protoOpaque');
          const nextPO = prevPO ? D.join(prevPO, protoMut.protoOpaque, ctx.typeDB) : protoMut.protoOpaque;
          resC = D.cellWithMeta(resC, 'protoOpaque', nextPO);
        }
        return resC;
      };
      const applySymDelta = (cellIn) => {
        if (!symMut) return cellIn;
        let resC = cellIn;
        if (symMut.syms && symMut.syms.size > 0) {
          for (const [sk, sv] of symMut.syms) {
            if (!sv || sv.kind === D.V.BOTTOM) continue;
            const prevSv = resC.symbols && Object.prototype.hasOwnProperty.call(resC.symbols, sk)
              ? resC.symbols[sk] : undefined;
            const nextSv = prevSv ? D.join(prevSv, sv, ctx.typeDB) : sv;
            resC = D.cellWithMap(resC, 'symbols', sk, nextSv);
          }
        }
        if (symMut.anySymbol && symMut.anySymbol.kind !== D.V.BOTTOM) {
          const prevAs = D.cellMeta(resC, 'anySymbol');
          resC = D.cellWithMeta(resC, 'anySymbol', prevAs ? D.join(prevAs, symMut.anySymbol, ctx.typeDB) : symMut.anySymbol);
        }
        return resC;
      };
      if (c.kind === 'Array') {
        const lv = c.fields && c.fields.length;
        if (!(lv && lv.kind === D.V.CONCRETE && lv.value === 0)) return false;
        if (!writeVal && !protoMut && !symMut) return true;
        let nc = c;
        if (writeVal) {
          const prevAny = D.cellMeta(nc, 'any');
          const nextAny = prevAny ? D.join(prevAny, writeVal, ctx.typeDB) : writeVal;
          nc = D.cellWithMeta(nc, 'any', nextAny);
          nc = D.cellWithMeta(nc, 'widened', D.concrete(true, 'boolean', loc));
          nc = D.cellWithMap(nc, 'fields', 'length', D.interval(0, Infinity, loc, undefined, true));
          const keyMayBeNonIdx = !writeKeyVal || !D.disjunctVariants(writeKeyVal).every(kv => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.INTERVAL) return true;
            if (kv.kind === D.V.CONCRETE) return typeof kv.value === 'number' || (typeof kv.value === 'string' && /^(?:0|[1-9]\d*)$/.test(kv.value) && Number(kv.value) < 4294967295);
            if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) return kv.values.every(x => typeof x === 'number' || (typeof x === 'string' && /^(?:0|[1-9]\d*)$/.test(x) && Number(x) < 4294967295));
            if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
            if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
                !(kv.typeNames && kv.typeNames.size > 1) && kv.sanitizedFor && kv.sanitizedFor.has('arr-idx')) return true;
            return false;
          });
          if (keyMayBeNonIdx) {
            const keyMeta = D.coercePropertyKeyForMeta(writeKeyVal, loc, ctx.typeDB);
            const ckMeta = (callableKeyVal && callableKeyVal.kind !== D.V.BOTTOM)
              ? D.coercePropertyKeyForMeta(callableKeyVal, loc, ctx.typeDB) : undefined;
            const cwPatch = buildComputedWriteMetaPatch(nc, writeVal, keyMeta, loc, ctx.typeDB, ctx, valueMayBeCallable(state, writeVal), ckMeta);
            nc = D.cellPatchMaps(nc, { meta: cwPatch });
          }
        }
        nc = applySymDelta(applyProtoDelta(nc));
        state = D.withHeap(state, D.overlaySet(state.heap, oid, nc));
        return true;
      }
      if ((c.kind === 'Object' || c.kind === 'object') &&
          c.fields && Object.keys(c.fields).length === 0 &&
          !D.cellMeta(c, 'computedWrite')) {
        if (!writeVal && !protoMut && !symMut) return true;
        let nc = c;
        if (writeVal) {
          const keyMeta = (writeKeyVal && writeKeyVal.kind !== D.V.BOTTOM)
            ? D.coercePropertyKeyForMeta(writeKeyVal, loc, ctx.typeDB) : null;
          const ckMeta = (callableKeyVal && callableKeyVal.kind !== D.V.BOTTOM)
            ? D.coercePropertyKeyForMeta(callableKeyVal, loc, ctx.typeDB) : undefined;
          const cwPatch = buildComputedWriteMetaPatch(nc, writeVal, keyMeta, loc, ctx.typeDB, ctx, valueMayBeCallable(state, writeVal), ckMeta);
          nc = D.cellPatchMaps(nc, { meta: cwPatch });
        }
        nc = applySymDelta(applyProtoDelta(nc));
        state = D.withHeap(state, D.overlaySet(state.heap, oid, nc));
        return true;
      }
      return false;
    };
    const forEachMutableArgOid = (cb) => {
      const seenMutable = new Set();
      const visit = (pi, argVal) => {
        if (!argVal || argVal.kind === D.V.BOTTOM) return;
        if (pi >= 0 && !canParamBeMutatedAtCall(ctx, state, calleeFn, calleeVariant, pi, effArgsForCall)) return;
        const variants = D.disjunctVariants(argVal);
        for (let vi = 0; vi < variants.length; vi++) {
          const vv = variants[vi];
          if (!vv || vv.kind !== D.V.OBJECT || !vv.objId || seenMutable.has(vv.objId)) continue;
          const oid = vv.objId;
          if (typeof oid === 'string' && oid.startsWith('builtin:')) continue;
          seenMutable.add(oid);
          if (cb(pi, oid) === false) return;
        }
      };
      if (thisValue) visit(-1, thisValue);
      if (effArgsForCall) {
        for (let ai = 0; ai < effArgsForCall.length; ai++) visit(ai, effArgsForCall[ai]);
      }
    };
    if (cutoffNeedsUnderApprox) {
      forEachMutableArgOid((pi, oid) => {
        if (applyEmptyAccWrite(oid, null, null, null, null, undefined)) { rf.cutoffUsedArgObj = true; return false; }
      });
    } else if (rf && !rf.topFallback && !hasUncoveredCutInput && rf.pass >= 2 && cutoffSummary) {
      forEachMutableArgOid((pi, oid) => {
        const c = D.overlayGet(state.heap, oid);
        if (!c || c.frozen) return;
        const isEmptyArr = c.kind === 'Array' && c.fields && c.fields.length &&
          c.fields.length.kind === D.V.CONCRETE && c.fields.length.value === 0;
        const isEmptyObj = (c.kind === 'Object' || c.kind === 'object') &&
          c.fields && Object.keys(c.fields).length === 0 &&
          !D.cellMeta(c, 'computedWrite');
        if (!isEmptyArr && !isEmptyObj) return;
        const seenKinds = cutoffSummary.seenArgKinds && cutoffSummary.seenArgKinds.get(pi);
        const normKind = c.kind === 'object' ? 'Object' : c.kind;
        const pm = cutoffSummary.argProtoMutated ? cutoffSummary.argProtoMutated.get(pi) : null;
        let matPm = pm;
        if (pm && !pm.protoUnbounded && pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM) {
          const matPO = materializeRecSummaryVal(state, pm.protoOpaque, cutoffSummary.cells, getRecChain(), getReached().labels);
          state = matPO.state;
          matPm = { protoIds: pm.protoIds, protoUnknown: pm.protoUnknown, protoUnbounded: false, protoOpaque: matPO.value };
        }
        const sm = cutoffSummary.argSymMutated ? cutoffSummary.argSymMutated.get(pi) : null;
        let matSm = null;
        if (sm && ((sm.syms && sm.syms.size > 0) || (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM))) {
          const matSyms = new Map();
          if (sm.syms) {
            for (const [sk, sv] of sm.syms) {
              if (!sv || sv.kind === D.V.BOTTOM) continue;
              const ms = materializeRecSummaryVal(state, sv, cutoffSummary.cells, getRecChain(), getReached().labels);
              state = ms.state;
              matSyms.set(sk, ms.value);
            }
          }
          let matAnySym = null;
          if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
            const ma = materializeRecSummaryVal(state, sm.anySymbol, cutoffSummary.cells, getRecChain(), getReached().labels);
            state = ma.state;
            matAnySym = ma.value;
          }
          matSm = { syms: matSyms, anySymbol: matAnySym };
        }
        if (!seenKinds || !seenKinds.has(normKind)) {
          applyEmptyAccWrite(oid, getRecTaint(), null, matPm, matSm, undefined);
        } else if ((cutoffSummary.argWrites && cutoffSummary.argWrites.has(pi)) || matPm || matSm) {
          let matVal = null;
          let wk = null;
          let cwk = undefined;
          if (cutoffSummary.argWrites && cutoffSummary.argWrites.has(pi)) {
            const matW = materializeRecSummaryVal(state, cutoffSummary.argWrites.get(pi), cutoffSummary.cells, getRecChain(), getReached().labels);
            state = matW.state;
            matVal = matW.value;
            wk = cutoffSummary.argWriteKeys ? cutoffSummary.argWriteKeys.get(pi) : null;
            cwk = cutoffSummary.argCallableWriteKeys ? cutoffSummary.argCallableWriteKeys.get(pi) : undefined;
          }
          applyEmptyAccWrite(oid, matVal, wk || null, matPm, matSm, cwk);
        }
      });
    } else {
      forEachMutableArgOid((pi, oid) => {
        applyEmptyAccWrite(oid, getRecTaint(), null, null, null, undefined);
      });
    }
  }
  state = markMayThrow(state);
  return { state, value: recRet };
}

module.exports = Object.freeze({
  handleRecursionCutoff,
});
