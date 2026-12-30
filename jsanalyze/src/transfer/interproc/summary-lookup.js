// transfer/interproc/summary-lookup.js — state-correlated k-CFA function
// summary cache lookup, validation (heap/epoch/slot/dynIdx/path/guard),
// and alpha-canonical/structural hit replay.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const GEN = require('../../generations.js');
const { REASONS } = require('../../assumptions.js');
const { noteArrayLengthShrunk, calleeSiteContextKey, callStackInOpaqueLoop, callStackAllowsDeepPeerSlots, findHeapCellMentioningObjId, recvAllocMask, recordRecvAllocCheck, collectReachableHeapTaintRaw, taintReachFingerprint, propagateTaintReachCheckToParent, isCleanOwnWritableDataProp, frameMatchesAllocObjId } = require('../primitives.js');
const { profilerRecordSummaryHit, profilerRecordSummaryMiss, profilerNeedsMissDetail, describeCellDiffForProfile } = require('../../pipeline/context.js');
const {
  stackAllocMask,
  getOrCreateSccObs,
  recFrameSig,
  valueFlowMetaSig,
  cellsFlowMetaEqual,
} = require('./recursion-helpers.js');
const { mergeRecPassObs } = require('./rec-obs-widen.js');

const {
  renameValFormulas,
  renamePatchFormulas,
  renameFieldPatchFormulas,
} = require('./alpha-canon.js');
const { uwCellsEquivForQueries } = require('../props/helpers.js');
const {
  UNMAPPABLE,
  remapObjIdsInVal,
  remapObjIdsInCell,
  remapObjIdsInCellFields,
  remapObjIdsInKeyList,
  remapObjIdsInPatchMap,
  remapObjIdsInFieldPatchMap,
} = require('../construct/ctor-canon.js');

function remapTaintReachIds(arr, canonOids) {
  if (!arr || !canonOids) return arr;
  let out = null;
  for (let i = 0; i < arr.length; i++) {
    const id = arr[i];
    if (typeof id === 'string' && id.startsWith('$A')) {
      const idx = Number(id.slice(2));
      if (idx >= 0 && idx < canonOids.length) {
        if (!out) out = arr.slice();
        out[i] = canonOids[idx];
      }
    }
  }
  return out || arr;
}

function partUntouched(e, checks, sc) {
  if (!checks || checks.length === 0) return false;
  const rks = e.readKeysSet;
  for (let ci = 0; ci < checks.length; ci++) {
    const chk = checks[ci];
    if (sc && sc.oidToCanonIdx && sc.oidToCanonIdx.has(chk.cid)) {
      const cIdx = sc.oidToCanonIdx.get(chk.cid);
      if (e.mutatedCanonIndices && e.mutatedCanonIndices.indexOf(cIdx) !== -1) return false;
      const spec = e.canonReadSpecs ? e.canonReadSpecs[cIdx] : null;
      if (!spec) continue;
      if (chk.prop !== null && spec.kind === 'field' && spec.fieldNames &&
          spec.fieldNames.indexOf(chk.prop) === -1) {
        continue;
      }
      return false;
    }
    if (!rks.has(chk.cid)) continue;
    if (chk.prop !== null && e.fieldReadSnap && e.fieldReadSnap.length > 0) {
      let inFull = false;
      if (e.readSnap) {
        for (let si = 0; si < e.readSnap.length; si += 2) {
          if (e.readSnap[si] === chk.cid) { inFull = true; break; }
        }
      }
      if (!inFull) {
        let propTouched = false;
        let foundInField = false;
        for (let fi = 0; fi < e.fieldReadSnap.length; fi += 4) {
          if (e.fieldReadSnap[fi] === chk.cid) {
            foundInField = true;
            if (e.fieldReadSnap[fi + 2].indexOf(chk.prop) !== -1) propTouched = true;
            break;
          }
        }
        if (foundInField && !propTouched) continue;
      }
    }
    return false;
  }
  return true;
}

function arrEq(a, b) {
  const al = a ? a.length : 0;
  const bl = b ? b.length : 0;
  if (al !== bl) return false;
  for (let i = 0; i < al; i++) if (a[i] !== b[i]) return false;
  return true;
}

function dynEntryEq(curE, reqE, checkFlow) {
  if (curE === reqE) return true;
  if (!curE || !reqE) return false;
  if (!!curE.partial !== !!reqE.partial) return false;
  if (!!curE.specialOnly !== !!reqE.specialOnly) return false;
  if (!!curE.protoStable !== !!reqE.protoStable) return false;
  if (!!curE.ctorStable !== !!reqE.ctorStable) return false;
  if (!arrEq(curE.objIds, reqE.objIds)) return false;
  if (!arrEq(curE.coveredObjIds, reqE.coveredObjIds)) return false;
  if (!arrEq(curE.sameValRegs, reqE.sameValRegs)) return false;
  if (!arrEq(curE.cells, reqE.cells)) return false;
  if (!arrEq(curE.stableProps, reqE.stableProps)) return false;
  if (!curE.specialOnly && curE.val !== reqE.val) {
    if (!(curE.val && reqE.val && D.equals(curE.val, reqE.val))) return false;
    if (checkFlow && valueFlowMetaSig(curE.val) !== valueFlowMetaSig(reqE.val)) return false;
  }
  return true;
}

function isDomSubtreeMetaKey(k) {
  return k === 'domSubtreeHtml' || k === 'domChildCleared' || k === 'domSubtreeChildren' ||
    k === 'domExactChildren' || k === 'domExactTag';
}

function cellsFieldsFlowMetaEqual(ca, cb, fieldNames, auxMetaMask) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  const effMask = auxMetaMask === undefined ? D.AUX_META_ALL : auxMetaMask;
  const skipDh = !(effMask & D.AUX_META_DOM_SUBTREE);
  const skipNw = !(effMask & D.AUX_META_HAS_NON_WRITABLE);
  const skipAny = !(effMask & D.AUX_META_ARRAY_ANY);
  const skipLs = !(effMask & D.AUX_META_LENGTH_SHRUNK);
  const fa = ca.fields;
  const fb = cb.fields;
  for (let i = 0; i < fieldNames.length; i++) {
    const f = fieldNames[i];
    const va = (fa && Object.prototype.hasOwnProperty.call(fa, f)) ? fa[f] : undefined;
    const vb = (fb && Object.prototype.hasOwnProperty.call(fb, f)) ? fb[f] : undefined;
    if (va === vb) continue;
    if (valueFlowMetaSig(va) !== valueFlowMetaSig(vb)) return false;
  }
  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
    const mName = D.CELL_VALUE_MAPS[mi];
    if (mName === 'fields') continue;
    const ma = ca[mName];
    const mb = cb[mName];
    if (ma === mb) continue;
    const isMeta = mName === 'meta' && (skipDh || skipNw || skipAny || skipLs);
    if (!ma || !mb) {
      const m = ma || mb;
      for (const k in m) {
        if (!Object.prototype.hasOwnProperty.call(m, k)) continue;
        if (isMeta && ((skipDh && isDomSubtreeMetaKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk'))) continue;
        if (valueFlowMetaSig(m[k]) !== '') return false;
      }
      continue;
    }
    for (const k in ma) {
      if (!Object.prototype.hasOwnProperty.call(ma, k)) continue;
      if (isMeta && ((skipDh && isDomSubtreeMetaKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk'))) continue;
      if (ma[k] !== mb[k] && valueFlowMetaSig(ma[k]) !== valueFlowMetaSig(mb[k])) return false;
    }
    for (const k in mb) {
      if (!Object.prototype.hasOwnProperty.call(mb, k) || Object.prototype.hasOwnProperty.call(ma, k)) continue;
      if (isMeta && ((skipDh && isDomSubtreeMetaKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk'))) continue;
      if (valueFlowMetaSig(mb[k]) !== '') return false;
    }
  }
  return true;
}

function lookupCallSummary(summaryMeta, callArgs) {
  const {
    buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, cacheAllowed, cacheArgsFp, callerFinalSlots, callerLiveBindings, canParamMask, entryDynCellChecksByKey, entryDynEntryByKey, entryDynSrcKeyByKey, epochKey, exactFlowOk, extraArgsTag, getAlphaCanon, getBaseCacheKey, getCallerCapturedKeys, getFpAnyPBaseKey, getFpAnyPSiteKey, getFpAnyPSiteKeyNoFk, getFpBaseKey, getFpSiteKey, getFpSiteKeyNoFk, getHeapTag, getPureAnyPathKey, getPureCacheKey, getSiteCacheKey, getSiteCacheKeyNoFk, getStructCanon, hasPureKeys, matchSlotReadSnap, parentBranchTestSyms, parentReadLog, parentSlotReadLog, pathKey, pathProjOk, preEp, rawPreCallHeap,
  } = summaryMeta;
  const {
    activeForInKey, allocChildSym, calleeFn, callerPath, callerShadowsLiveSlot, ctx, enclosingSccHead, existingRecRoot, instr, isObjIdDeadGarbage, isRecursive, loc, parentCalledFns, parentCalledMemberKeys, parentCalledUnknownMemberFns, parentExtraAncNeededFns, parentNonCutoffStructFps, parentRecFpUsedFns, parentRootHeapUsedFns, parentScopeFromSym, recMemberKey, replayCachedTaintFlows, state, thisValue,
  } = callArgs;
  let calleeResult = null;
  let cacheHit = false;
  let hitKind = null;
  let isFpHit = false;
  let isStructHit = false;
  let isAlphaHit = false;
  let hitAlphaCanon = null;
  let missReason = null;
  let missDetail = null;
  const trackMiss = !!(ctx && ctx.profiler);
  let hasAnyCache = false;
  if (cacheAllowed) {
    hasAnyCache = calleeFn._summaryCache.size > 0;
    if (!hasAnyCache && state && state.callStack && state.callStack.length > 0) {
      const cs = state.callStack;
      for (let ci = cs.length - 1; ci >= 0; ci--) {
        const rf = cs[ci] && cs[ci].recFixpoint;
        if (rf && rf.passCache && rf.passCache.size > 0) {
          const pcMap = rf.passCache.get(calleeFn.id);
          if (pcMap && pcMap.size > 0) { hasAnyCache = true; break; }
        }
      }
    }
    if (!hasAnyCache && trackMiss) missReason = 'cold';
  }
  const needHeapDetail = trackMiss && hasAnyCache && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'heapCellDiff');
  const needPassDetail = trackMiss && hasAnyCache && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'passMetaDiff');
  const needDynDetail = trackMiss && hasAnyCache && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'dynIdxBypass');
  const needGuardDetail = trackMiss && hasAnyCache && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'guard');
  if (cacheAllowed && hasAnyCache) {
    if (trackMiss && calleeFn._summaryCache.size === 0) missReason = 'cold';
    let lastGuardReason = 'mutCountDiff';
    let lastGuardDetail = null;
    let taintReachMemo = null;
    let deadGcMemo = null;
    let unaliasedMemo = null;
    let stackAllocMemo = null;
    let recvAllocMemo = null;
    let siteCtxMemo = null;
    let curAllowDeepVal = null;
    let curTopInLoopVal = null;
    const getCurAllowDeep = () => {
      if (curAllowDeepVal === null) {
        curAllowDeepVal = (state && state.callStack && state.callStack.length > 0)
          ? callStackAllowsDeepPeerSlots(state.callStack, !!(ctx && ctx.step && ctx.step.inLoopBlock))
          : true;
      }
      return curAllowDeepVal;
    };
    const getCurTopInLoop = () => {
      if (curTopInLoopVal === null) {
        curTopInLoopVal = !!(ctx && ctx.step && ctx.step.inLoopBlock) ||
          !!(state.callStack && state.callStack.length > 0 &&
          state.callStack[state.callStack.length - 1] &&
          state.callStack[state.callStack.length - 1].inLoop);
      }
      return curTopInLoopVal;
    };
    const getSiteCtxCached = (depthFns, flags) => {
      if (!depthFns || depthFns.size === 0) {
        const fk = flags || 0;
        if (siteCtxMemo) {
          const hit = siteCtxMemo.get(fk);
          if (hit !== undefined) return hit;
        }
        const v = calleeSiteContextKey(state, calleeFn.id, null, fk);
        if (!siteCtxMemo) siteCtxMemo = new Map();
        siteCtxMemo.set(fk, v);
        return v;
      }
      return calleeSiteContextKey(state, calleeFn.id, depthFns, flags);
    };
    const taintReachChecksOk = (e, canonOids) => {
      if (e.taintReachChecks && e.taintReachChecks.length > 0) {
        const exactChains = !!e.exactFlowOnly;
        const doRemap = !!(e.taintReachCanonRemapped && canonOids);
        for (let ti = 0; ti < e.taintReachChecks.length; ti++) {
          const chk = e.taintReachChecks[ti];
          const effRoots = doRemap ? remapTaintReachIds(chk.roots, canonOids) : chk.roots;
          const effStops = doRemap ? remapTaintReachIds(chk.stopIds, canonOids) : chk.stopIds;
          const effKey = (effRoots === chk.roots && effStops === chk.stopIds)
            ? chk.key
            : (effRoots.join('\x01') + '\x02' + (effStops ? effStops.join('\x01') : ''));
          let rawReached = taintReachMemo ? taintReachMemo.get(effKey) : undefined;
          if (rawReached === undefined) {
            rawReached = collectReachableHeapTaintRaw(rawPreCallHeap, effRoots, effStops, effKey, ctx);
            if (!taintReachMemo) taintReachMemo = new Map();
            taintReachMemo.set(effKey, rawReached);
          }
          const curFp = taintReachFingerprint(rawReached, ctx, exactChains, chk.baseLabels, chk.baseChains);
          if (curFp !== chk.fp) {
            if (trackMiss) {
              lastGuardReason = 'taintReachDiff';
              if (needGuardDetail) lastGuardDetail = 'taintReach:' + (effRoots[0] || '') + '(' + chk.fp + '->' + curFp + ')';
            }
            return false;
          }
        }
      }
      return true;
    };
    // Cheap O(1) guards checked BEFORE heap cell / slot comparisons so
    // non-matching entries reject immediately without touching the heap.
    const curPromiseEpoch = preEp.hasPromiseBoxes ? preEp.promiseEpoch : -1;
    const cheapGuardsOk = (e) => {
      if (e._sideOutputsRolledBack) {
        if (trackMiss) {
          lastGuardReason = 'rollbackDiff';
          if (needGuardDetail) lastGuardDetail = 'rollback:scoped';
        }
        return false;
      }
      if (e.requiredPromiseEpoch !== undefined && e.requiredPromiseEpoch !== curPromiseEpoch) {
        if (trackMiss) {
          lastGuardReason = 'epochDiff';
          if (needGuardDetail) lastGuardDetail = 'promiseEpoch:' + e.requiredPromiseEpoch + '->' + curPromiseEpoch;
        }
        return false;
      }
      if (e.requiredMutCount != null && e.requiredMutCount !== preEp.mutCount) {
        if (trackMiss) {
          lastGuardReason = 'mutCountDiff';
          if (needGuardDetail) lastGuardDetail = 'mutCount:' + e.requiredMutCount + '->' + preEp.mutCount;
        }
        return false;
      }
      if (e.requiredJobKey !== undefined) {
        const curJobKey = (ctx && ctx.gens && ctx.gens.jobKey) || '';
        if (e.requiredJobKey !== curJobKey) {
          if (trackMiss) {
            lastGuardReason = 'jobKeyDiff';
            if (needGuardDetail) lastGuardDetail = 'jobKey:' + e.requiredJobKey + '->' + curJobKey;
          }
          return false;
        }
        const curJobInv = (preEp && preEp.jobInvalidatedKey) || '';
        if (e.requiredJobInvalidated !== undefined && e.requiredJobInvalidated !== curJobInv) {
          if (trackMiss) {
            lastGuardReason = 'epochDiff';
            if (needGuardDetail) lastGuardDetail = 'jobInv:' + e.requiredJobInvalidated + '->' + curJobInv;
          }
          return false;
        }
      }
      if (e.requiredSiteCtx != null && e.requiredSiteCtx !== getSiteCtxCached(e.siteAllocDepthFns, e.siteCtxFlags)) {
        if (trackMiss) {
          lastGuardReason = 'siteCtxDiff';
          if (needGuardDetail) lastGuardDetail = 'siteCtx:' + e.requiredSiteCtx;
        }
        return false;
      }
      if (e.requiredTopInLoop != null && e.requiredTopInLoop !== getCurTopInLoop()) {
        if (trackMiss) {
          lastGuardReason = 'topInLoopDiff';
          if (needGuardDetail) lastGuardDetail = 'topInLoop:' + e.requiredTopInLoop + '->' + getCurTopInLoop();
        }
        return false;
      }
      if (e.requiredAllowDeepFalse && getCurAllowDeep()) {
        if (trackMiss) {
          lastGuardReason = 'allowDeepDiff';
          if (needGuardDetail) lastGuardDetail = 'allowDeep:false->true';
        }
        return false;
      }
      if (e.recencyJoinChecks && e.recencyJoinChecks.length > 0) {
        const cs = state && state.callStack;
        const leaked = ctx.alloc && ctx.alloc.leakedRecencyIds;
        for (let ri = 0; ri < e.recencyJoinChecks.length; ri += 2) {
          const rawBid = e.recencyJoinChecks[ri];
          const isFreshOk = typeof rawBid === 'string' && rawBid.charCodeAt(0) === 2;
          const bid = isFreshOk ? rawBid.slice(1) : rawBid;
          const allocFnId = e.recencyJoinChecks[ri + 1];
          if (allocFnId && cs && cs.length > 0) {
            for (let ci = 0; ci < cs.length; ci++) {
              if (cs[ci] && cs[ci].funcId === allocFnId && frameMatchesAllocObjId(cs[ci], bid)) {
                if (trackMiss) {
                  lastGuardReason = 'recencyJoinDiff';
                  if (needGuardDetail) lastGuardDetail = 'recencyJoin:reentry:' + allocFnId;
                }
                return false;
              }
            }
          }
          const rid = bid + '#r';
          if ((!isFreshOk && D.overlayGetRaw(rawPreCallHeap, bid) === undefined) ||
              D.overlayGetRaw(rawPreCallHeap, rid) !== undefined ||
              (leaked && leaked.has(rid))) {
            if (trackMiss) {
              lastGuardReason = 'recencyJoinDiff';
              if (needGuardDetail) lastGuardDetail = 'recencyJoin:' + bid;
            }
            return false;
          }
        }
      }
      if (e.hoistedRecency && e.hoistedRecency.length > 0) {
        if (!ctx.frame || !ctx.frame.recencyPreHeap || isRecursive || existingRecRoot || enclosingSccHead ||
            (state && state.callStack && state.callStack.length > 0 &&
              callStackInOpaqueLoop(state.callStack, !!(ctx && ctx.step && ctx.step.inLoopBlock)))) {
          if (trackMiss) {
            lastGuardReason = 'hoistedRecencyDiff';
            if (needGuardDetail) lastGuardDetail = 'hoistedRecency:frame';
          }
          return false;
        }
        const leaked = ctx.alloc && ctx.alloc.leakedRecencyIds;
        const rolled = ctx.frame.rolledOverRecencyIds;
        for (let hi = 0; hi < e.hoistedRecency.length; hi++) {
          const rid = e.hoistedRecency[hi][0];
          if ((leaked && leaked.has(rid)) ||
              (rolled && rolled.has(rid)) ||
              D.overlayGetRaw(rawPreCallHeap, rid) !== undefined ||
              D.overlayGetRaw(ctx.frame.recencyPreHeap, rid) !== undefined) {
            if (trackMiss) {
              lastGuardReason = 'hoistedRecencyDiff';
              if (needGuardDetail) lastGuardDetail = 'hoistedRecency:' + rid;
            }
            return false;
          }
        }
      }
      return true;
    };
    // Heavy heap/stack-scanning guards deferred AFTER cell & slot equality
    // pass, with per-lookup memoization across candidate entries.
    const heavyGuardsOk = (e, skipTaintReach, canonOids) => {
      if (e.deadGcObjIds && e.deadGcObjIds.length > 0) {
        for (let di = 0; di < e.deadGcObjIds.length; di++) {
          const doid = e.deadGcObjIds[di];
          if (D.overlayGetRaw(rawPreCallHeap, doid) !== undefined) {
            let dead = deadGcMemo ? deadGcMemo.get(doid) : undefined;
            if (dead === undefined) {
              dead = isObjIdDeadGarbage(ctx, state, doid, null);
              if (!deadGcMemo) deadGcMemo = new Map();
              deadGcMemo.set(doid, dead);
            }
            if (!dead) {
              if (trackMiss) {
                lastGuardReason = 'deadGcDiff';
                if (needGuardDetail) lastGuardDetail = 'deadGc:' + doid;
              }
              return false;
            }
          }
        }
      }
      if (e.unaliasedObjIds && e.unaliasedObjIds.length > 0) {
        for (let ui = 0; ui < e.unaliasedObjIds.length; ui++) {
          const uoid = e.unaliasedObjIds[ui];
          if (D.overlayGetRaw(rawPreCallHeap, uoid) !== undefined) {
            let aliased = unaliasedMemo ? unaliasedMemo.get(uoid) : undefined;
            if (aliased === undefined) {
              aliased = findHeapCellMentioningObjId(ctx, rawPreCallHeap, uoid) !== null;
              if (!unaliasedMemo) unaliasedMemo = new Map();
              unaliasedMemo.set(uoid, aliased);
            }
            if (aliased) {
              if (trackMiss) {
                lastGuardReason = 'unaliasedDiff';
                if (needGuardDetail) lastGuardDetail = 'unaliased:' + uoid;
              }
              return false;
            }
          }
        }
      }
      if (e.stackAllocChecks && e.stackAllocChecks.length > 0) {
        const cs = state.callStack;
        for (let si = 0; si < e.stackAllocChecks.length; si += 2) {
          const bid = e.stackAllocChecks[si];
          const wantMask = e.stackAllocChecks[si + 1];
          let curMask = stackAllocMemo ? stackAllocMemo.get(bid) : undefined;
          if (curMask === undefined) {
            curMask = stackAllocMask(cs, bid, rawPreCallHeap);
            if (!stackAllocMemo) stackAllocMemo = new Map();
            stackAllocMemo.set(bid, curMask);
          }
          if (curMask !== wantMask) {
            if (trackMiss) {
              lastGuardReason = 'stackAllocDiff';
              if (needGuardDetail) lastGuardDetail = 'stackAlloc:' + bid + '(' + wantMask + '->' + curMask + ')';
            }
            return false;
          }
        }
      }
      if (e.recvAllocChecks && e.recvAllocChecks.length > 0) {
        for (let ri = 0; ri < e.recvAllocChecks.length; ri += 3) {
          const bid = e.recvAllocChecks[ri];
          const tids = e.recvAllocChecks[ri + 1];
          const wantMask = e.recvAllocChecks[ri + 2];
          if (wantMask !== 0 && !getCurAllowDeep()) {
            if (trackMiss) {
              lastGuardReason = 'allowDeepDiff';
              if (needGuardDetail) lastGuardDetail = 'allowDeep:true->false';
            }
            return false;
          }
          const rKey = bid + '\0' + tids.join('\x01');
          let curMask = recvAllocMemo ? recvAllocMemo.get(rKey) : undefined;
          if (curMask === undefined) {
            curMask = recvAllocMask(rawPreCallHeap, tids, bid);
            if (!recvAllocMemo) recvAllocMemo = new Map();
            recvAllocMemo.set(rKey, curMask);
          }
          if (curMask !== wantMask) {
            if (trackMiss) {
              lastGuardReason = 'recvAllocDiff';
              if (needGuardDetail) lastGuardDetail = 'recvAlloc:' + bid + '(' + wantMask + '->' + curMask + ')';
            }
            return false;
          }
        }
      }
      if (!skipTaintReach && !taintReachChecksOk(e, canonOids)) return false;
      return true;
    };
    let lastDynFailDetail = null;
    const dynIdxSafeHit = (e, sc) => {
      const reqList = e && e.requiredEntryDynIdx;
      const unhitList = e && e.unhitEntryDynIdx;
      const checkFlow = !!(e && e.exactFlowOnly);
      if (reqList && reqList.length > 0) {
        if (!entryDynEntryByKey || entryDynEntryByKey.size < reqList.length) {
          if (needDynDetail) lastDynFailDetail = 'reqMissing:' + reqList[0].key.replace('\0', '][');
          return false;
        }
        for (let ri = 0; ri < reqList.length; ri++) {
          const req = reqList[ri];
          const curE = entryDynEntryByKey.get(req.key);
          if (!curE || !dynEntryEq(curE, req.entry, checkFlow)) {
            if (needDynDetail) lastDynFailDetail = 'reqDiff:' + req.key.replace('\0', '][');
            return false;
          }
        }
      }
      if (!entryDynEntryByKey || entryDynEntryByKey.size === 0) return true;
      for (const [dk, curE] of entryDynEntryByKey) {
        let covered = false;
        if (reqList && reqList.length > 0) {
          for (let ri = 0; ri < reqList.length; ri++) {
            if (reqList[ri].key === dk) { covered = true; break; }
          }
        }
        if (covered) continue;
        if (unhitList && unhitList.length > 0 && curE && !curE.specialOnly &&
            !(curE.sameValRegs && curE.sameValRegs.length > 0)) {
          for (let ui = 0; ui < unhitList.length; ui++) {
            if (unhitList[ui].key === dk) {
              const uE = unhitList[ui].entry;
              if (uE && !!curE.partial === !!uE.partial &&
                  arrEq(curE.regs, uE.regs) &&
                  arrEq(curE.cells, uE.cells) &&
                  arrEq(curE.objIds, uE.objIds) &&
                  arrEq(curE.coveredObjIds, uE.coveredObjIds)) {
                covered = true;
              }
              break;
            }
          }
        }
        if (covered) continue;
        const g = entryDynCellChecksByKey && entryDynCellChecksByKey.get(dk);
        if (!g) {
          if (needDynDetail) lastDynFailDetail = 'entry:' + dk.replace('\0', '][');
          return false;
        }
        if (!e || e.readLogFullScan) {
          if (needDynDetail) lastDynFailDetail = 'readLogFullScan';
          return false;
        }
        if (e.isPureHit) continue;
        if (!e.readKeysSet) {
          if (needDynDetail) lastDynFailDetail = 'noReadKeysSet';
          return false;
        }
        if (partUntouched(e, g.roChecks, sc) || partUntouched(e, g.rkChecks, sc)) continue;
        if (needDynDetail) {
          const sample = (g.roChecks && g.roChecks[0]) || (g.rkChecks && g.rkChecks[0]);
          lastDynFailDetail = sample ? ('cell:' + sample.cid + (sample.prop != null ? '.' + sample.prop : '')) : 'cell';
        }
        return false;
      }
      return true;
    };
    const recordGuardMiss = () => {
      if (!missReason || missReason === 'heapCellDiff') {
        missReason = lastGuardReason;
        if (needGuardDetail && lastGuardDetail) missDetail = lastGuardDetail;
      }
    };
    const recordDynMiss = () => {
      if (!missReason || missReason === 'heapCellDiff') {
        missReason = 'dynIdxBypass';
        if (needDynDetail && lastDynFailDetail) missDetail = lastDynFailDetail;
      }
    };
    const checkSlotGuards = (e, checkExactFlow, checkProj) => {
      if (!cheapGuardsOk(e)) { if (trackMiss) recordGuardMiss(); return false; }
      if (!dynIdxSafeHit(e)) { if (trackMiss) recordDynMiss(); return false; }
      if (checkExactFlow && !exactFlowOk(e)) { if (trackMiss) missReason = 'flowMetaDiff'; return false; }
      if (checkProj && !pathProjOk(e)) { if (trackMiss) missReason = 'pathProjDiff'; return false; }
      if (!matchSlotReadSnap(e.slotReadSnap, !!(checkExactFlow && e.exactFlowOnly))) {
        if (trackMiss) missReason = 'slotDiff';
        return false;
      }
      if (!heavyGuardsOk(e, false)) { if (trackMiss) recordGuardMiss(); return false; }
      return true;
    };
    const matchMapSlot = (slot, pred) => {
      if (!slot) return null;
      if (Array.isArray(slot)) {
        for (let bi = slot.length - 1; bi >= 0; bi--) {
          if (pred(slot[bi])) return slot[bi];
        }
        return null;
      }
      return pred(slot) ? slot : null;
    };
    const km = calleeFn._summaryCache._keyMask || 0;
    if (hasPureKeys && (km & 3)) {
      const hit = (km & 1)
        ? matchMapSlot(calleeFn._summaryCache.get(getPureCacheKey()),
          (e) => checkSlotGuards(e, false, false))
        : null;
      if (hit) {
        calleeResult = hit;
        cacheHit = true;
        hitKind = 'pure';
      } else if (km & 2) {
        const apHit = matchMapSlot(calleeFn._summaryCache.get(getPureAnyPathKey()),
          (e) => checkSlotGuards(e, false, true));
        if (apHit) {
          calleeResult = apHit;
          cacheHit = true;
          hitKind = 'pureAnyPath';
        }
      }
    }
    if (!cacheHit && (km & 28)) {
      const bHit = (km & 4)
        ? matchMapSlot(calleeFn._summaryCache.get(getBaseCacheKey()),
          (e) => checkSlotGuards(e, true, false))
        : null;
      if (bHit) {
        calleeResult = bHit;
        cacheHit = true;
        hitKind = 'exactBase';
      } else if (km & 24) {
        const sHit = ((km & 8)
          ? matchMapSlot(calleeFn._summaryCache.get(getSiteCacheKey()),
            (e) => checkSlotGuards(e, true, false))
          : null) ||
          (activeForInKey && (km & 16)
            ? matchMapSlot(calleeFn._summaryCache.get(getSiteCacheKeyNoFk()),
              (e) => !!(e && e.forInKeyFree) && checkSlotGuards(e, true, false))
            : null);
        if (sHit) {
          calleeResult = sHit;
          cacheHit = true;
          hitKind = 'exactSite';
        }
      }
    }
    if (!cacheHit) {
      // Read-footprint summary lookup: match across unrelated heap and
      // live-slot mutations whenever every heap cell and enclosing live slot
      // actually read (or written) by the cached walk matches in the current
      // pre-call state.
      let heapLookupCache = null;
      const readCellCached = (k) => {
        if (heapLookupCache) {
          const hit = heapLookupCache.get(k);
          if (hit !== undefined) return hit === null ? undefined : hit;
          const c = D.overlayGetRaw(rawPreCallHeap, k);
          heapLookupCache.set(k, c === undefined ? null : c);
          return c;
        }
        return D.overlayGetRaw(rawPreCallHeap, k);
      };
      const recordHeapMiss = (cid, curCell, cachedCell, fieldNames) => {
        if (!missReason) {
          missReason = 'heapCellDiff';
          if (needHeapDetail && !missDetail) {
            missDetail = describeCellDiffForProfile(cid, curCell, cachedCell, fieldNames);
          }
        }
      };
      const matchEntrySnap = (entry, startIdx, checkProj) => {
        if (!cheapGuardsOk(entry)) { if (trackMiss) recordGuardMiss(); return false; }
        if (!dynIdxSafeHit(entry)) { if (trackMiss) recordDynMiss(); return false; }
        if (!exactFlowOk(entry)) { if (trackMiss) missReason = 'flowMetaDiff'; return false; }
        if (checkProj && !pathProjOk(entry)) { if (trackMiss) missReason = 'pathProjDiff'; return false; }
        const checkFlow = !!entry.exactFlowOnly;
        const snap = entry.readSnap;
        const snapMasks = entry.readSnapAuxMasks || null;
        const hotIdx = entry._hotIdx || 0;
        if (hotIdx >= startIdx && hotIdx < snap.length) {
          const hc = readCellCached(snap[hotIdx]);
          const hCached = snap[hotIdx + 1];
          const hAuxMask = snapMasks ? snapMasks[hotIdx >> 1] : D.AUX_META_ALL;
          if (hc !== hCached && (!D.cellsEquivalentForCache(hc, hCached, hAuxMask) || (checkFlow && !cellsFlowMetaEqual(hc, hCached, hAuxMask)))) {
            if (trackMiss) recordHeapMiss(snap[hotIdx], hc, hCached, null);
            return false;
          }
        }
        for (let si = startIdx; si < snap.length; si += 2) {
          if (si === hotIdx && hotIdx >= startIdx) continue;
          const curCell = readCellCached(snap[si]);
          const cachedCell = snap[si + 1];
          const sAuxMask = snapMasks ? snapMasks[si >> 1] : D.AUX_META_ALL;
          if (curCell !== cachedCell && (!D.cellsEquivalentForCache(curCell, cachedCell, sAuxMask) || (checkFlow && !cellsFlowMetaEqual(curCell, cachedCell, sAuxMask)))) {
            entry._hotIdx = si;
            if (trackMiss) recordHeapMiss(snap[si], curCell, cachedCell, null);
            return false;
          }
        }
        const fSnap = entry.fieldReadSnap;
        if (fSnap && fSnap.length > 0) {
          for (let fi = 0; fi < fSnap.length; fi += 4) {
            const curCell = readCellCached(fSnap[fi]);
            const cachedCell = fSnap[fi + 1];
            const fNames = fSnap[fi + 2];
            const auxMask = fSnap[fi + 3];
            if (curCell !== cachedCell && (!D.cellsFieldsEquivForCache(curCell, cachedCell, fNames, auxMask) || (checkFlow && !cellsFieldsFlowMetaEqual(curCell, cachedCell, fNames, auxMask)))) {
              if (trackMiss) recordHeapMiss(fSnap[fi], curCell, cachedCell, fNames);
              return false;
            }
          }
        }
        if (entry.uwReadSnap) {
          const curUw = readCellCached('dom:__untracked_writes__');
          if (!uwCellsEquivForQueries(ctx, curUw, entry.uwReadSnap.cell, entry.uwReadSnap.queries, checkFlow, valueFlowMetaSig)) {
            if (trackMiss) recordHeapMiss('dom:__untracked_writes__', curUw, entry.uwReadSnap.cell, null);
            return false;
          }
        }
        const soChecks = entry.saveOnlyFieldChecks;
        if (soChecks && soChecks.length > 0) {
          for (let si = 0; si < soChecks.length; si += 2) {
            const curCell = readCellCached(soChecks[si]);
            if (!isCleanOwnWritableDataProp(curCell, soChecks[si + 1])) {
              if (trackMiss) recordHeapMiss(soChecks[si], curCell, null, [soChecks[si + 1]]);
              return false;
            }
          }
        }
        if (!matchSlotReadSnap(entry.slotReadSnap, checkFlow)) {
          if (trackMiss) missReason = 'slotDiff';
          return false;
        }
        if (!heavyGuardsOk(entry, false)) {
          if (trackMiss) recordGuardMiss();
          return false;
        }
        return true;
      };
      let lastPassFailDetail = null;
      const scanEntryList = (arr, checkProj, extraOk, requireFkFree) => {
        for (let bi = arr.length - 1; bi >= 0; bi--) {
          const e = arr[bi];
          if (requireFkFree && !(e && e.forInKeyFree)) continue;
          if (extraOk && !extraOk(e)) {
            if (trackMiss && !missReason) {
              missReason = 'passMetaDiff';
              if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
            }
            continue;
          }
          if (matchEntrySnap(e, 0, checkProj)) return e;
        }
        return null;
      };
      const scanIndexedList = (list, checkProj, extraOk, requireFkFree) => {
        const sub = list._sub;
        if (sub) {
          const curSub = readCellCached(sub.subId);
          const subFp = sub.subAuxMask === D.AUX_META_ALL
            ? D.cellCacheFingerprint(curSub)
            : D.cellCacheFingerprint(curSub, sub.subAuxMask);
          const subList = sub.fpMap.get(subFp);
          if (subList) {
            const hit = scanEntryList(subList, checkProj, extraOk, requireFkFree);
            if (hit) return hit;
          }
          if (sub.rest.length > 0) {
            const hit = scanEntryList(sub.rest, checkProj, extraOk, requireFkFree);
            if (hit) return hit;
          }
          if (trackMiss && !missReason && !subList) {
            const firstSubList = sub.fpMap.values().next().value;
            const sample = Array.isArray(firstSubList) && firstSubList.length > 0 ? firstSubList[firstSubList.length - 1] : null;
            if (!requireFkFree || (sample && sample.forInKeyFree)) {
              let cachedSub = undefined;
              if (sample && sample.readSnap) {
                for (let si = 0; si < sample.readSnap.length; si += 2) {
                  if (sample.readSnap[si] === sub.subId) { cachedSub = sample.readSnap[si + 1]; break; }
                }
              }
              recordHeapMiss(sub.subId, curSub, cachedSub, null);
            }
          }
          return null;
        }
        return scanEntryList(list, checkProj, extraOk, requireFkFree);
      };
      const matchFpBucket = (targetMap, bKey, checkProj, extraOk, requireFkFree) => {
        const bucket = targetMap.get(bKey);
        if (!bucket) return null;
        if (!heapLookupCache) heapLookupCache = new Map();
        if (bucket.byFirst) {
          for (const [firstId, fpMap] of bucket.byFirst) {
            const curCell = readCellCached(firstId);
            const list = fpMap.get(D.cellCacheFingerprint(curCell));
            if (!list) {
              if (trackMiss && !missReason) {
                const firstBucketList = fpMap.values().next().value;
                const sampleEntry = Array.isArray(firstBucketList) && firstBucketList.length > 0 ? firstBucketList[firstBucketList.length - 1] : null;
                if (!requireFkFree || (sampleEntry && sampleEntry.forInKeyFree)) {
                  missReason = 'heapCellDiff';
                  if (needHeapDetail && !missDetail) {
                    let cachedFirst = undefined;
                    if (sampleEntry && sampleEntry.readSnap) {
                      for (let si = 0; si < sampleEntry.readSnap.length; si += 2) {
                        if (sampleEntry.readSnap[si] === firstId) { cachedFirst = sampleEntry.readSnap[si + 1]; break; }
                      }
                    }
                    missDetail = describeCellDiffForProfile(firstId, curCell, cachedFirst, null);
                  }
                }
              }
              continue;
            }
            const hit = scanIndexedList(list, checkProj, extraOk, requireFkFree);
            if (hit) return hit;
          }
        }
        if (bucket.byFirstAux) {
          for (const aSlot of bucket.byFirstAux.values()) {
            const curCell = readCellCached(aSlot.firstId);
            const list = aSlot.fpMap.get(D.cellCacheFingerprint(curCell, aSlot.auxMetaMask));
            if (!list) {
              if (trackMiss && !missReason) {
                const firstBucketList = aSlot.fpMap.values().next().value;
                const sampleEntry = Array.isArray(firstBucketList) && firstBucketList.length > 0 ? firstBucketList[firstBucketList.length - 1] : null;
                if (!requireFkFree || (sampleEntry && sampleEntry.forInKeyFree)) {
                  missReason = 'heapCellDiff';
                  if (needHeapDetail && !missDetail) {
                    let cachedFirst = undefined;
                    if (sampleEntry && sampleEntry.readSnap) {
                      for (let si = 0; si < sampleEntry.readSnap.length; si += 2) {
                        if (sampleEntry.readSnap[si] === aSlot.firstId) { cachedFirst = sampleEntry.readSnap[si + 1]; break; }
                      }
                    }
                    missDetail = describeCellDiffForProfile(aSlot.firstId, curCell, cachedFirst, null);
                  }
                }
              }
              continue;
            }
            const hit = scanIndexedList(list, checkProj, extraOk, requireFkFree);
            if (hit) return hit;
          }
        }
        if (bucket.byFirstField) {
          for (const fSlot of bucket.byFirstField.values()) {
            const curCell = readCellCached(fSlot.firstId);
            const list = fSlot.fpMap.get(D.cellFieldsCacheFingerprint(curCell, fSlot.fieldNames, fSlot.auxMetaMask));
            if (!list) {
              if (trackMiss && !missReason) {
                const firstBucketList = fSlot.fpMap.values().next().value;
                const sampleEntry = Array.isArray(firstBucketList) && firstBucketList.length > 0 ? firstBucketList[firstBucketList.length - 1] : null;
                if (!requireFkFree || (sampleEntry && sampleEntry.forInKeyFree)) {
                  missReason = 'heapCellDiff';
                  if (needHeapDetail && !missDetail) {
                    let cachedFirst = undefined;
                    if (sampleEntry && sampleEntry.fieldReadSnap) {
                      for (let fi = 0; fi < sampleEntry.fieldReadSnap.length; fi += 4) {
                        if (sampleEntry.fieldReadSnap[fi] === fSlot.firstId) { cachedFirst = sampleEntry.fieldReadSnap[fi + 1]; break; }
                      }
                    }
                    missDetail = describeCellDiffForProfile(fSlot.firstId, curCell, cachedFirst, fSlot.fieldNames);
                  }
                }
              }
              continue;
            }
            const hit = scanEntryList(list, checkProj, extraOk, requireFkFree);
            if (hit) return hit;
          }
        }
        if (bucket.empty) {
          for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
            const e = bucket.empty[bi];
            if (requireFkFree && !(e && e.forInKeyFree)) continue;
            if (extraOk && !extraOk(e)) {
              if (trackMiss && !missReason) {
                missReason = 'passMetaDiff';
                if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
              }
              continue;
            }
            if (!cheapGuardsOk(e)) { if (trackMiss) recordGuardMiss(); continue; }
            if (!dynIdxSafeHit(e)) { if (trackMiss) recordDynMiss(); continue; }
            if (!exactFlowOk(e)) { if (trackMiss) missReason = 'flowMetaDiff'; continue; }
            if (checkProj && !pathProjOk(e)) { if (trackMiss) missReason = 'pathProjDiff'; continue; }
            if (e.uwReadSnap) {
              const curUw = readCellCached('dom:__untracked_writes__');
              if (!uwCellsEquivForQueries(ctx, curUw, e.uwReadSnap.cell, e.uwReadSnap.queries, !!e.exactFlowOnly, valueFlowMetaSig)) {
                if (trackMiss) recordHeapMiss('dom:__untracked_writes__', curUw, e.uwReadSnap.cell, null);
                continue;
              }
            }
            if (!matchSlotReadSnap(e.slotReadSnap, !!e.exactFlowOnly)) { if (trackMiss) missReason = 'slotDiff'; continue; }
            if (!heavyGuardsOk(e, false)) { if (trackMiss) recordGuardMiss(); continue; }
            return e;
          }
        }
        return null;
      };
      const fpHit = (km & 2016) ? (
        ((km & 32) ? matchFpBucket(calleeFn._summaryCache, getFpBaseKey(), false) : null) ||
        ((km & 64) ? matchFpBucket(calleeFn._summaryCache, getFpSiteKey(), false) : null) ||
        (activeForInKey && (km & 128) ? matchFpBucket(calleeFn._summaryCache, getFpSiteKeyNoFk(), false, null, true) : null) ||
        ((km & 256) ? matchFpBucket(calleeFn._summaryCache, getFpAnyPBaseKey(), true) : null) ||
        ((km & 512) ? matchFpBucket(calleeFn._summaryCache, getFpAnyPSiteKey(), true) : null) ||
        (activeForInKey && (km & 1024) ? matchFpBucket(calleeFn._summaryCache, getFpAnyPSiteKeyNoFk(), true, null, true) : null)
      ) : null;
      if (fpHit) {
        calleeResult = fpHit;
        cacheHit = true;
        hitKind = 'fp';
        isFpHit = true;
      }
      const tryStructLookup = (targetMap, extraOk, findLiveRfOpt) => {
        const pending = targetMap._pendingStructStores;
        if (pending && pending.length > 0) {
          targetMap._pendingStructStores = null;
          const mat = targetMap._materializeStruct;
          for (let pi = 0; pi < pending.length; pi++) mat(pending[pi]);
        }
        if (!targetMap._hasStructBucket) return null;
        const sc = getStructCanon();
        if (!sc) return null;
        let canonRemapMemo = null;
        let remappedFullCells = null;
        let remappedFieldCells = null;
        const getCanonRemappedCell = (ci, kind, fieldNames) => {
          const rawC = sc.canonCells[ci];
          if (!rawC) return rawC;
          if (!canonRemapMemo) canonRemapMemo = new Map();
          if (kind === 'field') {
            const fk = ci + '\0' + fieldNames.join('\x01');
            if (!remappedFieldCells) remappedFieldCells = new Map();
            else if (remappedFieldCells.has(fk)) return remappedFieldCells.get(fk);
            const rc = remapObjIdsInCellFields(rawC, fieldNames, sc.oidToCanon, canonRemapMemo);
            remappedFieldCells.set(fk, rc);
            return rc;
          }
          if (!remappedFullCells) remappedFullCells = new Array(sc.canonCells.length);
          else if (remappedFullCells[ci] !== undefined) return remappedFullCells[ci];
          const rc = remapObjIdsInCell(rawC, sc.oidToCanon, canonRemapMemo);
          remappedFullCells[ci] = rc;
          return rc;
        };
        const matchStructEntry = (e, checkProj, requireFkFree) => {
          if (requireFkFree && !e.forInKeyFree) return false;
          if (extraOk && !extraOk(e)) {
            if (trackMiss && !missReason) missReason = 'passMetaDiff';
            return false;
          }
          if (!cheapGuardsOk(e)) { if (trackMiss) recordGuardMiss(); return false; }
          if (!dynIdxSafeHit(e, sc)) { if (trackMiss) recordDynMiss(); return false; }
          if (checkProj && !pathProjOk(e)) { if (trackMiss) missReason = 'pathProjDiff'; return false; }
          if (!e.canonReadSpecs || e.canonReadSpecs.length !== sc.canonCells.length) {
            if (trackMiss && !missReason) missReason = 'structLenDiff';
            return false;
          }
          if (e.requiredSingBits) {
            const rsb = e.requiredSingBits;
            const csb = sc.canonSingBits;
            for (let ci = 0; ci < rsb.length; ci++) {
              if (rsb[ci] !== csb[ci]) {
                if (trackMiss && !missReason) missReason = 'structSingDiff';
                return false;
              }
            }
          }
          const fixedOids = e.fixedCanonOids || null;
          if (fixedOids) {
            for (let ci = 0; ci < sc.canonOids.length; ci++) {
              const fix = fixedOids[ci];
              if (fix !== null && sc.canonOids[ci] !== fix) {
                if (trackMiss && !missReason) {
                  missReason = 'structFixedOid';
                  if (needGuardDetail && !missDetail) missDetail = 'fixedOid:$A' + ci + ':' + fix + '!=' + sc.canonOids[ci] + ' (nCanon=' + sc.canonOids.length + ')';
                }
                return false;
              }
            }
          }
          if (e.mutatedCanonIndices) {
            const jEsc = ctx && ctx.opaque ? ctx.opaque.jsonEscapedObjIds : null;
            const jpEsc = ctx && ctx.opaque ? ctx.opaque.jsonOrProtoEscapedObjIds : null;
            if ((jEsc && jEsc.size > 0) || (jpEsc && jpEsc.size > 0)) {
              for (let mi = 0; mi < e.mutatedCanonIndices.length; mi++) {
                const mOid = sc.canonOids[e.mutatedCanonIndices[mi]];
                if ((jEsc && jEsc.has(mOid)) || (jpEsc && jpEsc.has(mOid))) {
                  if (trackMiss && !missReason) missReason = 'structMutJsonEsc';
                  return false;
                }
              }
            }
          }
          if (e.otherObjIdSets) {
            const sets = e.otherObjIdSets;
            for (let si = 0; si < sets.length; si++) {
              const s = sets[si];
              for (let ci = 0; ci < sc.canonOids.length; ci++) {
                if (fixedOids && fixedOids[ci] !== null) continue;
                if (s.has(sc.canonOids[ci])) {
                  if (trackMiss && !missReason) missReason = 'structOtherAlias';
                  return false;
                }
              }
            }
          }
          if (e.cutoffHeadSpecs) {
            if (!findLiveRfOpt) return false;
            for (let hi = 0; hi < e.cutoffHeadSpecs.length; hi++) {
              const ch = e.cutoffHeadSpecs[hi];
              const h = e.passMeta && e.passMeta.hitList ? e.passMeta.hitList[ch.rfIdx] : null;
              const liveRf = h ? findLiveRfOpt(h) : null;
              if (!liveRf || !liveRf.headFrame) return false;
              const curHeadHeap = liveRf.headFrame.rootHeap
                ? D.overlayWithoutReadLog(liveRf.headFrame.rootHeap) : null;
              let curC = curHeadHeap ? D.overlayGetRaw(curHeadHeap, sc.canonOids[ch.ci]) : undefined;
              if (ch.canonRemapped && curC) {
                if (!canonRemapMemo) canonRemapMemo = new Map();
                curC = remapObjIdsInCell(curC, sc.oidToCanon, canonRemapMemo);
                if (curC === UNMAPPABLE) {
                  if (trackMiss && !missReason) missReason = 'structCutoffHead';
                  return false;
                }
              }
              if (curC !== ch.cell && !D.cellsEquivalentForCache(curC, ch.cell)) {
                if (trackMiss && !missReason) missReason = 'structCutoffHead';
                return false;
              }
            }
          }
          for (let ci = 0; ci < sc.canonCells.length; ci++) {
            const spec = e.canonReadSpecs[ci];
            if (!spec) continue;
            const ca = spec.canonRemapped
              ? getCanonRemappedCell(ci, spec.kind, spec.fieldNames)
              : sc.canonCells[ci];
            if (ca === UNMAPPABLE) {
              if (trackMiss && !missReason) missReason = 'structCellDiff';
              return false;
            }
            const cb = spec.cell;
            if (ca !== cb) {
              const eq = spec.kind === 'field'
                ? D.cellsFieldsEquivForCache(ca, cb, spec.fieldNames, spec.auxMask)
                : D.cellsEquivalentForCache(ca, cb, spec.auxMask);
              if (!eq) {
                if (trackMiss) {
                  if (!missReason) missReason = 'structCellDiff';
                  if (needHeapDetail && !missDetail) {
                    missDetail = describeCellDiffForProfile(sc.canonOids[ci], ca, cb, spec.kind === 'field' ? spec.fieldNames : null);
                  }
                }
                return false;
              }
            }
          }
          const os = e.otherReadSnap;
          const oMasks = e.otherReadSnapAuxMasks || null;
          for (let si = 0; si < os.length; si += 2) {
            const curC = readCellCached(os[si]);
            const cabC = os[si + 1];
            const oAuxMask = oMasks ? oMasks[si >> 1] : D.AUX_META_ALL;
            if (curC !== cabC && !D.cellsEquivalentForCache(curC, cabC, oAuxMask)) {
              if (trackMiss) recordHeapMiss(os[si], curC, cabC, null);
              return false;
            }
          }
          const ofs = e.otherFieldReadSnap;
          if (ofs && ofs.length > 0) {
            for (let fi = 0; fi < ofs.length; fi += 4) {
              const curC = readCellCached(ofs[fi]);
              const cabC = ofs[fi + 1];
              if (curC !== cabC && !D.cellsFieldsEquivForCache(curC, cabC, ofs[fi + 2], ofs[fi + 3])) {
                if (trackMiss) recordHeapMiss(ofs[fi], curC, cabC, ofs[fi + 2]);
                return false;
              }
            }
          }
          if (e.uwReadSnap) {
            const curUw = readCellCached('dom:__untracked_writes__');
            if (!uwCellsEquivForQueries(ctx, curUw, e.uwReadSnap.cell, e.uwReadSnap.queries, false, valueFlowMetaSig)) {
              if (trackMiss) recordHeapMiss('dom:__untracked_writes__', curUw, e.uwReadSnap.cell, null);
              return false;
            }
          }
          if (!matchSlotReadSnap(e.slotReadSnap, false, e.slotReadSnapCanonRemapped ? sc.oidToCanon : null)) {
            if (trackMiss) missReason = 'slotDiff';
            return false;
          }
          if (!heavyGuardsOk(e, false, sc.canonOids)) {
            if (trackMiss) recordGuardMiss();
            return false;
          }
          return true;
        };
        const matchStructBucket = (bucket, checkProj, requireFkFree) => {
          if (!bucket) return null;
          if (!heapLookupCache) heapLookupCache = new Map();
          if (bucket.byCanon0) {
            for (const cSlot of bucket.byCanon0.values()) {
              if (cSlot.ci >= sc.canonCells.length) continue;
              const curC = cSlot.canonRemapped
                ? getCanonRemappedCell(cSlot.ci, cSlot.kind, cSlot.fieldNames)
                : sc.canonCells[cSlot.ci];
              if (curC === UNMAPPABLE) continue;
              const fp = cSlot.kind === 'field'
                ? D.cellFieldsCacheFingerprint(curC, cSlot.fieldNames, cSlot.auxMask)
                : D.cellCacheFingerprint(curC, cSlot.auxMask);
              const list = cSlot.fpMap.get(fp);
              if (!list) continue;
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchStructEntry(list[bi], checkProj, requireFkFree)) return list[bi];
              }
            }
          }
          if (bucket.empty) {
            for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
              if (matchStructEntry(bucket.empty[bi], checkProj, requireFkFree)) return bucket.empty[bi];
            }
          }
          return null;
        };
        let stHit = matchStructBucket(targetMap.get(sc.structKey), false, false) ||
          matchStructBucket(targetMap.get(sc.structAnyPKey), true, false);
        if (!stHit && targetMap._hasSiteStructBucket) {
          stHit = matchStructBucket(targetMap.get(sc.structSiteKey), false, false) ||
            (activeForInKey ? matchStructBucket(targetMap.get(sc.structSiteKeyNoFk), false, true) : null) ||
            matchStructBucket(targetMap.get(sc.structAnyPSiteKey), true, false) ||
            (activeForInKey ? matchStructBucket(targetMap.get(sc.structAnyPSiteKeyNoFk), true, true) : null);
        }
        if (!stHit) return null;
        if (stHit.structRemapIndices && stHit.structRemapIndices.length > 0) {
          const revMap = new Map();
          for (let ri = 0; ri < stHit.structRemapIndices.length; ri++) {
            const cIdx = stHit.structRemapIndices[ri];
            revMap.set('$A' + cIdx, sc.canonOids[cIdx]);
          }
          const rRet = stHit.returnValue ? remapObjIdsInVal(stHit.returnValue, revMap) : null;
          const rThr = stHit.thrownValue ? remapObjIdsInVal(stHit.thrownValue, revMap) : null;
          const rWP = remapObjIdsInPatchMap(stHit.writtenPatch, revMap);
          const rWFP = remapObjIdsInFieldPatchMap(stHit.writtenFieldPatch, revMap);
          if (rRet !== UNMAPPABLE && rThr !== UNMAPPABLE && rWP !== UNMAPPABLE && rWFP !== UNMAPPABLE) {
            return Object.assign({}, stHit, {
              returnValue: rRet,
              thrownValue: rThr,
              writtenHeapKeys: remapObjIdsInKeyList(stHit.writtenHeapKeys, revMap),
              deletedKeys: remapObjIdsInKeyList(stHit.deletedKeys, revMap),
              writtenPatch: rWP,
              writtenFieldPatch: rWFP,
            });
          }
          return null;
        }
        return stHit;
      };
      if (!cacheHit && (calleeFn._summaryCache._hasStructBucket || calleeFn._summaryCache._pendingStructStores)) {
        const stRes = tryStructLookup(calleeFn._summaryCache, null, null);
        if (stRes) {
          calleeResult = stRes;
          cacheHit = true;
          hitKind = 'struct';
          isFpHit = true;
          isStructHit = true;
        }
      }
      const pickPureSlot = (map, pKey, pAnyKey, extraOk) => {
        const tryOne = (e, checkProj) => {
          if (extraOk && !extraOk(e)) {
            if (trackMiss && !missReason) {
              missReason = 'passMetaDiff';
              if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
            }
            return false;
          }
          return checkSlotGuards(e, false, checkProj);
        };
        if (pKey) {
          const pv = map.get(pKey);
          if (Array.isArray(pv)) {
            for (let bi = pv.length - 1; bi >= 0; bi--) {
              if (tryOne(pv[bi], false)) return pv[bi];
            }
          } else if (pv && tryOne(pv, false)) {
            return pv;
          }
        }
        if (pAnyKey) {
          const pav = map.get(pAnyKey);
          if (Array.isArray(pav)) {
            for (let bi = pav.length - 1; bi >= 0; bi--) {
              if (tryOne(pav[bi], true)) return pav[bi];
            }
          } else if (pav && tryOne(pav, true)) {
            return pav;
          }
        }
        return null;
      };
      const tryAlphaLookup = (map, ac, extraOk) => {
        if (!ac) return null;
        let hit = null;
        let fp = false;
        if (ac.pureKey || ac.pureAnyPKey) {
          hit = pickPureSlot(map, ac.pureKey, ac.pureAnyPKey, extraOk);
        }
        if (!hit) {
          const afh = matchFpBucket(map, ac.fpBaseKey, false, extraOk) ||
            matchFpBucket(map, ac.fpSiteKey, false, extraOk) ||
            (activeForInKey ? matchFpBucket(map, ac.fpSiteKeyNoFk, false, extraOk, true) : null) ||
            matchFpBucket(map, ac.fpAnyPBaseKey, true, extraOk) ||
            matchFpBucket(map, ac.fpAnyPSiteKey, true, extraOk) ||
            (activeForInKey ? matchFpBucket(map, ac.fpAnyPSiteKeyNoFk, true, extraOk, true) : null);
          if (afh) { hit = afh; fp = true; }
        }
        return hit ? { entry: hit, isFp: fp, ac } : null;
      };
      const tryMaskedLookup = (map, extraOk) => {
        if (!canParamMask || !calleeFn._usedParamMasks || calleeFn._usedParamMasks.size === 0) return null;
        const siteSfxNoFk = '|cs=' + instr._id;
        const siteSfx = activeForInKey ? (siteSfxNoFk + '|fk=' + activeForInKey) : siteSfxNoFk;
        for (const maskStr of calleeFn._usedParamMasks) {
          const mArgsFp = buildMaskedArgsFp(maskStr);
          if (!mArgsFp) continue;
          const mEp = buildMaskedEpochKey(maskStr);
          const mPureKey = 'mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp;
          const mPureAnyPKey = 'mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp;
          const mpHit = pickPureSlot(map, mPureKey, mPureAnyPKey, extraOk);
          if (mpHit) return { entry: mpHit, isFp: false, isAlpha: false, ac: null };
          const mFpBase = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp;
          const mFpAnyP = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp;
          const mfh = matchFpBucket(map, mFpBase, false, extraOk) ||
            matchFpBucket(map, mFpBase + siteSfx, false, extraOk) ||
            (activeForInKey ? matchFpBucket(map, mFpBase + siteSfxNoFk, false, extraOk, true) : null) ||
            matchFpBucket(map, mFpAnyP, true, extraOk) ||
            matchFpBucket(map, mFpAnyP + siteSfx, true, extraOk) ||
            (activeForInKey ? matchFpBucket(map, mFpAnyP + siteSfxNoFk, true, extraOk, true) : null);
          if (mfh) return { entry: mfh, isFp: true, isAlpha: false, ac: null };
          if (calleeFn._hasAlphaCache && maskStr.indexOf('|') < 0) {
            const mac = buildAlphaCanonFor(maskStr, !extraArgsTag, mEp);
            const mah = tryAlphaLookup(map, mac, extraOk);
            if (mah) return { entry: mah.entry, isFp: mah.isFp, isAlpha: true, ac: mah.ac };
          }
        }
        return null;
      };
      if (!cacheHit && calleeFn._hasAlphaCache) {
        const ah = tryAlphaLookup(calleeFn._summaryCache, getAlphaCanon(), null);
        if (ah) {
          calleeResult = ah.entry;
          cacheHit = true;
          hitKind = ah.isFp ? 'alphaFp' : 'alphaPure';
          isFpHit = ah.isFp;
          isAlphaHit = true;
          hitAlphaCanon = ah.ac;
        }
      }
      if (!cacheHit && calleeFn._usedParamMasks && calleeFn._usedParamMasks.size > 0) {
        const mh = tryMaskedLookup(calleeFn._summaryCache, null);
        if (mh) {
          calleeResult = mh.entry;
          cacheHit = true;
          hitKind = mh.isAlpha ? 'maskedAlpha' : (mh.isFp ? 'maskedFp' : 'maskedPure');
          isFpHit = mh.isFp;
          isAlphaHit = mh.isAlpha;
          hitAlphaCanon = mh.ac;
        }
      }
      // Pass-scoped recursion cache: reuse summaries computed earlier in the
      // exact same active ancestor Tarski fixpoint pass(es), validated against
      // every ancestor frame whose funcId was invoked during the cached walk.
      if (!cacheHit && state.callStack && state.callStack.length > 0) {
        let activeRfSet = null;
        let curAncPass1Cutoff = null;
        const curTopInLoop = getCurTopInLoop();
        const findLiveRf = (h) => {
          for (let ai = 0; ai < state.callStack.length; ai++) {
            const af = state.callStack[ai];
            if (!af || !af.recFixpoint) continue;
            if (af.funcId === h.funcId && (af.argFnKey || '') === h.argFnKey &&
                (af.argBoolKey || '') === (h.argBoolKey || '')) {
              return af.recFixpoint;
            }
          }
          return null;
        };
        const passMetaOk = (entry) => {
          const pm = entry && entry.passMeta;
          if (!pm) { if (needPassDetail) lastPassFailDetail = 'noPassMeta'; return false; }
          if (pm.topInLoop !== null && pm.topInLoop !== curTopInLoop) {
            if (needPassDetail) lastPassFailDetail = 'topInLoop:' + pm.topInLoop + '->' + curTopInLoop;
            return false;
          }
          if (pm.ancPass1Cutoff) {
            if (curAncPass1Cutoff === null) {
              curAncPass1Cutoff = false;
              for (let ci = 0; ci < state.callStack.length; ci++) {
                const fr = state.callStack[ci];
                if (fr && fr.recFixpoint && fr.recFixpoint.pass === 1 && fr.recFixpoint.cutoffHit &&
                    (fr.recFixpoint.cutoffUsedRet || fr.recFixpoint.cutoffUsedArgObj)) {
                  curAncPass1Cutoff = true;
                  break;
                }
              }
            }
            if (!curAncPass1Cutoff) {
              if (needPassDetail) lastPassFailDetail = 'ancPass1Cutoff';
              return false;
            }
          }
          for (let hi = 0; hi < pm.hitList.length; hi++) {
            const h = pm.hitList[hi];
            const liveRf = findLiveRf(h);
            if (!liveRf || liveRf.pass !== h.pass || !!liveRf.topFallback !== !!h.topFallback ||
                liveRf.summary !== h.summary ||
                (liveRf.sccSummaries || null) !== (h.sccSummaries || null)) {
              if (needPassDetail) lastPassFailDetail = 'hitList:' + h.funcId + '(p' + h.pass + ')';
              return false;
            }
            const liveCount = liveRf.sccMembers ? liveRf.sccMembers.size : 0;
            const cachedCount = h.sccMemberCount || 0;
            if (liveCount !== cachedCount) {
              let sccConflict = !pm.calledFns;
              if (!sccConflict) {
                const liveMembers = liveRf.sccMembers;
                const cachedMembers = h.sccMembers;
                const hasPreciseKeys = !!(pm.calledMemberKeys || pm.calledUnknownMemberFns);
                const memberAffectsCalled = (mk) => {
                  const bar = mk.indexOf('|');
                  const mFid = bar >= 0 ? mk.slice(0, bar) : mk;
                  if (recMemberKey ? mk === recMemberKey : mFid === calleeFn.id) return true;
                  if (hasPreciseKeys) {
                    if (pm.calledMemberKeys && pm.calledMemberKeys.has(mk)) return true;
                    if (pm.calledUnknownMemberFns && pm.calledUnknownMemberFns.has(mFid)) return true;
                    return false;
                  }
                  return pm.calledFns.has(mFid);
                };
                if (liveMembers) {
                  for (const mk of liveMembers) {
                    if ((!cachedMembers || !cachedMembers.has(mk)) && memberAffectsCalled(mk)) { sccConflict = true; break; }
                  }
                }
                if (!sccConflict && cachedMembers) {
                  for (const mk of cachedMembers) {
                    if ((!liveMembers || !liveMembers.has(mk)) && memberAffectsCalled(mk)) { sccConflict = true; break; }
                  }
                }
              }
              if (sccConflict) {
                if (needPassDetail) lastPassFailDetail = 'hitList:' + h.funcId + '(p' + h.pass + ')';
                return false;
              }
            }
          }
          if (pm.siteCtxSuffix !== null) {
            const curSiteCtx = getSiteCtxCached(pm.siteAllocDepthFns, pm.siteCtxFlags);
            if (pm.siteCtxSuffix !== curSiteCtx) {
              if (needPassDetail) lastPassFailDetail = 'siteCtxSuffix:' + pm.siteCtxSuffix + '->' + curSiteCtx;
              return false;
            }
          }
          if (pm.forInKey !== undefined && pm.forInKey !== activeForInKey) {
            if (needPassDetail) lastPassFailDetail = 'forInKey:' + String(pm.forInKey) + '->' + String(activeForInKey);
            return false;
          }
          if (pm.calledFns && pm.calledFns.size > 0) {
            const rhSet = entry.rootHeapUsedFns;
            const rfSet = entry.recFpUsedFns;
            for (const [fid, reqSigs] of pm.ancFrameSigs) {
              const incRh = !!(rhSet && rhSet.has(fid));
              const incRhFull = !!(incRh && rhSet.has('full:' + fid));
              const incRf = !!(rfSet && rfSet.has(fid));
              const firstOnly = !!(pm.firstAncOnlyFns && pm.firstAncOnlyFns.has(fid));
              let idx = 0;
              let seenRh = false;
              for (let si = 0; si < state.callStack.length; si++) {
                const sf = state.callStack[si];
                if (sf && sf.funcId === fid) {
                  const isFirstRh = !seenRh && !!sf.rootHeap;
                  if (isFirstRh) seenRh = true;
                  const curSig = idx < reqSigs.length
                    ? recFrameSig(ctx, sf, incRh && isFirstRh, incRf, incRh && !isFirstRh, incRhFull)
                    : null;
                  if (idx >= reqSigs.length || curSig !== reqSigs[idx]) {
                    if (needPassDetail) {
                      if (idx >= reqSigs.length) {
                        lastPassFailDetail = 'ancFrameSig:' + fid + '[' + idx + '>=len]';
                      } else {
                        const pa = reqSigs[idx].split('|');
                        const pb = curSig.split('|');
                        let df = '';
                        for (let di = 0; di < Math.max(pa.length, pb.length); di++) {
                          if (pa[di] !== pb[di]) {
                            df = '#' + di + ':' + (pa[di] || '').slice(0, 60) + '->' + (pb[di] || '').slice(0, 60);
                            break;
                          }
                        }
                        lastPassFailDetail = 'ancFrameSig:' + fid + '[' + idx + ']:' + df;
                      }
                    }
                    return false;
                  }
                  idx++;
                  if (firstOnly) break;
                }
              }
              if (idx !== reqSigs.length) {
                if (needPassDetail) lastPassFailDetail = 'ancFrameCount:' + fid;
                return false;
              }
            }
            const ncMap = entry.nonCutoffStructFps;
            if (ncMap && ncMap.size > 0) {
              for (const [fid, ncSet] of ncMap) {
                if (rfSet && rfSet.has(fid)) continue;
                for (let si = 0; si < state.callStack.length; si++) {
                  const sf = state.callStack[si];
                  if (!sf || sf.funcId !== fid) continue;
                  const sfps = D.frameStructFps(sf);
                  if (ncSet.has('f:' + sfps.full) || (sf.widenedRec && ncSet.has('p:' + sfps.noCaps))) {
                    if (needPassDetail) lastPassFailDetail = 'nonCutoffStructFp:' + fid;
                    return false;
                  }
                }
              }
            }
            for (let si = 0; si < state.callStack.length; si++) {
              const sf = state.callStack[si];
              if (sf && pm.calledFns.has(sf.funcId) && !pm.ancFrameSigs.has(sf.funcId)) {
                if (needPassDetail) lastPassFailDetail = 'extraAnc:' + sf.funcId;
                return false;
              }
            }
          }
          return true;
        };
        const pickPassSlot = (val, checkProj) => {
          if (!val) return null;
          if (Array.isArray(val)) {
            for (let bi = val.length - 1; bi >= 0; bi--) {
              const e = val[bi];
              if (!passMetaOk(e)) {
                if (trackMiss && !missReason) {
                  missReason = 'passMetaDiff';
                  if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
                }
                continue;
              }
              if (checkSlotGuards(e, true, checkProj)) return e;
            }
            return null;
          }
          if (!passMetaOk(val)) {
            if (trackMiss && !missReason) {
              missReason = 'passMetaDiff';
              if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
            }
            return null;
          }
          return checkSlotGuards(val, true, checkProj) ? val : null;
        };
        for (let ci = state.callStack.length - 1; ci >= 0 && !cacheHit; ci--) {
          const rf = state.callStack[ci] && state.callStack[ci].recFixpoint;
          if (!rf || !rf.passCache || rf.passCache.size === 0) continue;
          const pcMap = rf.passCache.get(calleeFn.id);
          if (!pcMap || pcMap.size === 0) continue;
          if (!activeRfSet) {
            activeRfSet = new Set();
            for (let ai = 0; ai < state.callStack.length; ai++) {
              const arf = state.callStack[ai] && state.callStack[ai].recFixpoint;
              if (arf) activeRfSet.add(arf);
            }
          }
          if (trackMiss && missReason === 'cold') missReason = null;
          let pcHit = null;
          let pcKind = null;
          let pcFp = false;
          let pcStruct = false;
          let pcAlpha = false;
          let pcAc = null;
          const pkm = pcMap._keyMask || 0;
          if (hasPureKeys && (pkm & 3)) {
            pcHit = ((pkm & 1) ? pickPassSlot(pcMap.get(getPureCacheKey()), false) : null) ||
              ((pkm & 2) ? pickPassSlot(pcMap.get(getPureAnyPathKey()), true) : null);
            if (pcHit) pcKind = 'passCache:pure';
          }
          if (!pcHit && (pkm & 28)) {
            pcHit = ((pkm & 4) ? pickPassSlot(pcMap.get(getBaseCacheKey()), false) : null) ||
              ((pkm & 8) ? pickPassSlot(pcMap.get(getSiteCacheKey()), false) : null) ||
              (activeForInKey && (pkm & 16) ? pickPassSlot(pcMap.get(getSiteCacheKeyNoFk()), false) : null);
            if (pcHit) pcKind = 'passCache:exact';
          }
          if (!pcHit && (pkm & 2016)) {
            const fh = ((pkm & 32) ? matchFpBucket(pcMap, getFpBaseKey(), false, passMetaOk) : null) ||
              ((pkm & 64) ? matchFpBucket(pcMap, getFpSiteKey(), false, passMetaOk) : null) ||
              (activeForInKey && (pkm & 128) ? matchFpBucket(pcMap, getFpSiteKeyNoFk(), false, passMetaOk, true) : null) ||
              ((pkm & 256) ? matchFpBucket(pcMap, getFpAnyPBaseKey(), true, passMetaOk) : null) ||
              ((pkm & 512) ? matchFpBucket(pcMap, getFpAnyPSiteKey(), true, passMetaOk) : null) ||
              (activeForInKey && (pkm & 1024) ? matchFpBucket(pcMap, getFpAnyPSiteKeyNoFk(), true, passMetaOk, true) : null);
            if (fh) { pcHit = fh; pcFp = true; pcKind = 'passCache:fp'; }
          }
          if (!pcHit && (pcMap._hasStructBucket || pcMap._pendingStructStores)) {
            const sh = tryStructLookup(pcMap, passMetaOk, findLiveRf);
            if (sh) { pcHit = sh; pcFp = true; pcStruct = true; pcKind = 'passCache:struct'; }
          }
          if (!pcHit && calleeFn._hasAlphaCache) {
            const ah = tryAlphaLookup(pcMap, getAlphaCanon(), passMetaOk);
            if (ah) { pcHit = ah.entry; pcFp = ah.isFp; pcAlpha = true; pcAc = ah.ac; pcKind = 'passCache:alpha'; }
          }
          if (!pcHit && calleeFn._usedParamMasks && calleeFn._usedParamMasks.size > 0) {
            const mh = tryMaskedLookup(pcMap, passMetaOk);
            if (mh) { pcHit = mh.entry; pcFp = mh.isFp; pcAlpha = mh.isAlpha; pcAc = mh.ac; pcKind = mh.isAlpha ? 'passCache:maskedAlpha' : 'passCache:masked'; }
          }
          if (pcHit) {
            calleeResult = pcHit;
            cacheHit = true;
            hitKind = pcKind;
            isFpHit = pcFp;
            isStructHit = pcStruct;
            isAlphaHit = pcAlpha;
            hitAlphaCanon = pcAc;
            const hitList = pcHit.passMeta.hitList;
            for (let hi = 0; hi < hitList.length; hi++) {
              const h = hitList[hi];
              const liveRf = findLiveRf(h);
              if (!liveRf) continue;
              if (h.cutoffInc) {
                liveRf.cutoffCount++;
                if (h.flags) {
                  if (h.flags.hit) liveRf.cutoffHit = true;
                  if (h.flags.usedRet) liveRf.cutoffUsedRet = true;
                  if (h.flags.usedArgObj) liveRf.cutoffUsedArgObj = true;
                  if (h.flags.sccMemberAdded) liveRf.sccMemberAddedThisPass = true;
                }
              }
              if (h.obsInc && (h.obsSnap || h.sccObsSnap)) {
                if (liveRf !== h.rf || liveRf.pass !== h.pass) {
                  if (h.obsSnap) mergeRecPassObs(liveRf.obs, h.obsSnap, ctx.typeDB);
                  if (h.sccObsSnap) {
                    if (!liveRf.sccMembers) liveRf.sccMembers = new Set();
                    for (const [mk, mSnap] of h.sccObsSnap) {
                      if (!liveRf.sccMembers.has(mk)) {
                        liveRf.sccMembers.add(mk);
                        liveRf.sccMemberAddedThisPass = true;
                      }
                      mergeRecPassObs(getOrCreateSccObs(liveRf, mk), mSnap, ctx.typeDB);
                    }
                  }
                }
                liveRf.obsCount = (liveRf.obsCount || 0) + 1;
              }
            }
          }
        }
      }
    }
    if (!cacheHit && trackMiss && !missReason) missReason = 'argsOrPathMiss';
  } else if (trackMiss && !missReason) {
    missReason = 'ineligible';
  }
  if (ctx && ctx.profiler) {
    if (cacheHit) profilerRecordSummaryHit(ctx.profiler, calleeFn, hitKind);
    else profilerRecordSummaryMiss(ctx.profiler, calleeFn, missReason, { argsFp: cacheArgsFp, epochKey, pathKey, siteId: instr._id, forInKey: activeForInKey || null, heapTag: getHeapTag() }, missDetail);
  }
  if (cacheHit) {
    if (ctx && ctx.alloc && ctx.alloc.fnMintedSkIds && calleeFn && calleeFn.id) {
      const mintedSks = ctx.alloc.fnMintedSkIds.get(calleeFn.id);
      if (mintedSks && mintedSks.size > 0) {
        for (const msk of mintedSks) ctx.alloc.multiSingletonKeyIds.add(msk);
      }
    }
    if (calleeResult && calleeResult.requiredPromiseEpoch !== undefined && ctx && ctx.frame) {
      ctx.frame.observedPromiseBox = true;
    }
    if (calleeResult && calleeResult.observedSingletonId && ctx && ctx.frame) {
      ctx.frame.observedSingletonId = true;
    }
    if (calleeResult && calleeResult.exactFlowOnly && calleeResult.emittedFlows && replayCachedTaintFlows) {
      replayCachedTaintFlows(ctx, calleeResult.emittedFlows, callerPath, loc);
    }
    if (calleeResult && calleeResult.requiredJobKey !== undefined) {
      GEN.noteSourceRead(ctx);
    }
    if (calleeResult && !calleeResult.forInKeyFree && ctx && ctx.epochs) {
      ctx.epochs.forInKeyUsed = (ctx.epochs.forInKeyUsed || 0) + 1;
    }
    if (calleeResult && calleeResult.hasSideOutputs && ctx && ctx.epochs) {
      ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    }
    if (calleeResult && calleeResult.obsReplayList && calleeResult.obsReplayList.length > 0 &&
        state.callStack && state.callStack.length > 0) {
      const obsList = calleeResult.obsReplayList;
      for (let oi = 0; oi < obsList.length; oi++) {
        const h = obsList[oi];
        if (!h.obsInc || (!h.obsSnap && !h.sccObsSnap)) continue;
        let liveRf = null;
        for (let ai = 0; ai < state.callStack.length; ai++) {
          const af = state.callStack[ai];
          if (af && af.recFixpoint && af.funcId === h.funcId &&
              (af.argFnKey || '') === h.argFnKey &&
              (af.argBoolKey || '') === (h.argBoolKey || '')) {
            liveRf = af.recFixpoint;
            break;
          }
        }
        if (!liveRf) continue;
        if (liveRf !== h.rf || liveRf.pass !== h.pass) {
          if (h.obsSnap) mergeRecPassObs(liveRf.obs, h.obsSnap, ctx.typeDB);
          if (h.sccObsSnap) {
            if (!liveRf.sccMembers) liveRf.sccMembers = new Set();
            for (const [mk, mSnap] of h.sccObsSnap) {
              if (!liveRf.sccMembers.has(mk)) {
                liveRf.sccMembers.add(mk);
                liveRf.sccMemberAddedThisPass = true;
              }
              mergeRecPassObs(getOrCreateSccObs(liveRf, mk), mSnap, ctx.typeDB);
            }
          }
        }
        liveRf.obsCount = (liveRf.obsCount || 0) + 1;
      }
    }
    if (isAlphaHit && hitAlphaCanon && calleeResult &&
        (calleeResult.alphaRetRenamed || calleeResult.alphaSplitRenamed ||
         calleeResult.alphaPatchRenamed || calleeResult.alphaThrownRenamed)) {
      const revMap = new Map();
      for (let ai = 0; ai < hitAlphaCanon.idxToSym.length; ai++) {
        revMap.set('$ALPHA_' + ai + '$', hitAlphaCanon.idxToSym[ai]);
      }
      if (Array.isArray(calleeResult.alphaDerivedSpecs) && allocChildSym && parentScopeFromSym) {
        for (let di = 0; di < calleeResult.alphaDerivedSpecs.length; di++) {
          const spec = calleeResult.alphaDerivedSpecs[di];
          let cur = hitAlphaCanon.idxToSym[spec.rootIdx];
          if (!cur) continue;
          const scope = parentScopeFromSym(ctx, cur);
          for (let si = 0; si < spec.steps.length; si++) {
            const st = spec.steps[si];
            const childSym = allocChildSym(
              ctx, cur + '.' + st.prop, cur, st.prop, scope,
              st.jsonEncoded ? { jsonEncoded: true } : undefined
            );
            cur = childSym.symName;
          }
          revMap.set(spec.placeholder, cur);
        }
      }
      const nextRet = calleeResult.alphaRetRenamed
        ? renameValFormulas(calleeResult.returnValue, revMap, false, ctx.typeDB)
        : calleeResult.returnValue;
      const nextWP = calleeResult.alphaPatchRenamed
        ? renamePatchFormulas(calleeResult.writtenPatch, revMap, ctx.typeDB)
        : calleeResult.writtenPatch;
      const nextWFP = calleeResult.alphaPatchRenamed
        ? renameFieldPatchFormulas(calleeResult.writtenFieldPatch, revMap, ctx.typeDB)
        : calleeResult.writtenFieldPatch;
      const nextTV = calleeResult.alphaThrownRenamed
        ? renameValFormulas(calleeResult.thrownValue, revMap, false, ctx.typeDB)
        : calleeResult.thrownValue;
      const nextTP = calleeResult.alphaThrownRenamed
        ? renamePatchFormulas(calleeResult.thrownPatch, revMap, ctx.typeDB)
        : calleeResult.thrownPatch;
      const nextTFP = calleeResult.alphaThrownRenamed
        ? renameFieldPatchFormulas(calleeResult.thrownFieldPatch, revMap, ctx.typeDB)
        : calleeResult.thrownFieldPatch;
      let nextSplits = calleeResult.splitSummaries;
      if ((calleeResult.alphaSplitRenamed || calleeResult.alphaPatchRenamed) && Array.isArray(calleeResult.splitSummaries)) {
        nextSplits = calleeResult.splitSummaries.map((sb) => {
          let nextPn = sb.paramNarrowings;
          if (calleeResult.alphaSplitRenamed && Array.isArray(sb.paramNarrowings)) {
            nextPn = sb.paramNarrowings.map(pn => ({ pi: pn.pi, val: renameValFormulas(pn.val, revMap, false, ctx.typeDB) }));
          }
          let nextCn = sb.capNarrowings;
          if (calleeResult.alphaSplitRenamed && Array.isArray(sb.capNarrowings)) {
            nextCn = sb.capNarrowings.map(cn => ({ slotKey: cn.slotKey, val: renameValFormulas(cn.val, revMap, false, ctx.typeDB) }));
          }
          return Object.assign({}, sb, {
            value: calleeResult.alphaSplitRenamed ? renameValFormulas(sb.value, revMap, false, ctx.typeDB) : sb.value,
            param0: (calleeResult.alphaSplitRenamed && sb.param0) ? renameValFormulas(sb.param0, revMap, false, ctx.typeDB) : sb.param0,
            pathDelta: (calleeResult.alphaSplitRenamed && sb.pathDelta) ? SMT.renameSymbols(sb.pathDelta, revMap) : sb.pathDelta,
            paramNarrowings: nextPn,
            capNarrowings: nextCn,
            writtenPatch: calleeResult.alphaPatchRenamed ? renamePatchFormulas(sb.writtenPatch, revMap, ctx.typeDB) : sb.writtenPatch,
            writtenFieldPatch: calleeResult.alphaPatchRenamed ? renameFieldPatchFormulas(sb.writtenFieldPatch, revMap, ctx.typeDB) : sb.writtenFieldPatch,
          });
        });
      }
      calleeResult = Object.assign({}, calleeResult, {
        returnValue: nextRet,
        writtenPatch: nextWP,
        writtenFieldPatch: nextWFP,
        thrownValue: nextTV,
        thrownPatch: nextTP,
        thrownFieldPatch: nextTFP,
        splitSummaries: nextSplits,
      });
    }
    if (calleeResult && calleeResult.returnedRawThis && thisValue) {
      let nextSplits = calleeResult.splitSummaries;
      if (Array.isArray(nextSplits)) {
        nextSplits = nextSplits.map(sb =>
          (sb && sb.value === null) ? Object.assign({}, sb, { value: thisValue }) : sb
        );
      }
      calleeResult = Object.assign({}, calleeResult, {
        returnValue: thisValue,
        splitSummaries: nextSplits,
      });
    }
    if (parentCalledFns && calleeResult && calleeResult.calledFns) {
      for (const fid of calleeResult.calledFns) parentCalledFns.add(fid);
    }
    if (parentCalledMemberKeys && calleeResult && calleeResult.calledMemberKeys) {
      for (const mk of calleeResult.calledMemberKeys) parentCalledMemberKeys.add(mk);
    }
    if (parentCalledUnknownMemberFns && calleeResult && calleeResult.calledUnknownMemberFns) {
      for (const fid of calleeResult.calledUnknownMemberFns) parentCalledUnknownMemberFns.add(fid);
    }
    if (parentRootHeapUsedFns && calleeResult && calleeResult.rootHeapUsedFns) {
      for (const fid of calleeResult.rootHeapUsedFns) parentRootHeapUsedFns.add(fid);
    }
    if (parentRecFpUsedFns && calleeResult && calleeResult.recFpUsedFns) {
      for (const fid of calleeResult.recFpUsedFns) parentRecFpUsedFns.add(fid);
    }
    if (parentNonCutoffStructFps && calleeResult && calleeResult.nonCutoffStructFps) {
      for (const [fid, ncSet] of calleeResult.nonCutoffStructFps) {
        let pSet = parentNonCutoffStructFps.get(fid);
        if (!pSet) { pSet = new Set(); parentNonCutoffStructFps.set(fid, pSet); }
        for (const fp of ncSet) pSet.add(fp);
      }
    }
    if (parentExtraAncNeededFns && calleeResult) {
      if (calleeResult.extraAncNeededFns) {
        for (const fid of calleeResult.extraAncNeededFns) parentExtraAncNeededFns.add(fid);
      }
      if (calleeResult.nonCutoffStructFps) {
        for (const fid of calleeResult.nonCutoffStructFps.keys()) parentExtraAncNeededFns.add(fid);
      }
      if (calleeResult.passMeta && calleeResult.passMeta.ancFrameSigs) {
        const fao = calleeResult.passMeta.firstAncOnlyFns;
        for (const fid of calleeResult.passMeta.ancFrameSigs.keys()) {
          if (!fao || !fao.has(fid)) parentExtraAncNeededFns.add(fid);
        }
      }
    }
    if (calleeResult && calleeResult.mutatedRefinements && ctx.gens.hasRefinements) {
      if (calleeResult.mutatedRefinements === 'obj') {
        GEN.markObjHeapMutated(ctx);
      } else {
        ctx.epochs.mutCount = (ctx.epochs.mutCount || 0) + 1;
      }
    }
    if (parentBranchTestSyms && calleeResult) {
      if (calleeResult.testedSyms) {
        for (const sn of calleeResult.testedSyms) parentBranchTestSyms.add(sn);
      }
      if (isAlphaHit && hitAlphaCanon && calleeResult.testedAlphaIndices) {
        for (let ti = 0; ti < calleeResult.testedAlphaIndices.length; ti++) {
          const mapped = hitAlphaCanon.idxToSym[calleeResult.testedAlphaIndices[ti]];
          if (mapped) parentBranchTestSyms.add(mapped);
        }
      }
    }
    if (parentReadLog !== undefined) {
      const markParentFull = (cid, auxMask) => {
        parentReadLog.add(cid);
        if (parentReadLog._full) parentReadLog._full.add(cid);
        const effMask = auxMask === undefined ? D.AUX_META_ALL : auxMask;
        if (effMask && parentReadLog._auxMeta) {
          const prev = parentReadLog._auxMeta.get(cid) || 0;
          if ((prev | effMask) !== prev) parentReadLog._auxMeta.set(cid, prev | effMask);
        }
      };
      const markParentFields = (cid, fieldNames, auxMask) => {
        parentReadLog.add(cid);
        if (auxMask && parentReadLog._auxMeta) {
          const prev = parentReadLog._auxMeta.get(cid) || 0;
          if ((prev | auxMask) !== prev) parentReadLog._auxMeta.set(cid, prev | auxMask);
        }
        if (!parentReadLog._full || parentReadLog._full.has(cid)) return;
        const parentBso = ctx && ctx.frame && ctx.frame.blockStrongOverwritten;
        let fset = parentReadLog._fields.get(cid);
        if (!fset) {
          fset = new Set();
          parentReadLog._fields.set(cid, fset);
        }
        for (let fi = 0; fi < fieldNames.length; fi++) {
          if (parentBso && parentBso.has(cid + '\x00' + fieldNames[fi])) continue;
          fset.add(fieldNames[fi]);
        }
      };
      const markParentUw = (uwSnap) => {
        if (!uwSnap || !Array.isArray(uwSnap.queries) || uwSnap.queries.length === 0) return;
        parentReadLog.add('dom:__untracked_writes__');
        if (parentReadLog._full && parentReadLog._full.has('dom:__untracked_writes__')) return;
        if (!parentReadLog._uwQueries) {
          parentReadLog._uwQueries = [];
          parentReadLog._uwQueryKeys = new Set();
        }
        for (let ui = 0; ui < uwSnap.queries.length; ui++) {
          const q = uwSnap.queries[ui];
          const dk = q && q.dedupKey;
          if (dk) {
            if (parentReadLog._uwQueryKeys.has(dk)) continue;
            parentReadLog._uwQueryKeys.add(dk);
          }
          parentReadLog._uwQueries.push(q);
        }
      };
      const markParentUwWrites = (delta) => {
        if (!delta || !delta.isUwDelta || !Array.isArray(delta.entries) || delta.entries.length === 0) return;
        if (!parentReadLog._uwWrites) parentReadLog._uwWrites = new Map();
        for (let ui = 0; ui < delta.entries.length; ui++) {
          const e = delta.entries[ui];
          if (!e || !e.hasVal) continue;
          const prev = parentReadLog._uwWrites.get(e.key);
          if (!prev) {
            parentReadLog._uwWrites.set(e.key, { val: e.val, keyMeta: e.keyMeta });
          } else {
            const nextV = prev.val === e.val ? prev.val : D.join(prev.val, e.val, ctx.typeDB);
            const nextK = prev.keyMeta === e.keyMeta
              ? prev.keyMeta
              : (prev.keyMeta && e.keyMeta ? D.join(prev.keyMeta, e.keyMeta, ctx.typeDB) : (prev.keyMeta || e.keyMeta));
            if (nextV !== prev.val || nextK !== prev.keyMeta) {
              parentReadLog._uwWrites.set(e.key, { val: nextV, keyMeta: nextK });
            }
          }
        }
      };
      const hitStructCanon = isStructHit ? getStructCanon() : null;
      if (isStructHit && hitStructCanon) {
        const specs = calleeResult.canonReadSpecs;
        for (let ci = 0; ci < hitStructCanon.canonOids.length; ci++) {
          const spec = specs ? specs[ci] : null;
          if (!spec) continue;
          if (spec.kind === 'field') markParentFields(hitStructCanon.canonOids[ci], spec.fieldNames, spec.auxMask);
          else markParentFull(hitStructCanon.canonOids[ci], spec.auxMask);
        }
        const os = calleeResult.otherReadSnap;
        const oMasks = calleeResult.otherReadSnapAuxMasks || null;
        if (os) {
          for (let si = 0; si < os.length; si += 2) {
            markParentFull(os[si], oMasks ? oMasks[si >> 1] : D.AUX_META_ALL);
          }
        }
        const ofs = calleeResult.otherFieldReadSnap;
        if (ofs) {
          for (let fi = 0; fi < ofs.length; fi += 4) markParentFields(ofs[fi], ofs[fi + 2], ofs[fi + 3]);
        }
        if (calleeResult.uwReadSnap) markParentUw(calleeResult.uwReadSnap);
      } else if (calleeResult.readSnap || calleeResult.fieldReadSnap || calleeResult.uwReadSnap) {
        if (calleeResult.readSnap) {
          const rMasks = calleeResult.readSnapAuxMasks || null;
          for (let si = 0; si < calleeResult.readSnap.length; si += 2) {
            markParentFull(calleeResult.readSnap[si], rMasks ? rMasks[si >> 1] : D.AUX_META_ALL);
          }
        }
        if (calleeResult.fieldReadSnap) {
          for (let fi = 0; fi < calleeResult.fieldReadSnap.length; fi += 4) {
            markParentFields(calleeResult.fieldReadSnap[fi], calleeResult.fieldReadSnap[fi + 2], calleeResult.fieldReadSnap[fi + 3]);
          }
        }
        if (calleeResult.uwReadSnap) markParentUw(calleeResult.uwReadSnap);
      } else if (!calleeResult.isPureHit) {
        parentReadLog._fullScan = true;
      }
      const markParentArrPushWrites = (fPatch) => {
        if (!fPatch || fPatch.size === 0) return;
        for (const [oid, delta] of fPatch) {
          if (!delta || !delta.isArrPushDelta || !Array.isArray(delta.entries) || delta.entries.length < 1) continue;
          const pv = delta.entries[0] && delta.entries[0].val;
          if (!pv) continue;
          if (!parentReadLog._arrPushWrites) parentReadLog._arrPushWrites = new Map();
          const prev = parentReadLog._arrPushWrites.get(oid);
          if (!prev) {
            parentReadLog._arrPushWrites.set(oid, { oldLo: delta.oldLo, pushedVal: pv });
          } else {
            const nextLo = delta.oldLo < prev.oldLo ? delta.oldLo : prev.oldLo;
            const nextV = prev.pushedVal === pv ? prev.pushedVal : D.join(prev.pushedVal, pv, ctx.typeDB);
            if (nextLo !== prev.oldLo || nextV !== prev.pushedVal) {
              parentReadLog._arrPushWrites.set(oid, { oldLo: nextLo, pushedVal: nextV });
            }
          }
        }
      };
      if (calleeResult.writtenFieldPatch) {
        markParentUwWrites(calleeResult.writtenFieldPatch.get('dom:__untracked_writes__'));
        markParentArrPushWrites(calleeResult.writtenFieldPatch);
      }
      if (calleeResult.thrownFieldPatch) {
        markParentUwWrites(calleeResult.thrownFieldPatch.get('dom:__untracked_writes__'));
        markParentArrPushWrites(calleeResult.thrownFieldPatch);
      }
      if (calleeResult.splitSummaries) {
        for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
          const sb = calleeResult.splitSummaries[bi];
          if (sb && sb.writtenFieldPatch) {
            markParentUwWrites(sb.writtenFieldPatch.get('dom:__untracked_writes__'));
            markParentArrPushWrites(sb.writtenFieldPatch);
          }
        }
      }
      if (calleeResult.recencyJoinChecks && calleeResult.recencyJoinChecks.length > 0) {
        const collectRecSummary = (oid) => {
          let acc = null;
          const addFrom = (fp) => {
            if (!fp) return;
            const d = fp.get(oid);
            if (d && d.isRecencyJoinDelta && d.summaryCell) {
              acc = acc ? D.joinObject(acc, d.summaryCell, null, null, { typeDB: ctx.typeDB }, D.join) : d.summaryCell;
            }
          };
          addFrom(calleeResult.writtenFieldPatch);
          addFrom(calleeResult.thrownFieldPatch);
          if (calleeResult.splitSummaries) {
            for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
              addFrom(calleeResult.splitSummaries[bi] && calleeResult.splitSummaries[bi].writtenFieldPatch);
            }
          }
          return acc;
        };
        for (let ri = 0; ri < calleeResult.recencyJoinChecks.length; ri += 2) {
          const rawOid = calleeResult.recencyJoinChecks[ri];
          const isFreshOk = typeof rawOid === 'string' && rawOid.charCodeAt(0) === 2;
          const oid = isFreshOk ? rawOid.slice(1) : rawOid;
          const allocFnId = calleeResult.recencyJoinChecks[ri + 1];
          const sc = collectRecSummary(oid);
          const parentAlreadyRead = !!(
            (parentReadLog._full && parentReadLog._full.has(oid)) ||
            (parentReadLog._fields && parentReadLog._fields.has(oid))
          );
          parentReadLog.add(oid);
          if (parentAlreadyRead || !sc || (isFreshOk && D.overlayGetRaw(rawPreCallHeap, oid) === undefined)) {
            if (parentReadLog._full) parentReadLog._full.add(oid);
          } else {
            if (!parentReadLog._recencyJoinWrites) parentReadLog._recencyJoinWrites = new Map();
            const prev = parentReadLog._recencyJoinWrites.get(oid);
            if (!prev) {
              parentReadLog._recencyJoinWrites.set(oid, { byPostCell: null, exitSummaryCell: sc, allocFnId: allocFnId || null });
            } else {
              const merged = prev.exitSummaryCell
                ? D.joinObject(prev.exitSummaryCell, sc, null, null, { typeDB: ctx.typeDB }, D.join)
                : sc;
              parentReadLog._recencyJoinWrites.set(oid, { byPostCell: null, exitSummaryCell: merged, allocFnId: prev.allocFnId || allocFnId || null });
            }
          }
        }
      }
      if (calleeResult.saveOnlyFieldChecks && calleeResult.saveOnlyFieldChecks.length > 0) {
        const parentBso = ctx && ctx.frame && ctx.frame.blockStrongOverwritten;
        for (let si = 0; si < calleeResult.saveOnlyFieldChecks.length; si += 2) {
          const cid = calleeResult.saveOnlyFieldChecks[si];
          const fk = calleeResult.saveOnlyFieldChecks[si + 1];
          if (parentReadLog._full && parentReadLog._full.has(cid)) continue;
          parentReadLog.add(cid);
          if (parentReadLog._fields && !parentReadLog._fields.has(cid)) {
            parentReadLog._fields.set(cid, new Set());
          }
          if (parentBso && parentBso.has(cid + '\x00' + fk)) continue;
          if (!parentReadLog._saveOnlyFields) parentReadLog._saveOnlyFields = new Map();
          let dstSo = parentReadLog._saveOnlyFields.get(cid);
          if (!dstSo) { dstSo = new Set(); parentReadLog._saveOnlyFields.set(cid, dstSo); }
          dstSo.add(fk);
        }
      }
    }
    if (parentSlotReadLog && calleeResult.slotReadSnap && calleeResult.slotReadSnap.length > 0) {
      const ck = getCallerCapturedKeys();
      const ss = calleeResult.slotReadSnap;
      for (let si = 0; si < ss.length; si += 2) {
        if (!callerShadowsLiveSlot(state, callerLiveBindings, callerFinalSlots, ck, ss[si])) {
          parentSlotReadLog.add(ss[si]);
        }
      }
    }
    if (calleeResult.deadGcObjIds && calleeResult.deadGcObjIds.length > 0) {
      if (!ctx.frame.deadGcObjIds) ctx.frame.deadGcObjIds = new Set();
      for (let di = 0; di < calleeResult.deadGcObjIds.length; di++) {
        const doid = calleeResult.deadGcObjIds[di];
        ctx.frame.deadGcObjIds.add(doid);
        if (parentReadLog !== undefined && !parentReadLog.has(doid) &&
            calleeResult.freshWriteKeys && calleeResult.freshWriteKeys.has(doid)) {
          if (!parentReadLog._freshAllocs) parentReadLog._freshAllocs = new Set();
          parentReadLog._freshAllocs.add(doid);
        }
      }
    }
    if (calleeResult.unaliasedObjIds && calleeResult.unaliasedObjIds.length > 0) {
      if (!ctx.frame.unaliasedObjIds) ctx.frame.unaliasedObjIds = new Set();
      for (let ui = 0; ui < calleeResult.unaliasedObjIds.length; ui++) {
        ctx.frame.unaliasedObjIds.add(calleeResult.unaliasedObjIds[ui]);
      }
    }
    if (calleeResult.stackAllocChecks && calleeResult.stackAllocChecks.length > 0) {
      if (!ctx.frame.stackAllocObjIds) ctx.frame.stackAllocObjIds = new Set();
      for (let si = 0; si < calleeResult.stackAllocChecks.length; si += 2) {
        ctx.frame.stackAllocObjIds.add(calleeResult.stackAllocChecks[si]);
      }
    }
    if (calleeResult.recvAllocChecks && calleeResult.recvAllocChecks.length > 0) {
      for (let ri = 0; ri < calleeResult.recvAllocChecks.length; ri += 3) {
        recordRecvAllocCheck(ctx, calleeResult.recvAllocChecks[ri], calleeResult.recvAllocChecks[ri + 1]);
      }
    }
    if (calleeResult.requiredAllowDeepFalse && ctx && ctx.frame) {
      ctx.frame.usedRecvAllowDeepFalse = true;
    }
    if (calleeResult.siteAllocDepthFns && calleeResult.siteAllocDepthFns.size > 0 && ctx && ctx.frame) {
      if (!ctx.frame.siteAllocDepthFns) ctx.frame.siteAllocDepthFns = new Set();
      for (const fid of calleeResult.siteAllocDepthFns) ctx.frame.siteAllocDepthFns.add(fid);
    }
    if (calleeResult.usedEnvCellFns && calleeResult.usedEnvCellFns.size > 0 && ctx && ctx.frame) {
      if (!ctx.frame.usedEnvCellFns) ctx.frame.usedEnvCellFns = new Set();
      for (const fid of calleeResult.usedEnvCellFns) ctx.frame.usedEnvCellFns.add(fid);
    }
    if (calleeResult.siteCtxFlags && ctx && ctx.frame) {
      const keepMask = (ctx.step && ctx.step.inLoopBlock) ? 6 : 46;
      const propSiteCtx = (calleeResult.siteCtxFlags & keepMask) | ((calleeResult.siteCtxFlags & 16) >> 1);
      if (propSiteCtx) ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | propSiteCtx;
    }
    if (calleeResult.taintReachChecks && calleeResult.taintReachChecks.length > 0 && parentReadLog !== undefined) {
      const trSc = (isStructHit && calleeResult.taintReachCanonRemapped) ? getStructCanon() : null;
      const trCanonOids = trSc ? trSc.canonOids : null;
      for (let ti = 0; ti < calleeResult.taintReachChecks.length; ti++) {
        const chk = calleeResult.taintReachChecks[ti];
        const effRoots = trCanonOids ? remapTaintReachIds(chk.roots, trCanonOids) : chk.roots;
        const effStops = trCanonOids ? remapTaintReachIds(chk.stopIds, trCanonOids) : chk.stopIds;
        const effKey = (effRoots === chk.roots && effStops === chk.stopIds)
          ? chk.key
          : (effRoots.join('\x01') + '\x02' + (effStops ? effStops.join('\x01') : ''));
        propagateTaintReachCheckToParent(ctx, state.heap, rawPreCallHeap, effRoots, effStops, chk.baseLabels, chk.baseChains, effKey);
      }
    }
    if (calleeResult.hoistedRecency && calleeResult.hoistedRecency.length > 0) {
      if (!ctx.frame.recencyAllocs) ctx.frame.recencyAllocs = new Map();
      if (!ctx.frame.recencyCleanHeaps) ctx.frame.recencyCleanHeaps = new Map();
      const cleanSnap = D.overlayFreeze(rawPreCallHeap);
      for (let hi = 0; hi < calleeResult.hoistedRecency.length; hi++) {
        const pair = calleeResult.hoistedRecency[hi];
        ctx.frame.recencyAllocs.set(pair[0], pair[1]);
        ctx.frame.recencyCleanHeaps.set(pair[0], cleanSnap);
      }
    }
    if (calleeResult.shrunkArrLength) {
      noteArrayLengthShrunk(ctx);
    }
    if (calleeResult.requiredEntryDynIdx && calleeResult.requiredEntryDynIdx.length > 0 &&
        ctx.walk.entryDynIdxKeys && entryDynSrcKeyByKey) {
      for (let ri = 0; ri < calleeResult.requiredEntryDynIdx.length; ri++) {
        const srcKey = entryDynSrcKeyByKey.get(calleeResult.requiredEntryDynIdx[ri].key);
        if (srcKey && ctx.walk.entryDynIdxKeys.has(srcKey)) {
          if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
          ctx.walk.entryDynIdxHitKeys.add(srcKey);
        }
      }
    }
    ctx.assumptions.raise(
      REASONS.SUMMARY_REUSED,
      'call to `' + (calleeFn.name || calleeFn.id) + '` replayed from summary cache instead of walking fresh',
      loc
    );
  }
  return {
    cacheHit, calleeResult, isFpHit,
  };
}

module.exports = Object.freeze({
  lookupCallSummary,
});
