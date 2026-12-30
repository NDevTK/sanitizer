// transfer/interproc/callee-walk.js — cache-miss callee worklist walk,
// Tarski recursive fixpoint iteration, heap-delta/stack-GC extraction,
// exit-split computation, and summary cache storage.
//
// Strictly iterative; zero catch clauses; zero circular requires.

'use strict';

const D = require('../../domain.js');
const {
  delegateSccMember,
  getOrCreateSccObs,
  resolveEffectiveHeadRf,
  rollbackCtxForRecPass,
  snapshotAncestorRecCutoffs,
  snapshotCtxForRecPass,
  stackAllocMask,
} = require('./recursion-helpers.js');
const {
  cloneRecPassObs,
  createRecPassObs,
  mergeRecPassObs,
  recSummarySubsumes,
  recordRecPassObservation,
  widenRecSummary,
} = require('./rec-obs-widen.js');
const {
  attachParamValId,
  findValIdDiffKeys,
  remapCellKeyOwners,
  remapHeapDeltaKeyOwners,
  remapValIdInCell,
  remapValIdInHeapKeys,
  remapValIdInVal,
  remapValKeyOwners,
  shouldMintParamValId,
} = require('./param-remap.js');
const { checkBudget, profilerRecordRecFixpoint, profilerRecordSummaryStoreSkip } = require('../../pipeline/context.js');
const { computeFreshExitSplits } = require('./exit-splits.js');
const { popFrameEnv, pushFrameEnv } = require('../frame-env.js');
const { snapshotEpochs, epochCacheTag } = require('../effects.js');
const { projectPathKeyForSyms, rebindDynIdx, filterRebindableExitDynIdx } = require('./alpha-canon.js');
const { storeCallSummary, promoteConvergedPassCache } = require('./summary-store.js');
const { foldRecencyAllocs } = require('./recency-fold.js');
const { callStackInOpaqueLoop, propagateTaintReachCheckToParent, recvAllocMask } = require('../primitives.js');

// Visit every value in cell `c` that differs from its pre-call snapshot `preC`
// across all `D.CELL_VALUE_MAPS`. Skips compartments with identical references
// and walks `D.getCellFieldParent` (up to 16 hops) for `fields` when `preC.fields`
// is an ancestor, falling back to a full compartment scan otherwise. Stops early
// if `fn(fv)` returns `false`.
function forEachCellDiffValue(c, preC, fn) {
  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
    const mName = D.CELL_VALUE_MAPS[mi];
    const m = c[mName];
    if (!m) continue;
    const prevM = preC && preC[mName];
    if (m === prevM) continue;
    if (mName === 'fields' && prevM) {
      const p0 = D.getCellFieldParent(m);
      if (p0) {
        if (p0.prev === prevM) {
          const fv = m[p0.key];
          if (fv !== undefined && prevM[p0.key] !== fv) {
            if (fn(fv) === false) return false;
          }
          continue;
        }
        let cur = p0.prev;
        let reachedPrev = false;
        const diffKeys = [p0.key];
        for (let hops = 1; hops < 16; hops++) {
          const p = D.getCellFieldParent(cur);
          if (!p) break;
          diffKeys.push(p.key);
          if (p.prev === prevM) { reachedPrev = true; break; }
          cur = p.prev;
        }
        if (reachedPrev) {
          for (let ki = 0; ki < diffKeys.length; ki++) {
            const dk = diffKeys[ki];
            const fv = m[dk];
            if (fv !== undefined && prevM[dk] !== fv) {
              if (fn(fv) === false) return false;
            }
          }
          continue;
        }
      }
    }
    for (const fk in m) {
      const fv = m[fk];
      if (prevM && prevM[fk] === fv) continue;
      if (fn(fv) === false) return false;
    }
  }
  return true;
}

function runCalleeWalkAndFixpoint(summaryMeta, callArgs) {
  let { baseEpochKey, buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, cacheAllowed, cacheArgsFp, calleeSameValPairs, calleeThisDynKey, callerFinalSlots, callerFn, callerLiveBindings, callerThisArgReg, callerThisDynKey, canParamMask, eff, entryDynEntryByKey, entryDynKeys, entryDynSrcKeyByKey, entryKeyOwnerRel, entryParamSregBindings, epochKey, extraArgsTag, getAlphaCanon, getBaseCacheKey, getCallerCapturedKeys, getFlowInputKey, getFpAnyPBaseKey, getFpAnyPSiteKey, getFpAnyPSiteKeyNoFk, getFpBaseKey, getFpSiteKey, getFpSiteKeyNoFk, getHeapTag, getPureAnyPathKey, getPureCacheKey, getSiteCacheKey, getSiteCacheKeyNoFk, getStructCanon, hasPureKeys, noThisSafe, paramToCallerDyn, parentBranchTestSyms, parentReadLog, parentSlotReadLog, pathKey, preEp, rawPreCallHeap, slotFilterKeys, thisObjIdForDyn, valHasRefinedProps, valueHasHeapHandle } = summaryMeta;
  let { activeForInKey, buildMergedLiveSlots, callNewTarget, calleeDeadGcObjIds, calleeEnvCellId, calleeFn, calleeInit, calleeResult, calleeShrunkArrLength, calleeStackAllocObjIds, callerPath, callerShadowsLiveSlot, callerWantsExitSplits, closureCaptures, ctx, discardReturn, effectiveArgs, enclosingSccHead, entryCanonToVid, existingRecRoot, genYieldBag, getAnalyseFunction, getCapturedSlotKeySet, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, isArgDeadForRec, isEmptyOverlayOver, isRecursive, loc, nextEnvCells, origCallerEffectiveArgs, parentCalledFns, parentCalledMemberKeys, parentCalledUnknownMemberFns, parentExtraAncNeededFns, parentNonCutoffStructFps, parentRecFpUsedFns, parentRootHeapUsedFns, readLiveSlotFrame, recFpParts, recMemberKey, recursionFrame, restEntryCell, restEntryObjId, splitChangedParamIndices, splitDiscPropPairs, spreadTail, state, staticUsedParams, thisValue } = callArgs;
  const userInvokeStart = ctx.epochs.userInvoke || 0;
  const callerInLoopBlock = !!(ctx && ctx.step && ctx.step.inLoopBlock);
  const incomingResume = ctx.walk.resumeCallIn;
  ctx.walk.resumeCallIn = null;
  let ownRecFixpoint = recursionFrame.recFixpoint;
  const rfIdle = (rf) => !rf || (!rf.cutoffHit && !rf.delegatedTo && rf.pass === 1 && (rf.obsCount || 0) === 0);
  const canResumeNested = !!(
    !existingRecRoot && !enclosingSccHead &&
    !calleeFn.isGenerator &&
    rfIdle(ownRecFixpoint)
  );
  const protoWriteTotal = () => {
    if (!ctx.tamper.protoWrites || ctx.tamper.protoWrites.size === 0) return 0;
    let total = 0;
    for (const arr of ctx.tamper.protoWrites.values()) total += arr ? arr.length : 0;
    return total;
  };
  const rawCallerHeap = state && state.heap ? D.overlayWithoutReadLog(state.heap) : null;
  const callerPreHeapTrie = rawCallerHeap ? D.overlayFreeze(rawCallerHeap)._trie : undefined;
  let activeResume = null;
  if (canResumeNested && incomingResume && incomingResume.sessionBox && incomingResume.sessionBox.session &&
      incomingResume.fnId === calleeFn.id &&
      incomingResume.instrId === (instr && instr._id) &&
      callerPreHeapTrie !== undefined && incomingResume.callerPreHeapTrie === callerPreHeapTrie &&
      incomingResume.pathKey === pathKey &&
      incomingResume.cacheArgsFp === cacheArgsFp &&
      rfIdle(incomingResume.ownRecFixpoint)) {
    const curSnap = snapshotEpochs(ctx);
    const curEpTag = epochCacheTag(curSnap, false, true);
    const curJobInv = curSnap.jobInvalidatedKey || '';
    const curRb = ctx.epochs.recRollback || 0;
    const curJE = ctx.opaque.jsonEscapedObjIds ? ctx.opaque.jsonEscapedObjIds.size : 0;
    const curJPE = ctx.opaque.jsonOrProtoEscapedObjIds ? ctx.opaque.jsonOrProtoEscapedObjIds.size : 0;
    const curPw = protoWriteTotal();
    const sideOutputsUnchanged =
      incomingResume.pausedFlowEmit === (ctx.epochs.flowEmit || 0) &&
      incomingResume.pausedCbsLen === (ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0) &&
      incomingResume.pausedCallsLen === (ctx.calls ? ctx.calls.length : 0) &&
      incomingResume.pausedDomMutLen === (ctx.domMutations ? ctx.domMutations.length : 0) &&
      incomingResume.pausedTaintEscapesLen === (ctx.taintEscapes ? ctx.taintEscapes.length : 0) &&
      incomingResume.pausedInnerHtmlLen === (ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0);
    const epochOrSideUnchanged =
      incomingResume.pausedEpochTag === curEpTag &&
      incomingResume.pausedJobInvalidated === curJobInv &&
      incomingResume.pausedJsonEscSize === curJE &&
      incomingResume.pausedJsonProtoEscSize === curJPE &&
      incomingResume.pausedPwTotal === curPw;
    // Allow resuming across sibling-induced monotonic epoch/side shifts as
    // long as no recursion rollback occurred (`pausedRecRollback === curRb`):
    // the paused session's frozen HAMT heap is unaffected by sibling runs, so
    // finishing it avoids discarding multi-second walks. When an epoch or side
    // flag shifted mid-pause, mark `_epochShiftedDuringPause` so this mixed-
    // epoch walk is not stored into `_summaryCache` under a stale epoch key,
    // and `schedule.js` re-walks the outer callback cleanly on the next pass.
    if (incomingResume.pausedRecRollback === curRb) {
      activeResume = incomingResume;
      activeResume._resumedSideOutputsUnchanged = sideOutputsUnchanged;
      activeResume._epochShiftedDuringPause = !!(incomingResume.epochShiftedDuringPause || !epochOrSideUnchanged);
      if (activeResume.ownRecFixpoint) ownRecFixpoint = activeResume.ownRecFixpoint;
      rawPreCallHeap = activeResume.startRawPreCallHeap;
      restEntryCell = activeResume.startRestEntryCell;
      preEp = activeResume.startPreEp;
      baseEpochKey = activeResume.startBaseEpochKey;
      epochKey = activeResume.startEpochKey;
      buildMaskedEpochKey = activeResume.startBuildMaskedEpochKey;
      getBaseCacheKey = activeResume.startGetBaseCacheKey;
      getSiteCacheKey = activeResume.startGetSiteCacheKey;
      getSiteCacheKeyNoFk = activeResume.startGetSiteCacheKeyNoFk;
      getFpBaseKey = activeResume.startGetFpBaseKey;
      getFpSiteKey = activeResume.startGetFpSiteKey;
      getFpSiteKeyNoFk = activeResume.startGetFpSiteKeyNoFk;
      getFpAnyPBaseKey = activeResume.startGetFpAnyPBaseKey;
      getFpAnyPSiteKey = activeResume.startGetFpAnyPSiteKey;
      getFpAnyPSiteKeyNoFk = activeResume.startGetFpAnyPSiteKeyNoFk;
      getPureCacheKey = activeResume.startGetPureCacheKey;
      getPureAnyPathKey = activeResume.startGetPureAnyPathKey;
      hasPureKeys = activeResume.startHasPureKeys;
      getHeapTag = activeResume.startGetHeapTag;
      getStructCanon = activeResume.startGetStructCanon;
      getAlphaCanon = activeResume.startGetAlphaCanon;
      buildAlphaCanonFor = activeResume.startBuildAlphaCanonFor;
    }
  }
  const resumedEpochShifted = !!(activeResume && activeResume._epochShiftedDuringPause);
  const canRollbackSideOutputs = activeResume
    ? (activeResume.canRollbackSideOutputs !== false && activeResume._resumedSideOutputsUnchanged !== false)
    : true;
  const mergedLiveSlots = activeResume ? activeResume.mergedLiveSlots : buildMergedLiveSlots(ctx, state, instr, slotFilterKeys);
  const calleeSlotReadLog = activeResume
    ? activeResume.calleeSlotReadLog
    : ((cacheAllowed || parentSlotReadLog) ? new Set() : null);
  // An arrow function has no `this` of its own: one that reads
  // `this` directly (rather than through its host's lexical
  // register) sits at the top level, where `this` is the global.
  const calleeReadLog = activeResume
    ? activeResume.calleeReadLog
    : ((cacheAllowed || parentReadLog !== undefined) ? D.createReadLog() : null);
  if (activeResume) {
    calleeInit = activeResume.calleeInit;
  } else if (calleeReadLog) {
    calleeInit = D.withHeap(calleeInit, D.overlayWithReadLog(rawPreCallHeap, calleeReadLog));
  }
  const calleeCalledFns = activeResume ? activeResume.calleeCalledFns : new Set();
  const calleeCalledMemberKeys = activeResume ? activeResume.calleeCalledMemberKeys : new Set();
  const calleeCalledUnknownMemberFns = activeResume ? activeResume.calleeCalledUnknownMemberFns : new Set();
  const calleeRootHeapUsedFns = activeResume ? activeResume.calleeRootHeapUsedFns : new Set();
  const calleeRecFpUsedFns = activeResume ? activeResume.calleeRecFpUsedFns : new Set();
  const calleeNonCutoffStructFps = activeResume ? activeResume.calleeNonCutoffStructFps : new Map();
  const calleeExtraAncNeededFns = activeResume ? activeResume.calleeExtraAncNeededFns : new Set();
  const framePatch = activeResume ? activeResume.framePatch : {
    activeForInKey: null,
    thisValue: calleeFn.isArrow ? null : (thisValue || null),
    newTarget: callNewTarget,
    liveSlots: mergedLiveSlots,
    slotReadLog: calleeSlotReadLog,
    branchTestSyms: new Set(),
    calleeCalledFns: calleeCalledFns,
    calleeCalledMemberKeys: calleeCalledMemberKeys,
    calleeCalledUnknownMemberFns: calleeCalledUnknownMemberFns,
    ancRootHeapUsedFns: calleeRootHeapUsedFns,
    ancRecFpUsedFns: calleeRecFpUsedFns,
    ancNonCutoffStructFps: calleeNonCutoffStructFps,
    ancExtraAncNeededFns: calleeExtraAncNeededFns,
    envCells: nextEnvCells,
    effectiveArgs: effectiveArgs,
    argsIds: null,
    restEntry: restEntryObjId ? { objId: restEntryObjId, cell: restEntryCell } : null,
    sameValRegPairs: calleeSameValPairs,
    deadGcObjIds: null,
    unaliasedObjIds: null,
    stackAllocObjIds: null,
    recvAllocObjIds: null,
    usedRecvAllowDeepFalse: false,
    siteAllocDepthFns: null,
    siteCtxFlags: 0,
    usedEnvCellFns: null,
    taintReachChecks: null,
    shrunkArrLength: false,
    lenReadShrinkEpoch: null,
    recencyPreHeap: calleeFn.isGenerator ? null : D.overlayFreeze(rawPreCallHeap),
    recencyAllocs: null,
    recencyCleanHeaps: null,
    rolledOverRecencyIds: null,
    discardReturn: !!discardReturn,
    observedPromiseBox: false,
    observedSingletonId: false,
    emittedFlows: null,
    emittedFlowCalls: 0,
  };
  const calleeBranchSyms = framePatch.branchTestSyms;
  if (!activeResume && calleeFn.isGenerator) framePatch.generatorYields = genYieldBag;
  const ancestorRecFrame = existingRecRoot;
  let ancCutoffSnap = snapshotAncestorRecCutoffs(state.callStack);
  const recPassSnap = ownRecFixpoint
    ? ((activeResume && activeResume.recPassSnap)
        ? activeResume.recPassSnap
        : snapshotCtxForRecPass(ctx))
    : null;
  const recScope = ownRecFixpoint
    ? ((activeResume && activeResume.recScope) ? activeResume.recScope : { entries: [] })
    : null;
  let recScopePushed = false;
  const pushRecScope = () => {
    if (recScope && !recScopePushed && ctx && ctx.walk && ctx.walk.activeRecScopes) {
      ctx.walk.activeRecScopes.push(recScope);
      recScopePushed = true;
    }
  };
  const popRecScope = (commitToParent) => {
    if (recScope && recScopePushed && ctx && ctx.walk && ctx.walk.activeRecScopes) {
      const scopes = ctx.walk.activeRecScopes;
      if (scopes.length > 0 && scopes[scopes.length - 1] === recScope) {
        scopes.pop();
      } else {
        const idx = scopes.lastIndexOf(recScope);
        if (idx >= 0) scopes.splice(idx, 1);
      }
      recScopePushed = false;
      if (commitToParent && recScope.entries.length > 0) {
        if (scopes.length > 0) {
          const parentEntries = scopes[scopes.length - 1].entries;
          for (let ri = 0; ri < recScope.entries.length; ri++) {
            parentEntries.push(recScope.entries[ri]);
          }
        }
        recScope.entries.length = 0;
      }
    }
  };
  const snapshotCtxSideEffects = () => {
    let pwLens = null;
    if (ctx.tamper.protoWrites && ctx.tamper.protoWrites.size > 0) {
      pwLens = new Map();
      for (const [k, arr] of ctx.tamper.protoWrites) pwLens.set(k, arr ? arr.length : 0);
    }
    return {
      bpTouched: !!ctx.tamper.builtinProtoTouched,
      opaqueMeta: !!ctx.opaque.metaMutated,
      opaqueIntegrity: !!ctx.opaque.integrityMutated,
      opaqueNonEnum: !!ctx.opaque.nonEnumMutated,
      opaqueToStringTag: !!ctx.opaque.toStringTagMutated,
      opaqueArrayNonIdx: !!ctx.opaque.arrayNonIdxMutated,
      opaqueArraySparse: !!ctx.opaque.arraySparseMutated,
      opaqueJsonPropDeleted: !!ctx.opaque.jsonPropDeleted,
      opaqueJsonPropDeletedEpoch: ctx.opaque.jsonPropDeletedEpoch || 0,
      opaqueJsonProp: !!ctx.opaque.jsonPropMutated,
      opaqueJsonPropCallable: !!ctx.opaque.jsonPropCallableWritten,
      opaqueJsonPropCallableKeysEpoch: ctx.opaque.jsonPropCallableKeysEpoch || 0,
      opaqueJsonTree: !!ctx.opaque.jsonTreeMutated,
      opaqueJsonOrProto: !!ctx.opaque.jsonOrProtoMutated,
      opaqueJsonOrProtoExotic: !!ctx.opaque.jsonOrProtoExoticWritten,
      jsonEscSize: ctx.opaque.jsonEscapedObjIds ? ctx.opaque.jsonEscapedObjIds.size : 0,
      jsonProtoEscSize: ctx.opaque.jsonOrProtoEscapedObjIds ? ctx.opaque.jsonOrProtoEscapedObjIds.size : 0,
      skSize: ctx.alloc.seenSingletonKeyIds ? ctx.alloc.seenSingletonKeyIds.size : 0,
      domSubtreeInvalidatedEpoch: ctx.epochs.domSubtreeInvalidated || 0,
      jobInvSet: (ctx.gens && ctx.gens.jobInvalidated && ctx.gens.jobInvalidated.size > 0)
        ? new Set(ctx.gens.jobInvalidated) : null,
      pwLens,
    };
  };
  let sideEffBefore = activeResume ? activeResume.sideEffBefore : snapshotCtxSideEffects();
  let flowsBefore = ctx.epochs.flowEmit || 0;
  let taintEscapesBefore = ctx.taintEscapes ? ctx.taintEscapes.length : 0;
  let innerHtmlBefore = ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0;
  let cbsBefore = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
  let pathObsBefore = ctx.epochs.pathObs || 0;
  let pathPrunedBefore = ctx.epochs.pathPruned || 0;
  let sinkObsBefore = ctx.epochs.sinkObs || 0;
  let sideOutputBefore = ctx.epochs.sideOutput || 0;
  let siteAllocBefore = ctx.epochs.siteAlloc || 0;
  let forInKeyUsedBefore = ctx.epochs.forInKeyUsed || 0;
  let closureEnvAllocBefore = ctx.walk && ctx.walk.closureEnvAllocLog ? ctx.walk.closureEnvAllocLog.length : 0;
  const dispatchedEventBefore = activeResume ? activeResume.startDispatchedEvent : (ctx.epochs.dispatchedEvent || 0);
  const channelMsgBefore = activeResume ? activeResume.startChannelMsg : (ctx.epochs.channelMsg || 0);
  const generatorMetaBefore = activeResume ? activeResume.startGeneratorMeta : (ctx.epochs.generatorMeta || 0);
  const currentScriptReadsBefore = activeResume ? activeResume.startCurrentScriptReads : (ctx.walk.currentScriptReads || 0);
  const exactHoleIdBefore = activeResume ? activeResume.startExactHoleId : (ctx.alloc.nextExactHoleId || 0);
  const actKeyOwnerBefore = activeResume ? activeResume.startActKeyOwnerMint : (ctx.epochs.actKeyOwnerMint || 0);
  let calleeFreshArgsIds = null;
  let calleeHitEntryDynKeys = null;
  let calleeUnaliasedObjIds = null;
  let calleeRecvAllocObjIds = null;
  let calleeUsedRecvAllowDeepFalse = false;
  let calleeSiteAllocDepthFns = null;
  let calleeSiteCtxFlags = 0;
  let calleeUsedEnvCellFns = null;
  let calleeTaintReachChecks = null;
  let calleeHoistedRecency = null;
  let calleeHoistedRolledOver = false;
  let calleeObservedPromiseBox = false;
  let calleeObservedSingletonId = false;
  let calleeEmittedFlows = null;
  let calleeEmittedFlowCalls = 0;
  let completedResume = null;
  const runCalleeWalk = (isSpecPass1) => {
    calleeHoistedRecency = null;
    calleeHoistedRolledOver = false;
    const resuming = !!activeResume;
    const sliceFlowsStart = ctx.epochs.flowEmit || 0;
    const sliceTaintEscapesStart = ctx.taintEscapes ? ctx.taintEscapes.length : 0;
    const sliceInnerHtmlStart = ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0;
    const sliceCbsStart = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
    const slicePathObsStart = ctx.epochs.pathObs || 0;
    const slicePathPrunedStart = ctx.epochs.pathPruned || 0;
    const sliceSinkObsStart = ctx.epochs.sinkObs || 0;
    const sliceSideOutputStart = ctx.epochs.sideOutput || 0;
    const sliceSiteAllocStart = ctx.epochs.siteAlloc || 0;
    const sliceForInKeyUsedStart = ctx.epochs.forInKeyUsed || 0;
    const savedCallFrame = pushFrameEnv(ctx, framePatch);
    if (!resuming) {
      ctx.frame.recencyAllocs = null;
      ctx.frame.recencyCleanHeaps = null;
      ctx.frame.rolledOverRecencyIds = null;
      ctx.frame.taintReachChecks = null;
      ctx.frame.usedRecvAllowDeepFalse = false;
      ctx.frame.siteAllocDepthFns = null;
      ctx.frame.siteCtxFlags = 0;
      ctx.frame.usedEnvCellFns = null;
      ctx.frame.saveOnlyRegOrigin = null;
      ctx.frame.blockStrongOverwritten = null;
      ctx.frame.observedPromiseBox = false;
      ctx.frame.observedSingletonId = false;
      ctx.frame.emittedFlows = null;
      ctx.frame.emittedFlowCalls = 0;
    }
    const recencySnap = resuming ? activeResume.recencySnap : {
      promBoxesBefore: ctx.events.promiseResolveBoxes ? ctx.events.promiseResolveBoxes.size : 0,
      promEpochBefore: ctx.epochs.promise || 0,
      yieldsBefore: Array.isArray(ctx.frame.generatorYields) ? ctx.frame.generatorYields.length : 0,
      pwLens: (() => {
        if (!ctx.tamper.protoWrites || ctx.tamper.protoWrites.size === 0) return null;
        const m = new Map();
        for (const [k, arr] of ctx.tamper.protoWrites) m.set(k, arr ? arr.length : 0);
        return m;
      })(),
    };
    const savedEntryDynKeys = ctx.walk.entryDynIdxKeys;
    const savedEntryDynHitKeys = ctx.walk.entryDynIdxHitKeys;
    ctx.walk.entryDynIdxKeys = entryDynKeys;
    ctx.walk.entryDynIdxHitKeys = null;
    calleeHitEntryDynKeys = null;
    if (isSpecPass1) ctx.walk.inRecPass1 = (ctx.walk.inRecPass1 || 0) + 1;
    let pushedSregKeys = null;
    let pushedSregEntries = resuming ? activeResume.pushedSregEntries : null;
    let mintedVid = false;
    let savedValIdBaseHeap = ctx.walk.valIdBaseHeap;
    let walkSliced = false;
    let walkHandedOff = false;
    if (!ctx.walk.callerRegsStack) ctx.walk.callerRegsStack = [];
    ctx.walk.callerRegsStack.push({
      regs: state.regs,
      thisVal: thisValue,
      args: effectiveArgs,
      savedFrame: savedCallFrame,
      callerFn: callerFn || null,
      callerBlockId: savedCallFrame ? savedCallFrame.blockId : null,
      callInstr: instr || null,
    });
    const cleanupWalk = () => {
      if (mintedVid) {
        ctx.walk.liveValIdCount = Math.max(0, (ctx.walk.liveValIdCount || 1) - 1);
        if (ctx.walk.liveValIdCount === 0) ctx.walk.valIdBaseHeap = null;
        else ctx.walk.valIdBaseHeap = savedValIdBaseHeap;
      }
      ctx.walk.callerRegsStack.pop();
      if (pushedSregKeys && ctx.walk.fnParamSregMap) {
        for (let bi = 0; bi < pushedSregKeys.length; bi++) {
          ctx.walk.fnParamSregMap.delete(pushedSregKeys[bi]);
        }
      }
      if (walkSliced) {
        ctx.walk.entryDynIdxKeys = savedEntryDynKeys;
        ctx.walk.entryDynIdxHitKeys = savedEntryDynHitKeys;
        if (isSpecPass1) ctx.walk.inRecPass1 = Math.max(0, (ctx.walk.inRecPass1 || 1) - 1);
        popFrameEnv(ctx, savedCallFrame);
      } else {
        const usedDeadGc = ctx.frame.deadGcObjIds;
        calleeDeadGcObjIds = (usedDeadGc && usedDeadGc.size > 0) ? Array.from(usedDeadGc) : null;
        const usedUnaliased = ctx.frame.unaliasedObjIds;
        calleeUnaliasedObjIds = (usedUnaliased && usedUnaliased.size > 0) ? Array.from(usedUnaliased) : null;
        const usedStackAlloc = ctx.frame.stackAllocObjIds;
        calleeStackAllocObjIds = (usedStackAlloc && usedStackAlloc.size > 0) ? Array.from(usedStackAlloc) : null;
        const usedRecvAlloc = ctx.frame.recvAllocObjIds;
        if (usedRecvAlloc && usedRecvAlloc.size > 0) {
          calleeRecvAllocObjIds = [];
          for (const [bid, tset] of usedRecvAlloc) {
            if (tset && tset.size > 0) calleeRecvAllocObjIds.push([bid, Array.from(tset)]);
          }
          if (calleeRecvAllocObjIds.length === 0) calleeRecvAllocObjIds = null;
        } else {
          calleeRecvAllocObjIds = null;
        }
        calleeUsedRecvAllowDeepFalse = !!ctx.frame.usedRecvAllowDeepFalse;
        calleeSiteAllocDepthFns = (ctx.frame.siteAllocDepthFns && ctx.frame.siteAllocDepthFns.size > 0)
          ? new Set(ctx.frame.siteAllocDepthFns) : null;
        calleeSiteCtxFlags = ctx.frame.siteCtxFlags || 0;
        calleeUsedEnvCellFns = (ctx.frame.usedEnvCellFns && ctx.frame.usedEnvCellFns.size > 0)
          ? new Set(ctx.frame.usedEnvCellFns) : null;
        const usedTaintReach = ctx.frame.taintReachChecks;
        calleeTaintReachChecks = (usedTaintReach && usedTaintReach.size > 0)
          ? Array.from(usedTaintReach.values()) : null;
        calleeObservedPromiseBox = !!ctx.frame.observedPromiseBox;
        calleeObservedSingletonId = !!ctx.frame.observedSingletonId;
        calleeEmittedFlows = (ctx.frame.emittedFlows && ctx.frame.emittedFlows.length > 0)
          ? ctx.frame.emittedFlows : null;
        calleeEmittedFlowCalls = ctx.frame.emittedFlowCalls || 0;
        if (ctx.frame.shrunkArrLength) calleeShrunkArrLength = true;
        let mergedDynHits = null;
        if (ctx.walk.entryDynIdxHitKeys && ctx.walk.entryDynIdxHitKeys.size > 0) {
          mergedDynHits = new Set(ctx.walk.entryDynIdxHitKeys);
        }
        if (completedResume && completedResume.hitEntryDynKeys && completedResume.hitEntryDynKeys.size > 0) {
          if (!mergedDynHits) mergedDynHits = new Set();
          for (const dk of completedResume.hitEntryDynKeys) mergedDynHits.add(dk);
        }
        calleeHitEntryDynKeys = mergedDynHits;
        ctx.walk.entryDynIdxKeys = savedEntryDynKeys;
        ctx.walk.entryDynIdxHitKeys = savedEntryDynHitKeys;
        if (calleeHitEntryDynKeys && savedEntryDynKeys && entryDynSrcKeyByKey) {
          for (const dk of calleeHitEntryDynKeys) {
            const srcKey = entryDynSrcKeyByKey.get(dk);
            if (srcKey && savedEntryDynKeys.has(srcKey)) {
              if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
              ctx.walk.entryDynIdxHitKeys.add(srcKey);
            }
          }
        }
        const curArgsIds = ctx.frame.argsIds ? ctx.frame.argsIds.slice() : null;
        if (completedResume && completedResume.accumArgsIds && completedResume.accumArgsIds.length > 0) {
          calleeFreshArgsIds = curArgsIds
            ? completedResume.accumArgsIds.concat(curArgsIds)
            : completedResume.accumArgsIds.slice();
        } else {
          calleeFreshArgsIds = curArgsIds;
        }
        if (isSpecPass1) ctx.walk.inRecPass1 = Math.max(0, (ctx.walk.inRecPass1 || 1) - 1);
        popFrameEnv(ctx, savedCallFrame);
        if (calleeShrunkArrLength) ctx.frame.shrunkArrLength = true;
        if (calleeUsedRecvAllowDeepFalse) ctx.frame.usedRecvAllowDeepFalse = true;
        if (calleeObservedPromiseBox) ctx.frame.observedPromiseBox = true;
        if (calleeObservedSingletonId) ctx.frame.observedSingletonId = true;
        if (calleeEmittedFlows && calleeEmittedFlows.length > 0) {
          ctx.frame.emittedFlowCalls = (ctx.frame.emittedFlowCalls || 0) + calleeEmittedFlowCalls;
          if (!ctx.frame.emittedFlows) ctx.frame.emittedFlows = calleeEmittedFlows.slice();
          else {
            for (let fi = 0; fi < calleeEmittedFlows.length; fi++) ctx.frame.emittedFlows.push(calleeEmittedFlows[fi]);
          }
        }
        if (calleeSiteAllocDepthFns && calleeSiteAllocDepthFns.size > 0) {
          if (!ctx.frame.siteAllocDepthFns) ctx.frame.siteAllocDepthFns = new Set();
          for (const fid of calleeSiteAllocDepthFns) ctx.frame.siteAllocDepthFns.add(fid);
        }
        if (calleeUsedEnvCellFns && calleeUsedEnvCellFns.size > 0) {
          if (!ctx.frame.usedEnvCellFns) ctx.frame.usedEnvCellFns = new Set();
          for (const fid of calleeUsedEnvCellFns) ctx.frame.usedEnvCellFns.add(fid);
        }
        const keepMask = (ctx.step && ctx.step.inLoopBlock) ? 6 : 46;
        const propSiteCtxFlags = (calleeSiteCtxFlags & keepMask) | ((calleeSiteCtxFlags & 16) >> 1);
        if (propSiteCtxFlags) {
          ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | propSiteCtxFlags;
        }
      }
    };
    try {
      const analyse = getAnalyseFunction(ctx);
      let rawRes;
      let mintedVidPrefix = resuming ? activeResume.mintedVidPrefix : null;
      let walkBaseHeap = resuming ? activeResume.walkBaseHeap : null;
      let preActId = resuming ? activeResume.preActId : null;
      let walkInit = resuming ? activeResume.walkInit : calleeInit;
      const sessionBox = resuming
        ? activeResume.sessionBox
        : ((canResumeNested && ctx.walk.activeSlice) ? { session: null } : null);
      if (resuming) {
        if (pushedSregEntries && pushedSregEntries.length > 0) {
          if (!ctx.walk.fnParamSregMap) ctx.walk.fnParamSregMap = new Map();
          pushedSregKeys = [];
          for (let bi = 0; bi < pushedSregEntries.length; bi++) {
            const [k, callerSTok] = pushedSregEntries[bi];
            ctx.walk.fnParamSregMap.set(k, callerSTok);
            pushedSregKeys.push(k);
          }
        }
        if (mintedVidPrefix && walkBaseHeap) {
          if (ctx.walk.liveValIdCount === 0) ctx.walk.valIdBaseHeap = walkBaseHeap;
          ctx.walk.liveValIdCount++;
          mintedVid = true;
        }
        const resumeOpts = preActId != null
          ? { actId: preActId, sessionBox, allowSync: true }
          : { sessionBox, allowSync: true };
        rawRes = analyse(ctx.module, calleeFn, walkInit, ctx, resumeOpts);
      } else {
        let mintParamIndices = null;
        if (!calleeFn.usesArguments && !calleeFn.hasDirectEval &&
            !calleeFn.isGenerator && !calleeFn.isAsync &&
            Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            if (pi === calleeFn.restParamIndex || isArgDeadForRec(pi)) continue;
            const pReg = calleeFn.params[pi];
            if (pReg == null) continue;
            if (shouldMintParamValId(D.getReg(calleeInit, pReg))) {
              if (!mintParamIndices) mintParamIndices = [];
              mintParamIndices.push(pi);
            }
          }
        }
        const needPreAct = !!(((entryKeyOwnerRel || entryParamSregBindings) && Array.isArray(calleeFn.params)) || mintParamIndices);
        if (needPreAct) {
          preActId = ++ctx.epochs.fnAct;
          if (entryParamSregBindings && entryParamSregBindings.length > 0) {
            if (!ctx.walk.fnParamSregMap) ctx.walk.fnParamSregMap = new Map();
            pushedSregKeys = [];
            pushedSregEntries = [];
            const sPrefix = 'sreg:' + calleeFn.id + '#' + preActId + ':';
            for (let bi = 0; bi < entryParamSregBindings.length; bi++) {
              const [pReg, callerSTok] = entryParamSregBindings[bi];
              const k = sPrefix + pReg;
              ctx.walk.fnParamSregMap.set(k, callerSTok);
              pushedSregKeys.push(k);
              pushedSregEntries.push([k, callerSTok]);
            }
          }
          walkInit = calleeInit;
          if (entryKeyOwnerRel) {
            const entryTokMap = new Map();
            for (const [cTok, pis] of entryKeyOwnerRel.tokToParamIndices) {
              const reps = [cTok];
              for (let k = 0; k < pis.length; k++) {
                const pReg = calleeFn.params[pis[k]];
                if (pReg != null) reps.push('reg:' + calleeFn.id + '#' + preActId + ':' + pReg);
              }
              entryTokMap.set(cTok, reps);
            }
            if (entryKeyOwnerRel.inBTokToParamIndices) {
              for (const [ibTok, pis] of entryKeyOwnerRel.inBTokToParamIndices) {
                const reps = [ibTok];
                for (let k = 0; k < pis.length; k++) {
                  const pReg = calleeFn.params[pis[k]];
                  if (pReg != null) reps.push('sreg:' + calleeFn.id + '#' + preActId + ':' + pReg);
                }
                entryTokMap.set(ibTok, reps);
              }
            }
            const entrySeOpt = { keepEpoch: (ctx && ctx.epochs.arrShrink) || 0 };
            let anyEntryKeyRemapped = false;
            for (let i = 0; i < entryKeyOwnerRel.argIndices.length; i++) {
              const ai = entryKeyOwnerRel.argIndices[i];
              const pReg = calleeFn.params[ai];
              if (pReg == null) continue;
              const curV = D.getReg(walkInit, pReg);
              const nextV = remapValKeyOwners(curV, entryTokMap, null, null, entrySeOpt);
              if (nextV !== curV) {
                walkInit = D.refineReg(walkInit, pReg, nextV);
                anyEntryKeyRemapped = true;
              }
            }
            if (anyEntryKeyRemapped && ctx.epochs) {
              ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
            }
          }
          if (mintParamIndices && mintParamIndices.length > 0) {
            mintedVidPrefix = 'vid:' + preActId + ':';
            for (let mi = 0; mi < mintParamIndices.length; mi++) {
              const pi = mintParamIndices[mi];
              const pReg = calleeFn.params[pi];
              const curV = D.getReg(walkInit, pReg);
              const nextV = attachParamValId(curV, mintedVidPrefix + pi);
              if (nextV !== curV) walkInit = D.refineReg(walkInit, pReg, nextV);
            }
            walkBaseHeap = D.overlayWithoutReadLog(walkInit.heap);
            if (ctx.walk.liveValIdCount === 0) ctx.walk.valIdBaseHeap = walkBaseHeap;
            ctx.walk.liveValIdCount++;
            mintedVid = true;
          }
          rawRes = analyse(
            ctx.module, calleeFn, walkInit, ctx,
            sessionBox ? { actId: preActId, sessionBox, allowSync: true } : { actId: preActId, allowSync: true }
          );
        } else {
          rawRes = analyse(
            ctx.module, calleeFn, calleeInit, ctx,
            sessionBox ? { sessionBox, allowSync: true } : { allowSync: true }
          );
        }
      }
      const finishWalk = (res) => {
      if (res && res.sliced) {
        walkSliced = true;
        if (sessionBox && sessionBox.session && rfIdle(ownRecFixpoint) && !(ctx.budget && ctx.budget.exceeded)) {
          framePatch.deadGcObjIds = ctx.frame.deadGcObjIds;
          framePatch.unaliasedObjIds = ctx.frame.unaliasedObjIds;
          framePatch.stackAllocObjIds = ctx.frame.stackAllocObjIds;
          framePatch.recvAllocObjIds = ctx.frame.recvAllocObjIds;
          framePatch.usedRecvAllowDeepFalse = !!ctx.frame.usedRecvAllowDeepFalse;
          framePatch.siteAllocDepthFns = ctx.frame.siteAllocDepthFns;
          framePatch.siteCtxFlags = ctx.frame.siteCtxFlags || 0;
          framePatch.usedEnvCellFns = ctx.frame.usedEnvCellFns;
          framePatch.taintReachChecks = ctx.frame.taintReachChecks;
          framePatch.recencyAllocs = ctx.frame.recencyAllocs;
          framePatch.recencyCleanHeaps = ctx.frame.recencyCleanHeaps;
          framePatch.rolledOverRecencyIds = ctx.frame.rolledOverRecencyIds;
          framePatch.shrunkArrLength = !!ctx.frame.shrunkArrLength;
          framePatch.lenReadShrinkEpoch = ctx.frame.lenReadShrinkEpoch;
          framePatch.observedPromiseBox = !!ctx.frame.observedPromiseBox;
          framePatch.observedSingletonId = !!ctx.frame.observedSingletonId;
          framePatch.emittedFlows = ctx.frame.emittedFlows;
          framePatch.emittedFlowCalls = ctx.frame.emittedFlowCalls || 0;
          framePatch.argsIds = null;
          const prevArgsIds = activeResume ? activeResume.accumArgsIds : null;
          const sliceArgs = ctx.frame.argsIds;
          let nextAccumArgsIds = prevArgsIds;
          if (sliceArgs && sliceArgs.length > 0) {
            nextAccumArgsIds = prevArgsIds ? prevArgsIds.concat(sliceArgs) : sliceArgs.slice();
          }
          const pauseSnap = snapshotEpochs(ctx);
          ctx.walk.resumeCallOut = {
            fnId: calleeFn.id,
            instrId: instr && instr._id,
            userInvokeStart,
            callerPreHeapTrie,
            startRawPreCallHeap: rawPreCallHeap,
            startRestEntryCell: restEntryCell,
            startPreEp: preEp,
            startBaseEpochKey: baseEpochKey,
            startEpochKey: epochKey,
            startBuildMaskedEpochKey: buildMaskedEpochKey,
            startGetBaseCacheKey: getBaseCacheKey,
            startGetSiteCacheKey: getSiteCacheKey,
            startGetSiteCacheKeyNoFk: getSiteCacheKeyNoFk,
            startGetFpBaseKey: getFpBaseKey,
            startGetFpSiteKey: getFpSiteKey,
            startGetFpSiteKeyNoFk: getFpSiteKeyNoFk,
            startGetFpAnyPBaseKey: getFpAnyPBaseKey,
            startGetFpAnyPSiteKey: getFpAnyPSiteKey,
            startGetFpAnyPSiteKeyNoFk: getFpAnyPSiteKeyNoFk,
            startGetPureCacheKey: getPureCacheKey,
            startGetPureAnyPathKey: getPureAnyPathKey,
            startHasPureKeys: hasPureKeys,
            startGetHeapTag: getHeapTag,
            startGetStructCanon: getStructCanon,
            startGetAlphaCanon: getAlphaCanon,
            startBuildAlphaCanonFor: buildAlphaCanonFor,
            startDispatchedEvent: dispatchedEventBefore,
            startChannelMsg: channelMsgBefore,
            startGeneratorMeta: generatorMetaBefore,
            startCurrentScriptReads: currentScriptReadsBefore,
            startExactHoleId: exactHoleIdBefore,
            startActKeyOwnerMint: actKeyOwnerBefore,
            pathKey,
            cacheArgsFp,
            ownRecFixpoint,
            recPassSnap,
            recScope,
            sessionBox,
            preActId,
            walkInit,
            calleeInit,
            mintedVidPrefix,
            walkBaseHeap,
            pushedSregEntries,
            mergedLiveSlots,
            calleeSlotReadLog,
            calleeReadLog,
            calleeCalledFns,
            calleeCalledMemberKeys,
            calleeCalledUnknownMemberFns,
            calleeRootHeapUsedFns,
            calleeRecFpUsedFns,
            calleeNonCutoffStructFps,
            calleeExtraAncNeededFns,
            framePatch,
            sideEffBefore,
            recencySnap,
            accumArgsIds: nextAccumArgsIds,
            hitEntryDynKeys: (() => {
              const prev = activeResume ? activeResume.hitEntryDynKeys : null;
              const cur = ctx.walk.entryDynIdxHitKeys;
              if (!cur || cur.size === 0) return prev;
              const merged = prev ? new Set(prev) : new Set();
              for (const dk of cur) merged.add(dk);
              return merged;
            })(),
            accumFlows: (activeResume ? activeResume.accumFlows : 0) + ((ctx.epochs.flowEmit || 0) - sliceFlowsStart),
            accumTaintEscapes: (activeResume ? activeResume.accumTaintEscapes : 0) + ((ctx.taintEscapes ? ctx.taintEscapes.length : 0) - sliceTaintEscapesStart),
            accumInnerHtml: (activeResume ? activeResume.accumInnerHtml : 0) + ((ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0) - sliceInnerHtmlStart),
            accumCbs: (activeResume ? activeResume.accumCbs : 0) + ((ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0) - sliceCbsStart),
            accumPathObs: (activeResume ? activeResume.accumPathObs : 0) + ((ctx.epochs.pathObs || 0) - slicePathObsStart),
            accumPathPruned: (activeResume ? activeResume.accumPathPruned : 0) + ((ctx.epochs.pathPruned || 0) - slicePathPrunedStart),
            accumSinkObs: (activeResume ? activeResume.accumSinkObs : 0) + ((ctx.epochs.sinkObs || 0) - sliceSinkObsStart),
            accumSideOutput: (activeResume ? activeResume.accumSideOutput : 0) + ((ctx.epochs.sideOutput || 0) - sliceSideOutputStart),
            accumSiteAlloc: (activeResume ? activeResume.accumSiteAlloc : 0) + ((ctx.epochs.siteAlloc || 0) - sliceSiteAllocStart),
            accumForInKeyUsed: (activeResume ? activeResume.accumForInKeyUsed : 0) + ((ctx.epochs.forInKeyUsed || 0) - sliceForInKeyUsedStart),
            pausedEpochTag: epochCacheTag(pauseSnap, false, true),
            pausedJobInvalidated: pauseSnap.jobInvalidatedKey || '',
            pausedRecRollback: ctx.epochs.recRollback || 0,
            pausedFlowEmit: ctx.epochs.flowEmit || 0,
            pausedCbsLen: ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0,
            pausedCallsLen: ctx.calls ? ctx.calls.length : 0,
            pausedDomMutLen: ctx.domMutations ? ctx.domMutations.length : 0,
            pausedTaintEscapesLen: ctx.taintEscapes ? ctx.taintEscapes.length : 0,
            pausedInnerHtmlLen: ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0,
            canRollbackSideOutputs,
            epochShiftedDuringPause: !!(activeResume && activeResume._epochShiftedDuringPause),
            pausedJsonEscSize: ctx.opaque.jsonEscapedObjIds ? ctx.opaque.jsonEscapedObjIds.size : 0,
            pausedJsonProtoEscSize: ctx.opaque.jsonOrProtoEscapedObjIds ? ctx.opaque.jsonOrProtoEscapedObjIds.size : 0,
            pausedPwTotal: protoWriteTotal(),
          };
        }
        return res;
      }
      if (resuming) {
        completedResume = {
          hitEntryDynKeys: activeResume.hitEntryDynKeys,
          accumArgsIds: activeResume.accumArgsIds,
          accumFlows: activeResume.accumFlows + ((ctx.epochs.flowEmit || 0) - sliceFlowsStart),
          accumTaintEscapes: activeResume.accumTaintEscapes + ((ctx.taintEscapes ? ctx.taintEscapes.length : 0) - sliceTaintEscapesStart),
          accumInnerHtml: activeResume.accumInnerHtml + ((ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0) - sliceInnerHtmlStart),
          accumCbs: activeResume.accumCbs + ((ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0) - sliceCbsStart),
          accumPathObs: activeResume.accumPathObs + ((ctx.epochs.pathObs || 0) - slicePathObsStart),
          accumPathPruned: activeResume.accumPathPruned + ((ctx.epochs.pathPruned || 0) - slicePathPrunedStart),
          accumSinkObs: activeResume.accumSinkObs + ((ctx.epochs.sinkObs || 0) - sliceSinkObsStart),
          accumSideOutput: activeResume.accumSideOutput + ((ctx.epochs.sideOutput || 0) - sliceSideOutputStart),
          accumSiteAlloc: activeResume.accumSiteAlloc + ((ctx.epochs.siteAlloc || 0) - sliceSiteAllocStart),
          accumForInKeyUsed: activeResume.accumForInKeyUsed + ((ctx.epochs.forInKeyUsed || 0) - sliceForInKeyUsedStart),
        };
      }
      if (mintedVidPrefix && res) {
        const stripRawHeapMemo = new Map();
        const stripCellMemo = new Map();
        const stripHeap = (h) => {
          if (!h) return h;
          const rl = h._readLog;
          const raw = D.overlayWithoutReadLog(h);
          if (!raw || raw === walkBaseHeap) return h;
          if (stripRawHeapMemo.has(raw)) {
            const cachedRaw = stripRawHeapMemo.get(raw);
            if (cachedRaw === raw) return h;
            return rl !== undefined ? D.overlayWithReadLog(cachedRaw, rl) : cachedRaw;
          }
          const dk = findValIdDiffKeys(walkBaseHeap, raw);
          if (dk.length === 0) {
            stripRawHeapMemo.set(raw, raw);
            return h;
          }
          const nextRaw = remapValIdInHeapKeys(raw, dk, null, mintedVidPrefix, stripCellMemo);
          stripRawHeapMemo.set(raw, nextRaw);
          if (nextRaw === raw) return h;
          return rl !== undefined ? D.overlayWithReadLog(nextRaw, rl) : nextRaw;
        };
        const stripDynIdx = (di) => {
          if (!di) return di;
          let out = null;
          for (const dk in di) {
            const e = di[dk];
            if (!e || !e.val) continue;
            const nv = remapValIdInVal(e.val, null, mintedVidPrefix);
            if (nv !== e.val) {
              if (!out) out = Object.assign(Object.create(null), di);
              out[dk] = Object.freeze(Object.assign({}, e, { val: nv }));
            }
          }
          return out ? Object.freeze(out) : di;
        };
        const stripExitState = (st) => {
          if (!st) return st;
          let cur = st;
          const origDynIdx = cur.dynIdx;
          if (cur.heap) {
            const nH = stripHeap(cur.heap);
            if (nH !== cur.heap) cur = D.withHeap(cur, nH);
          }
          if (calleeFn.params && calleeFn.params.length > 0) {
            for (let pi = 0; pi < calleeFn.params.length; pi++) {
              const pr = calleeFn.params[pi];
              const pv = D.getReg(cur, pr);
              if (!pv) continue;
              const npv = remapValIdInVal(pv, null, mintedVidPrefix);
              if (npv !== pv) cur = D.setReg(cur, pr, npv);
            }
          }
          if (calleeFn._finalSlotRegs) {
            for (const sk in calleeFn._finalSlotRegs) {
              const sr = calleeFn._finalSlotRegs[sk];
              const sv = D.getReg(cur, sr);
              if (!sv) continue;
              const nsv = remapValIdInVal(sv, null, mintedVidPrefix);
              if (nsv !== sv) cur = D.setReg(cur, sr, nsv);
            }
          }
          if (origDynIdx) {
            const ndi = stripDynIdx(origDynIdx);
            if (ndi !== cur.dynIdx) cur = Object.freeze(Object.assign({}, cur, { dynIdx: ndi }));
          }
          return cur;
        };
        let patched = null;
        const nRet = remapValIdInVal(res.returnValue, null, mintedVidPrefix);
        if (nRet !== res.returnValue) patched = Object.assign({}, res, { returnValue: nRet });
        if (res.thrownValue) {
          const nThr = remapValIdInVal(res.thrownValue, null, mintedVidPrefix);
          if (nThr !== res.thrownValue) {
            patched = patched || Object.assign({}, res);
            patched.thrownValue = nThr;
          }
        }
        if (res.exitState) {
          const nES = stripExitState(res.exitState);
          if (nES !== res.exitState) {
            patched = patched || Object.assign({}, res);
            patched.exitState = nES;
          }
        }
        if (res.thrownState && res.thrownState.heap) {
          const nTH = stripHeap(res.thrownState.heap);
          if (nTH !== res.thrownState.heap) {
            patched = patched || Object.assign({}, res);
            patched.thrownState = D.withHeap(res.thrownState, nTH);
          }
        }
        if (Array.isArray(res.exitVariants) && res.exitVariants.length > 0) {
          let nEvs = null;
          for (let vi = 0; vi < res.exitVariants.length; vi++) {
            const ev = res.exitVariants[vi];
            if (!ev) continue;
            const nEv = stripExitState(ev);
            if (nEv !== ev) {
              if (!nEvs) nEvs = res.exitVariants.slice();
              nEvs[vi] = nEv;
            }
          }
          if (nEvs) {
            patched = patched || Object.assign({}, res);
            patched.exitVariants = nEvs;
          }
        }
        if (Array.isArray(res.exitVariantReturns) && res.exitVariantReturns.length > 0) {
          let nEvR = null;
          for (let vi = 0; vi < res.exitVariantReturns.length; vi++) {
            const rv = res.exitVariantReturns[vi];
            const nrv = remapValIdInVal(rv, null, mintedVidPrefix);
            if (nrv !== rv) {
              if (!nEvR) nEvR = res.exitVariantReturns.slice();
              nEvR[vi] = nrv;
            }
          }
          if (nEvR) {
            patched = patched || Object.assign({}, res);
            patched.exitVariantReturns = nEvR;
          }
        }
        if (calleeReadLog && calleeReadLog._uwWrites && calleeReadLog._uwWrites.size > 0) {
          for (const [bk, info] of calleeReadLog._uwWrites) {
            if (!info) continue;
            const nv = info.val ? remapValIdInVal(info.val, null, mintedVidPrefix) : info.val;
            const nk = info.keyMeta ? remapValIdInVal(info.keyMeta, null, mintedVidPrefix) : info.keyMeta;
            if (nv !== info.val || nk !== info.keyMeta) {
              calleeReadLog._uwWrites.set(bk, { val: nv, keyMeta: nk });
            }
          }
        }
        if (calleeReadLog && calleeReadLog._arrPushWrites && calleeReadLog._arrPushWrites.size > 0) {
          for (const [oid, info] of calleeReadLog._arrPushWrites) {
            if (!info || !info.pushedVal) continue;
            const nv = remapValIdInVal(info.pushedVal, null, mintedVidPrefix);
            if (nv !== info.pushedVal) {
              calleeReadLog._arrPushWrites.set(oid, { oldLo: info.oldLo, pushedVal: nv });
            }
          }
        }
        if (calleeReadLog && calleeReadLog._recencyJoinWrites && calleeReadLog._recencyJoinWrites.size > 0) {
          for (const [oid, info] of calleeReadLog._recencyJoinWrites) {
            if (!info) continue;
            let changed = false;
            const nExit = info.exitSummaryCell ? remapValIdInCell(info.exitSummaryCell, null, mintedVidPrefix) : info.exitSummaryCell;
            if (nExit !== info.exitSummaryCell) changed = true;
            let nByPost = info.byPostCell;
            if (info.byPostCell && info.byPostCell.size > 0) {
              let mapDirty = false;
              const rebuilt = new Map();
              for (const [pc, sc] of info.byPostCell) {
                const npc = remapValIdInCell(pc, null, mintedVidPrefix);
                const nsc = remapValIdInCell(sc, null, mintedVidPrefix);
                if (npc !== pc || nsc !== sc) mapDirty = true;
                rebuilt.set(npc, nsc);
              }
              if (mapDirty) { nByPost = rebuilt; changed = true; }
            }
            if (changed) {
              calleeReadLog._recencyJoinWrites.set(oid, { byPostCell: nByPost, exitSummaryCell: nExit, allocFnId: info.allocFnId || null });
            }
          }
        }
        if (patched) res = patched;
      }
      if (ctx.frame.recencyAllocs && ctx.frame.recencyAllocs.size > 0 && res) {
        const noActiveRec = !ownRecFixpoint ||
          (!ownRecFixpoint.cutoffHit && !ownRecFixpoint.delegatedTo && ownRecFixpoint.pass === 1);
        const wouldHoist = !!(
          savedCallFrame && savedCallFrame.recencyPreHeap &&
          noActiveRec && !isRecursive && !existingRecRoot && !enclosingSccHead &&
          !res.alwaysThrows && !(res.thrownStates && res.thrownStates.length > 0) &&
          (!Array.isArray(res.exitVariants) || res.exitVariants.length <= 2) &&
          res.returnValue
        );
        const callerAllowsHoist = !state.callStack || state.callStack.length === 0 ||
          !callStackInOpaqueLoop(state.callStack, callerInLoopBlock);
        if (wouldHoist && !callerAllowsHoist) {
          ctx.frame.usedRecvAllowDeepFalse = true;
        }
        const canHoist = wouldHoist && callerAllowsHoist;
        const hoistedOut = canHoist ? new Map() : null;
        res = foldRecencyAllocs(
          ctx, calleeFn, res, ctx.frame.recencyAllocs,
          ctx.frame.recencyPreHeap || rawPreCallHeap, recencySnap,
          canHoist ? {
            callerRecencyPreHeap: savedCallFrame.recencyPreHeap,
            callerRecencyAllocs: savedCallFrame.recencyAllocs,
            callerRolledOverRecencyIds: savedCallFrame.rolledOverRecencyIds,
            callPreHeap: rawPreCallHeap,
            hoistedOut,
            calleeReadLog,
          } : { callPreHeap: rawPreCallHeap, calleeReadLog }
        );
        for (const rid of ctx.frame.recencyAllocs.keys()) {
          if (D.overlayGetRaw(rawPreCallHeap, rid) !== undefined) {
            calleeHoistedRolledOver = true;
            if ((!hoistedOut || !hoistedOut.has(rid)) && savedCallFrame && savedCallFrame.recencyAllocs) {
              savedCallFrame.recencyAllocs.delete(rid);
              if (savedCallFrame.recencyCleanHeaps) savedCallFrame.recencyCleanHeaps.delete(rid);
            }
          }
        }
        if (hoistedOut && hoistedOut.size > 0) {
          if (!savedCallFrame.recencyAllocs) savedCallFrame.recencyAllocs = new Map();
          const pairs = [];
          for (const [rid, baseId] of hoistedOut) {
            savedCallFrame.recencyAllocs.set(rid, baseId);
            const ch = ctx.frame.recencyCleanHeaps && ctx.frame.recencyCleanHeaps.get(rid);
            if (ch) {
              if (!savedCallFrame.recencyCleanHeaps) savedCallFrame.recencyCleanHeaps = new Map();
              savedCallFrame.recencyCleanHeaps.set(rid, ch);
            }
            if (D.overlayGetRaw(rawPreCallHeap, rid) !== undefined) {
              calleeHoistedRolledOver = true;
            }
            pairs.push([rid, baseId]);
          }
          calleeHoistedRecency = pairs;
        }
      }
      return res;
      };
      if (rawRes && typeof rawRes.then === 'function') {
        walkHandedOff = true;
        return (async () => {
          try {
            return finishWalk(await rawRes);
          } finally {
            cleanupWalk();
          }
        })();
      }
      return finishWalk(rawRes);
    } finally {
      if (!walkHandedOff) cleanupWalk();
    }
  };
  const findAncestorInPass1Cutoff = () => {
    if (!Array.isArray(state.callStack)) return null;
    for (let ci = 0; ci < state.callStack.length; ci++) {
      const fr = state.callStack[ci];
      if (fr && fr.recFixpoint && !fr.recFixpoint.delegatedTo &&
          fr.recFixpoint.pass === 1 && fr.recFixpoint.cutoffHit &&
          (fr.recFixpoint.cutoffUsedRet || fr.recFixpoint.cutoffUsedArgObj)) {
        let touched = calleeCalledFns.has(fr.funcId);
        if (!touched && ancCutoffSnap) {
          for (let ai = 0; ai < ancCutoffSnap.length; ai++) {
            const sn = ancCutoffSnap[ai];
            if (sn.rf === fr.recFixpoint &&
                (sn.rf.cutoffCount !== sn.count || (sn.rf.obsCount || 0) !== sn.obsCount)) {
              touched = true;
              break;
            }
          }
        }
        if (touched) return fr;
      }
    }
    return null;
  };
  const deferToPass1Anc = (ancFr) => {
    deferredOwnRecFixpoint = true;
    if (ancFr && ancFr.recFixpoint && calleeCalledFns.has(ancFr.funcId)) {
      const targetHead = delegateSccMember(ancFr.recFixpoint, ownRecFixpoint, recMemberKey, ctx.typeDB);
      if (targetHead && calleeResult) {
        const delExitHeap = calleeResult.exitState
          ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
          : null;
        const mObs = getOrCreateSccObs(targetHead, recMemberKey);
        recordRecPassObservation(
          mObs, rawPreCallHeap, delExitHeap,
          thisValue, effectiveArgs, calleeResult.returnValue,
          !!calleeResult.alwaysThrows, ctx.typeDB
        );
        if (targetHead.headFrame && targetHead.headFrame.funcId === calleeFn.id &&
            (targetHead.headFrame.argFnKey || '') === (recursionFrame.argFnKey || '') &&
            targetHead.obs) {
          mergeRecPassObs(targetHead.obs, mObs, ctx.typeDB);
        }
        targetHead.obsCount = (targetHead.obsCount || 0) + 1;
      }
    }
  };
  const nestedHeadRf = (!ownRecFixpoint && existingRecRoot && existingRecRoot.recFixpoint)
    ? resolveEffectiveHeadRf(existingRecRoot.recFixpoint)
    : null;
  const nestedHeadCutoffBefore = nestedHeadRf ? (nestedHeadRf.cutoffCount || 0) : 0;
  let deferredOwnRecFixpoint = false;
  let recordedIntoHeadRf = null;
  let ownRecConverged = false;
  const propagateAllocGuardsToParent = () => {
    if (calleeDeadGcObjIds && calleeDeadGcObjIds.length > 0) {
      if (!ctx.frame.deadGcObjIds) ctx.frame.deadGcObjIds = new Set();
      for (let di = 0; di < calleeDeadGcObjIds.length; di++) {
        ctx.frame.deadGcObjIds.add(calleeDeadGcObjIds[di]);
      }
    }
    if (calleeUnaliasedObjIds && calleeUnaliasedObjIds.length > 0) {
      if (!ctx.frame.unaliasedObjIds) ctx.frame.unaliasedObjIds = new Set();
      for (let ui = 0; ui < calleeUnaliasedObjIds.length; ui++) {
        ctx.frame.unaliasedObjIds.add(calleeUnaliasedObjIds[ui]);
      }
    }
    if (calleeStackAllocObjIds && calleeStackAllocObjIds.length > 0) {
      if (!ctx.frame.stackAllocObjIds) ctx.frame.stackAllocObjIds = new Set();
      for (let si = 0; si < calleeStackAllocObjIds.length; si++) {
        ctx.frame.stackAllocObjIds.add(calleeStackAllocObjIds[si]);
      }
    }
    if (calleeRecvAllocObjIds && calleeRecvAllocObjIds.length > 0) {
      for (let ri = 0; ri < calleeRecvAllocObjIds.length; ri++) {
        const bid = calleeRecvAllocObjIds[ri][0];
        const tids = calleeRecvAllocObjIds[ri][1];
        for (let ti = 0; ti < tids.length; ti++) {
          if (D.overlayGetRaw(rawPreCallHeap, tids[ti]) === undefined) continue;
          if (!ctx.frame.recvAllocObjIds) ctx.frame.recvAllocObjIds = new Map();
          let ps = ctx.frame.recvAllocObjIds.get(bid);
          if (!ps) { ps = new Set(); ctx.frame.recvAllocObjIds.set(bid, ps); }
          ps.add(tids[ti]);
        }
      }
    }
  };
  const slicedReturn = () => {
    popRecScope(false);
    propagateAllocGuardsToParent();
    if (ctx && ctx.profiler) profilerRecordSummaryStoreSkip(ctx.profiler, calleeFn, 'sliced');
    ctx.step.instrSliced = true;
    return { calleeDeadGcObjIds, calleeInit, calleeResult, calleeShrunkArrLength, calleeStackAllocObjIds, callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit, splitChangedParamIndices, splitDiscPropPairs };
  };
  const afterFirstWalk = (firstWalkRes) => {
  calleeResult = firstWalkRes;
  if (calleeResult && calleeResult.sliced) {
    return slicedReturn();
  }
  if (ownRecFixpoint && ownRecFixpoint.delegatedTo) {
    const targetHead = resolveEffectiveHeadRf(ownRecFixpoint);
    if (targetHead && calleeResult) {
      const mKey = ownRecFixpoint.delegatedMemberKey || recMemberKey;
      const delExitHeap = calleeResult.exitState
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      const mObs = getOrCreateSccObs(targetHead, mKey);
      recordRecPassObservation(
        mObs, rawPreCallHeap, delExitHeap,
        thisValue, effectiveArgs, calleeResult.returnValue,
        !!calleeResult.alwaysThrows, ctx.typeDB
      );
      if (ownRecFixpoint.obs) mergeRecPassObs(mObs, ownRecFixpoint.obs, ctx.typeDB);
      if (targetHead.headFrame && targetHead.headFrame.funcId === calleeFn.id &&
          (targetHead.headFrame.argFnKey || '') === (recursionFrame.argFnKey || '') &&
          targetHead.obs) {
        mergeRecPassObs(targetHead.obs, mObs, ctx.typeDB);
      }
      targetHead.obsCount = (targetHead.obsCount || 0) + 1;
      recordedIntoHeadRf = targetHead;
    }
  } else if (nestedHeadRf && !nestedHeadRf.delegatedTo && nestedHeadRf.obs && calleeResult &&
      (nestedHeadRf.cutoffCount || 0) !== nestedHeadCutoffBefore) {
    const nestedExitHeap = calleeResult.exitState
      ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
      : null;
    recordRecPassObservation(
      nestedHeadRf.obs, rawPreCallHeap, nestedExitHeap,
      thisValue, effectiveArgs, calleeResult.returnValue,
      !!calleeResult.alwaysThrows, ctx.typeDB
    );
    nestedHeadRf.obsCount = (nestedHeadRf.obsCount || 0) + 1;
    recordedIntoHeadRf = nestedHeadRf;
  } else if (ownRecFixpoint && ownRecFixpoint.cutoffHit &&
      (ownRecFixpoint.cutoffUsedRet || ownRecFixpoint.cutoffUsedArgObj)) {
    const pass1Anc = findAncestorInPass1Cutoff();
    if (pass1Anc) {
      deferToPass1Anc(pass1Anc);
    } else {
    const p1ExitHeap = (calleeResult && calleeResult.exitState)
      ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
      : null;
    recordRecPassObservation(
      ownRecFixpoint.obs, rawPreCallHeap, p1ExitHeap,
      thisValue, effectiveArgs,
      calleeResult ? calleeResult.returnValue : null,
      !!(calleeResult && calleeResult.alwaysThrows), ctx.typeDB
    );
    let p1Unsafe = !!ownRecFixpoint.obs.unsafeMeta ||
      !!(ownRecFixpoint.cutoffUsedRet && !ownRecFixpoint.obs.hadNormalReturn &&
        !(calleeResult && calleeResult.alwaysThrows));
    if (!p1Unsafe && ownRecFixpoint.sccObs && ownRecFixpoint.sccObs.size > 0) {
      for (const [, mObs] of ownRecFixpoint.sccObs) {
        if (mObs && mObs.unsafeMeta) { p1Unsafe = true; break; }
      }
    }
    if (p1Unsafe) {
      if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, 1, false, ownRecFixpoint.obs.unsafeMeta ? 'unsafeMeta' : 'noBaseCaseReturn');
      ownRecFixpoint.topFallback = true;
      ownRecFixpoint.pass = 2;
    } else {
      ownRecFixpoint.summary = ownRecFixpoint.obs;
      if ((ownRecFixpoint.sccMembers && ownRecFixpoint.sccMembers.size > 0) ||
          (ownRecFixpoint.sccObs && ownRecFixpoint.sccObs.size > 0)) {
        const nextSccSums = new Map();
        if (ownRecFixpoint.sccObs) {
          if (!ownRecFixpoint.sccMembers) ownRecFixpoint.sccMembers = new Set();
          for (const [mk, mObs] of ownRecFixpoint.sccObs) {
            ownRecFixpoint.sccMembers.add(mk);
            nextSccSums.set(mk, mObs);
          }
        }
        ownRecFixpoint.sccSummaries = nextSccSums;
      }
      ownRecFixpoint.pass = 2;
    }
    const prepNextFixpointPass = () => {
      if (checkBudget(ctx.budget, calleeFn, null, false)) {
        if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, ownRecFixpoint.pass, false, 'budget');
        return false;
      }
      const loopAnc = findAncestorInPass1Cutoff();
      if (loopAnc) { deferToPass1Anc(loopAnc); return false; }
      activeResume = null;
      completedResume = null;
      rollbackCtxForRecPass(ctx, recPassSnap, !canRollbackSideOutputs, recScope);
      ownRecFixpoint.obs = createRecPassObs();
      ownRecFixpoint.sccObs = ownRecFixpoint.sccMembers ? new Map() : null;
      ownRecFixpoint.sccMemberAddedThisPass = false;
      ownRecFixpoint.obsCount = 0;
      ownRecFixpoint._obsSnap = null;
      ownRecFixpoint._sccObsSnap = null;
      ownRecFixpoint._obsSnapCount = -1;
      ownRecFixpoint._obsSnapPass = -1;
      ownRecFixpoint.passCache = new Map();
      ownRecFixpoint.promotableEntries = null;
      ownRecFixpoint.passCutoffSubsumeOk = true;
      ownRecFixpoint.passCutoffMutatedKeys = null;
      ancCutoffSnap = snapshotAncestorRecCutoffs(state.callStack);
      if (calleeReadLog) {
        calleeReadLog.clear();
        if (calleeReadLog._full) calleeReadLog._full.clear();
        if (calleeReadLog._fields) calleeReadLog._fields.clear();
        if (calleeReadLog._auxMeta) calleeReadLog._auxMeta.clear();
        calleeReadLog._uwQueries = null;
        calleeReadLog._uwQueryKeys = null;
        calleeReadLog._uwWrites = null;
        calleeReadLog._arrPushWrites = null;
        calleeReadLog._recencyJoinWrites = null;
        calleeReadLog._freshAllocs = null;
        calleeReadLog._freshMrabAllocs = null;
        delete calleeReadLog._fullScan;
      }
      if (calleeSlotReadLog) calleeSlotReadLog.clear();
      calleeBranchSyms.clear();
      calleeCalledFns.clear();
      calleeCalledMemberKeys.clear();
      calleeCalledUnknownMemberFns.clear();
      framePatch.taintReachChecks = null;
      framePatch.usedRecvAllowDeepFalse = false;
      framePatch.siteAllocDepthFns = null;
      framePatch.siteCtxFlags = 0;
      framePatch.usedEnvCellFns = null;
      framePatch.observedPromiseBox = false;
      framePatch.observedSingletonId = false;
      framePatch.emittedFlows = null;
      framePatch.emittedFlowCalls = 0;
      calleeRootHeapUsedFns.clear();
      calleeRecFpUsedFns.clear();
      calleeNonCutoffStructFps.clear();
      calleeExtraAncNeededFns.clear();
      sideEffBefore = snapshotCtxSideEffects();
      flowsBefore = ctx.epochs.flowEmit || 0;
      taintEscapesBefore = ctx.taintEscapes ? ctx.taintEscapes.length : 0;
      innerHtmlBefore = ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0;
      cbsBefore = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      pathObsBefore = ctx.epochs.pathObs || 0;
      pathPrunedBefore = ctx.epochs.pathPruned || 0;
      sinkObsBefore = ctx.epochs.sinkObs || 0;
      sideOutputBefore = ctx.epochs.sideOutput || 0;
      siteAllocBefore = ctx.epochs.siteAlloc || 0;
      forInKeyUsedBefore = ctx.epochs.forInKeyUsed || 0;
      closureEnvAllocBefore = ctx.walk && ctx.walk.closureEnvAllocLog ? ctx.walk.closureEnvAllocLog.length : 0;
      return true;
    };
    const finishFixpointPass = (passWalkRes) => {
      calleeResult = passWalkRes;
      if (calleeResult && calleeResult.sliced) return 'sliced';
      if (ownRecFixpoint.topFallback) {
        if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, ownRecFixpoint.pass, false, 'topFallback');
        return 'break';
      }
      const postAnc = findAncestorInPass1Cutoff();
      if (postAnc) { deferToPass1Anc(postAnc); return 'break'; }
      const curExitHeap = (calleeResult && calleeResult.exitState)
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      recordRecPassObservation(
        ownRecFixpoint.obs, rawPreCallHeap, curExitHeap,
        thisValue, effectiveArgs,
        calleeResult ? calleeResult.returnValue : null,
        !!(calleeResult && calleeResult.alwaysThrows), ctx.typeDB
      );
      const subDiag = ctx.profiler ? { reason: null } : null;
      let jointConverged = !ownRecFixpoint.sccMemberAddedThisPass &&
        recSummarySubsumes(ownRecFixpoint.obs, ownRecFixpoint.summary, ctx.typeDB, subDiag);
      if (jointConverged && ownRecFixpoint.sccObs && ownRecFixpoint.sccObs.size > 0) {
        for (const [mk, mObs] of ownRecFixpoint.sccObs) {
          const prevS = ownRecFixpoint.sccSummaries ? ownRecFixpoint.sccSummaries.get(mk) : null;
          const mDiag = subDiag ? { reason: null } : null;
          if (!prevS || !recSummarySubsumes(mObs, prevS, ctx.typeDB, mDiag)) {
            if (subDiag) subDiag.reason = 'scc:' + mk + ':' + (mDiag && mDiag.reason ? mDiag.reason : 'noSummary');
            jointConverged = false;
            break;
          }
        }
      }
      if (jointConverged) {
        if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, ownRecFixpoint.pass, true, 'ok');
        ownRecConverged = true;
        return 'break';
      }
      if (ctx.profiler) {
        const failR = ownRecFixpoint.sccMemberAddedThisPass ? 'sccMemberAdded' : (subDiag && subDiag.reason);
        profilerRecordRecFixpoint(ctx.profiler, calleeFn, ownRecFixpoint.pass, false, failR);
      }
      ownRecFixpoint.summary = widenRecSummary(
        ownRecFixpoint.summary, ownRecFixpoint.obs, ctx.typeDB, ownRecFixpoint.widenState
      );
      let anyUnsafe = !!ownRecFixpoint.summary.unsafeMeta;
      if ((ownRecFixpoint.sccMembers && ownRecFixpoint.sccMembers.size > 0) ||
          (ownRecFixpoint.sccObs && ownRecFixpoint.sccObs.size > 0)) {
        const nextSccSums = new Map();
        if (ownRecFixpoint.sccSummaries) {
          for (const [mk, ps] of ownRecFixpoint.sccSummaries) nextSccSums.set(mk, ps);
        }
        if (ownRecFixpoint.sccObs) {
          if (!ownRecFixpoint.sccMembers) ownRecFixpoint.sccMembers = new Set();
          if (!ownRecFixpoint.sccWidenStates) ownRecFixpoint.sccWidenStates = new Map();
          for (const [mk, mObs] of ownRecFixpoint.sccObs) {
            ownRecFixpoint.sccMembers.add(mk);
            const prevS = nextSccSums.get(mk);
            let mWs = ownRecFixpoint.sccWidenStates.get(mk);
            if (!mWs) {
              mWs = { keyGrownOids: new Set(), symKeyGrownParams: new Set() };
              ownRecFixpoint.sccWidenStates.set(mk, mWs);
            }
            const widened = prevS ? widenRecSummary(prevS, mObs, ctx.typeDB, mWs) : mObs;
            if (widened && widened.unsafeMeta) anyUnsafe = true;
            nextSccSums.set(mk, widened);
          }
        }
        ownRecFixpoint.sccSummaries = nextSccSums;
      }
      if (anyUnsafe) ownRecFixpoint.topFallback = true;
      ownRecFixpoint.pass++;
      return 'continue';
    };
    while (prepNextFixpointPass()) {
      const passRaw = runCalleeWalk(false);
      if (passRaw && typeof passRaw.then === 'function') {
        return (async () => {
          let st = finishFixpointPass(await passRaw);
          if (st === 'sliced') return slicedReturn();
          while (st === 'continue' && prepNextFixpointPass()) {
            st = finishFixpointPass(await runCalleeWalk(false));
            if (st === 'sliced') return slicedReturn();
          }
          return finishPostFixpoint();
        })();
      }
      const st = finishFixpointPass(passRaw);
      if (st === 'sliced') return slicedReturn();
      if (st === 'break') break;
    }
    }
  }
  return finishPostFixpoint();
  };
  pushRecScope();
  const firstWalkRaw = runCalleeWalk(!!ownRecFixpoint);
  if (firstWalkRaw && typeof firstWalkRaw.then === 'function') {
    return firstWalkRaw.then(afterFirstWalk);
  }
  return afterFirstWalk(firstWalkRaw);

  function finishPostFixpoint() {
  popRecScope(true);
  let ancestorCutoffsClean = true;
  let passCacheStoreRf = null;
  let cutoffStoreRf = null;
  let obsStoreRf = null;
  let passCacheHitList = null;
  if (ancCutoffSnap) {
    for (let ai = 0; ai < ancCutoffSnap.length; ai++) {
      const sn = ancCutoffSnap[ai];
      const cutoffInc = sn.rf.cutoffCount !== sn.count;
      const obsInc = (sn.rf.obsCount || 0) !== sn.obsCount;
      if (cutoffInc || obsInc) {
        ancestorCutoffsClean = false;
        if (!passCacheHitList) passCacheHitList = [];
        let obsSnap = null;
        let sccObsSnap = null;
        if (obsInc) {
          const curObsCount = sn.rf.obsCount || 0;
          if (sn.rf._obsSnapCount === curObsCount && sn.rf._obsSnapPass === sn.rf.pass && sn.rf._obsSnap) {
            obsSnap = sn.rf._obsSnap;
            sccObsSnap = sn.rf._sccObsSnap || null;
          } else {
            obsSnap = cloneRecPassObs(sn.rf.obs);
            if (sn.rf.sccObs && sn.rf.sccObs.size > 0) {
              sccObsSnap = new Map();
              for (const [mk, mObs] of sn.rf.sccObs) sccObsSnap.set(mk, cloneRecPassObs(mObs));
            }
            sn.rf._obsSnap = obsSnap;
            sn.rf._sccObsSnap = sccObsSnap;
            sn.rf._obsSnapCount = curObsCount;
            sn.rf._obsSnapPass = sn.rf.pass;
          }
        }
        passCacheHitList.push({
          rf: sn.rf,
          funcId: sn.funcId,
          argFnKey: sn.argFnKey,
          argBoolKey: sn.argBoolKey || '',
          pass: sn.rf.pass,
          topFallback: !!sn.rf.topFallback,
          summary: sn.rf.summary,
          sccSummaries: sn.rf.sccSummaries || null,
          sccMemberCount: sn.rf.sccMembers ? sn.rf.sccMembers.size : 0,
          sccMembers: sn.rf.sccMembers ? new Set(sn.rf.sccMembers) : null,
          cutoffInc,
          obsInc,
          obsSnap,
          sccObsSnap,
          flags: cutoffInc ? {
            hit: sn.rf.cutoffHit,
            usedRet: sn.rf.cutoffUsedRet,
            usedArgObj: sn.rf.cutoffUsedArgObj,
            sccMemberAdded: !!sn.rf.sccMemberAddedThisPass,
          } : null,
        });
        // Scope cutoff-dependent entries to the INNERMOST cutoff-affected
        // recFixpoint so advancing/exiting that pass discards stale entries
        // cleanly instead of stranding them on an outer obsInc-only frame.
        if (cutoffInc) cutoffStoreRf = sn.rf;
        else if (!obsStoreRf) obsStoreRf = sn.rf;
      }
    }
    passCacheStoreRf = cutoffStoreRf || obsStoreRf;
  }
  if (deferredOwnRecFixpoint && ancestorCutoffsClean) {
    ancestorCutoffsClean = false;
    if (Array.isArray(state.callStack)) {
      for (let ci = 0; ci < state.callStack.length; ci++) {
        const fr = state.callStack[ci];
        if (fr && fr.recFixpoint && !fr.recFixpoint.delegatedTo &&
            fr.recFixpoint.pass === 1 && fr.recFixpoint.cutoffHit &&
            (fr.recFixpoint.cutoffUsedRet || fr.recFixpoint.cutoffUsedArgObj)) {
          passCacheStoreRf = fr.recFixpoint;
          passCacheHitList = [{
            rf: fr.recFixpoint,
            funcId: fr.funcId,
            argFnKey: fr.argFnKey || '',
            argBoolKey: fr.argBoolKey || '',
            pass: fr.recFixpoint.pass,
            topFallback: !!fr.recFixpoint.topFallback,
            summary: fr.recFixpoint.summary,
            sccSummaries: fr.recFixpoint.sccSummaries || null,
            sccMemberCount: fr.recFixpoint.sccMembers ? fr.recFixpoint.sccMembers.size : 0,
            sccMembers: fr.recFixpoint.sccMembers ? new Set(fr.recFixpoint.sccMembers) : null,
            cutoffInc: false,
            obsInc: false,
            flags: null,
          }];
          break;
        }
      }
    }
  }
  const passCacheHasCutoff = !!(deferredOwnRecFixpoint ||
    (passCacheHitList && passCacheHitList.some(h => h.cutoffInc)));
  const canPromoteOwnRec = !!(ownRecFixpoint && ownRecConverged && !passCacheHasCutoff && !deferredOwnRecFixpoint &&
    !(ctx.budget && ctx.budget.exceeded) && !(calleeResult && (calleeResult.partial || calleeResult.sliced)) &&
    ownRecFixpoint.promotableEntries && ownRecFixpoint.promotableEntries.length > 0);
  if (parentCalledFns && calleeCalledFns.size > 0) {
    for (const fid of calleeCalledFns) parentCalledFns.add(fid);
  }
  if (parentCalledMemberKeys && calleeCalledMemberKeys.size > 0) {
    for (const mk of calleeCalledMemberKeys) parentCalledMemberKeys.add(mk);
  }
  if (parentCalledUnknownMemberFns && calleeCalledUnknownMemberFns.size > 0) {
    for (const fid of calleeCalledUnknownMemberFns) parentCalledUnknownMemberFns.add(fid);
  }
  if (parentRootHeapUsedFns && calleeRootHeapUsedFns.size > 0) {
    for (const fid of calleeRootHeapUsedFns) parentRootHeapUsedFns.add(fid);
  }
  if (parentRecFpUsedFns && calleeRecFpUsedFns.size > 0) {
    for (const fid of calleeRecFpUsedFns) parentRecFpUsedFns.add(fid);
  }
  if (parentNonCutoffStructFps && calleeNonCutoffStructFps.size > 0) {
    for (const [fid, ncSet] of calleeNonCutoffStructFps) {
      let pSet = parentNonCutoffStructFps.get(fid);
      if (!pSet) { pSet = new Set(); parentNonCutoffStructFps.set(fid, pSet); }
      for (const fp of ncSet) pSet.add(fp);
    }
  }
  if (parentExtraAncNeededFns && calleeExtraAncNeededFns.size > 0) {
    for (const fid of calleeExtraAncNeededFns) parentExtraAncNeededFns.add(fid);
  }
  if (parentBranchTestSyms && calleeBranchSyms.size > 0) {
    for (const sn of calleeBranchSyms) parentBranchTestSyms.add(sn);
  }
  if (completedResume) {
    flowsBefore = 0;
    taintEscapesBefore = 0;
    innerHtmlBefore = 0;
    cbsBefore = 0;
    pathObsBefore = (ctx.epochs.pathObs || 0) - completedResume.accumPathObs;
    pathPrunedBefore = (ctx.epochs.pathPruned || 0) - completedResume.accumPathPruned;
    sinkObsBefore = (ctx.epochs.sinkObs || 0) - completedResume.accumSinkObs;
    sideOutputBefore = (ctx.epochs.sideOutput || 0) - completedResume.accumSideOutput;
    siteAllocBefore = (ctx.epochs.siteAlloc || 0) - completedResume.accumSiteAlloc;
    forInKeyUsedBefore = (ctx.epochs.forInKeyUsed || 0) - completedResume.accumForInKeyUsed;
  }
  const flowsAfter = completedResume ? completedResume.accumFlows : (ctx.epochs.flowEmit || 0);
  const taintEscapesAfter = completedResume ? completedResume.accumTaintEscapes : (ctx.taintEscapes ? ctx.taintEscapes.length : 0);
  const innerHtmlAfter = completedResume ? completedResume.accumInnerHtml : (ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0);
  const cbsAfter = completedResume ? completedResume.accumCbs : (ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0);
  let rawExitHeap = (calleeResult && calleeResult.exitState)
    ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
    : null;
  let rawThrownHeap = (calleeResult && calleeResult.thrownHeap)
    ? D.overlayWithoutReadLog(calleeResult.thrownHeap)
    : null;
  // Memoize `D.overlaysDelta(rawPreCallHeap, h).keys` by immutable heap `h`
  // across canonicalization, env-escape scanning, dead-local GC, exit-split
  // discrimination, and summary-cache storage within this call.
  const deltaKeyCache = new Map();
  const getDeltaKeys = (h) => {
    if (!h || h === rawPreCallHeap) return null;
    let ks = deltaKeyCache.get(h);
    if (ks === undefined) {
      ks = D.overlaysDelta(rawPreCallHeap, h).keys;
      deltaKeyCache.set(h, ks);
    }
    return ks;
  };
  const needKeyOwnerRemap = ((ctx.epochs.actKeyOwnerMint || 0) !== actKeyOwnerBefore) ||
    ((ctx.epochs.seTokMint || 0) !== 0);
  if (needKeyOwnerRemap && calleeResult && calleeResult._actId != null && !calleeResult.alwaysThrows &&
      !calleeFn.isAsync && !calleeFn.isGenerator) {
    const calleeActPrefix = 'reg:' + calleeFn.id + '#' + calleeResult._actId + ':';
    const calleeToCanon = new Map();
    if (Array.isArray(calleeFn.params)) {
      for (let pi = 0; pi < calleeFn.params.length; pi++) {
        if (pi === calleeFn.restParamIndex) continue;
        const pr = calleeFn.params[pi];
        if (pr != null) {
          calleeToCanon.set(calleeActPrefix + pr, 'p:' + pi);
          calleeToCanon.set('s' + calleeActPrefix + pr, 'sp:' + pi);
        }
      }
    }
    const canonHit = { mapped: false };
    const storeSeOpt = { fromEpoch: (ctx && ctx.epochs.arrShrink) || 0, toTag: 'EXIT' };
    const nextRet = remapValKeyOwners(calleeResult.returnValue, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
    let nextRawExitHeap = rawExitHeap;
    const preCanonExitHeap = rawExitHeap;
    if (rawExitHeap && rawExitHeap !== rawPreCallHeap) {
      const dKeys = getDeltaKeys(rawExitHeap);
      if (dKeys && dKeys.size > 0) {
        nextRawExitHeap = remapHeapDeltaKeyOwners(rawExitHeap, dKeys, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
      }
    }
    let nextEvs = null;
    if (Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length > 0) {
      const remappedVarHeaps = new Map();
      if (preCanonExitHeap) remappedVarHeaps.set(preCanonExitHeap, nextRawExitHeap);
      for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
        const ev = calleeResult.exitVariants[vi];
        if (!ev || !ev.heap) continue;
        const rawVh = D.overlayWithoutReadLog(ev.heap);
        if (!rawVh || rawVh === rawPreCallHeap) continue;
        let nextVh;
        if (remappedVarHeaps.has(rawVh)) {
          nextVh = remappedVarHeaps.get(rawVh);
        } else {
          const dKeys = getDeltaKeys(rawVh);
          nextVh = (dKeys && dKeys.size > 0)
            ? remapHeapDeltaKeyOwners(rawVh, dKeys, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt)
            : rawVh;
          remappedVarHeaps.set(rawVh, nextVh);
        }
        if (nextVh !== rawVh) {
          if (!nextEvs) nextEvs = calleeResult.exitVariants.slice();
          nextEvs[vi] = D.withHeap(ev, nextVh);
        }
      }
    }
    let nextEvRets = null;
    if (Array.isArray(calleeResult.exitVariantReturns) && calleeResult.exitVariantReturns.length > 0) {
      for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
        const rv = calleeResult.exitVariantReturns[vi];
        const nrv = remapValKeyOwners(rv, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
        if (nrv !== rv) {
          if (!nextEvRets) nextEvRets = calleeResult.exitVariantReturns.slice();
          nextEvRets[vi] = nrv;
        }
      }
    }
    if (calleeReadLog && calleeReadLog._uwWrites && calleeReadLog._uwWrites.size > 0) {
      for (const [bk, info] of calleeReadLog._uwWrites) {
        if (!info) continue;
        const nv = info.val ? remapValKeyOwners(info.val, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt) : info.val;
        const nk = info.keyMeta ? remapValKeyOwners(info.keyMeta, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt) : info.keyMeta;
        if (nv !== info.val || nk !== info.keyMeta) {
          calleeReadLog._uwWrites.set(bk, { val: nv, keyMeta: nk });
        }
      }
    }
    if (calleeReadLog && calleeReadLog._arrPushWrites && calleeReadLog._arrPushWrites.size > 0) {
      for (const [oid, info] of calleeReadLog._arrPushWrites) {
        if (!info || !info.pushedVal) continue;
        const nv = remapValKeyOwners(info.pushedVal, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
        if (nv !== info.pushedVal) {
          calleeReadLog._arrPushWrites.set(oid, { oldLo: info.oldLo, pushedVal: nv });
        }
      }
    }
    if (calleeReadLog && calleeReadLog._recencyJoinWrites && calleeReadLog._recencyJoinWrites.size > 0) {
      for (const [oid, info] of calleeReadLog._recencyJoinWrites) {
        if (!info) continue;
        let changed = false;
        const nExit = info.exitSummaryCell
          ? remapCellKeyOwners(info.exitSummaryCell, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt)
          : info.exitSummaryCell;
        if (nExit !== info.exitSummaryCell) changed = true;
        let nByPost = info.byPostCell;
        if (info.byPostCell && info.byPostCell.size > 0) {
          let mapDirty = false;
          const rebuilt = new Map();
          for (const [pc, sc] of info.byPostCell) {
            const npc = remapCellKeyOwners(pc, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
            const nsc = remapCellKeyOwners(sc, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
            if (npc !== pc || nsc !== sc) mapDirty = true;
            rebuilt.set(npc, nsc);
          }
          if (mapDirty) { nByPost = rebuilt; changed = true; }
        }
        if (changed) {
          calleeReadLog._recencyJoinWrites.set(oid, { byPostCell: nByPost, exitSummaryCell: nExit, allocFnId: info.allocFnId || null });
        }
      }
    }
    if (nextRet !== calleeResult.returnValue || nextRawExitHeap !== rawExitHeap ||
        nextEvs || nextEvRets || canonHit.mapped) {
      rawExitHeap = nextRawExitHeap;
      const patchRes = {};
      if (nextRet !== calleeResult.returnValue) patchRes.returnValue = nextRet;
      if (calleeResult.exitState && nextRawExitHeap && nextRawExitHeap !== calleeResult.exitState.heap) {
        patchRes.exitState = D.withHeap(calleeResult.exitState, nextRawExitHeap);
      }
      if (nextEvs) patchRes.exitVariants = nextEvs;
      if (nextEvRets) patchRes.exitVariantReturns = nextEvRets;
      if (canonHit.mapped) patchRes.hasCanonKeyOwners = true;
      calleeResult = Object.assign({}, calleeResult, patchRes);
    }
  }
  let freshEnvSnapshot = null;
  if (calleeResult && calleeResult.exitState && calleeFn._finalSlotRegs) {
    const capturedKeys = getCapturedSlotKeySet(ctx);
    for (const sk in calleeFn._finalSlotRegs) {
      if (capturedKeys && !capturedKeys.has(sk)) continue;
      const v = D.getReg(calleeResult.exitState, calleeFn._finalSlotRegs[sk]);
      if (v && v.kind !== D.V.BOTTOM) {
        if (!freshEnvSnapshot) freshEnvSnapshot = Object.create(null);
        freshEnvSnapshot[sk] = v;
      }
    }
  }
  // Drop dead `freshEnvSnapshot` for non-escaping inner callbacks (e.g.
  // `arr.forEach(k => ...)` / `.map` / `.filter` / `.replace`): when no
  // closure capturing `calleeEnvCellId` escapes via return/thrown values,
  // mutated heap cells, exit variants, dynIdx, registered callbacks,
  // promises, or async/generator suspension, `calleeEnvCellId` is
  // unreachable on return — freeing local temporaries and unlocking split
  // and site-free summary caching.
  // Only dynIdx entries that `rebindDynIdx` / `cachedExitDynIdx` can carry
  // across the callee exit boundary (c:, p:, callee `this` rp:, or callee
  // param regs, excluding intraprocedural opaque-JSON entries) can keep
  // callee-local closures or fresh heap cells observable to the caller.
  const calleeExitThisPrefix = calleeThisDynKey != null ? ('rp:' + calleeThisDynKey + ':') : null;
  let calleeExitParamDynKeys = undefined;
  const isExportableExitDynPart = (part) => {
    if (part.startsWith('c:') || part.startsWith('p:')) return true;
    if (calleeExitThisPrefix !== null && part.startsWith(calleeExitThisPrefix)) return true;
    if (calleeExitParamDynKeys === undefined) {
      if (Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
        calleeExitParamDynKeys = new Set();
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (calleeFn.params[pi] != null) calleeExitParamDynKeys.add('r:' + calleeFn.params[pi]);
        }
      } else {
        calleeExitParamDynKeys = null;
      }
    }
    return !!(calleeExitParamDynKeys && calleeExitParamDynKeys.has(part));
  };
  const isExportableExitDynEntry = (dk, de) => {
    if (!de || (!de.specialOnly && (!de.val || de.val.kind === D.V.BOTTOM))) return false;
    const sep = dk.indexOf('\0');
    if (sep === -1) return false;
    if (!isExportableExitDynPart(dk.slice(0, sep)) || !isExportableExitDynPart(dk.slice(sep + 1))) return false;
    if (de.coveredObjIds && (de.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
        de.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) return false;
    return true;
  };
  if (freshEnvSnapshot &&
      !calleeFn.isGenerator && !calleeFn.isAsync && !calleeFn.hasDirectEval &&
      !D.overlayGetRaw(rawPreCallHeap, calleeEnvCellId)) {
    const envSeenValsByHeap = new Map();
    const envSeenCellObjs = new Set();
    const envScanHeaps = [];
    const envScanHeapSet = new Set();
    const registerEnvScanHeap = (h) => {
      if (h && !envScanHeapSet.has(h)) {
        envScanHeapSet.add(h);
        envScanHeaps.push(h);
      }
    };
    registerEnvScanHeap(rawExitHeap);
    registerEnvScanHeap(rawThrownHeap);
    let allEnvSlotsEscape = false;
    let escapedEnvSlots = null;
    const escapedSlotQueue = [];
    const noteEscapedCapture = (cap) => {
      if (allEnvSlotsEscape || !cap) return;
      if (cap.envCellId === calleeEnvCellId ||
          (cap.envCellIds && cap.envCellIds.has(calleeEnvCellId))) {
        if (typeof cap.slotKey === 'string') {
          if (!escapedEnvSlots) escapedEnvSlots = new Set();
          if (!escapedEnvSlots.has(cap.slotKey)) {
            escapedEnvSlots.add(cap.slotKey);
            escapedSlotQueue.push(cap.slotKey);
          }
        } else {
          allEnvSlotsEscape = true;
        }
      }
    };
    const scanForEnvEscape = (rootVal, heapForScan) => {
      if (allEnvSlotsEscape || !rootVal) return;
      registerEnvScanHeap(heapForScan);
      const hKey = heapForScan || null;
      let envSeenVals = envSeenValsByHeap.get(hKey);
      if (!envSeenVals) {
        envSeenVals = new Set();
        envSeenValsByHeap.set(hKey, envSeenVals);
      }
      const st = [rootVal];
      while (st.length > 0) {
        if (allEnvSlotsEscape) return;
        const v = st.pop();
        if (!v || typeof v !== 'object' || envSeenVals.has(v)) continue;
        envSeenVals.add(v);
        if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
          for (let ci = 0; ci < v.captures.length; ci++) {
            const cap = v.captures[ci];
            if (!cap) continue;
            noteEscapedCapture(cap);
            if (allEnvSlotsEscape) return;
            if (cap.value) st.push(cap.value);
          }
        }
        if (v.receiver) st.push(v.receiver);
        if (v.boundCall) {
          if (v.boundCall.callee) st.push(v.boundCall.callee);
          if (v.boundCall.target) st.push(v.boundCall.target);
          if (v.boundCall.thisArg) st.push(v.boundCall.thisArg);
          if (v.boundCall.boundThis) st.push(v.boundCall.boundThis);
          if (Array.isArray(v.boundCall.args)) {
            for (let ai = 0; ai < v.boundCall.args.length; ai++) st.push(v.boundCall.args[ai]);
          }
          if (Array.isArray(v.boundCall.boundArgs)) {
            for (let ai = 0; ai < v.boundCall.boundArgs.length; ai++) st.push(v.boundCall.boundArgs[ai]);
          }
        }
        if (v.refinedProps && typeof v.refinedProps === 'object') {
          for (const pk in v.refinedProps) {
            if (pk !== '_epoch') st.push(v.refinedProps[pk]);
          }
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) st.push(v.variants[vi]);
        } else if (v.kind === D.V.OPAQUE) {
          if (v.resolutionValue) st.push(v.resolutionValue);
          if (v.rejectionValue) st.push(v.rejectionValue);
        }
        const scanCellById = (cid) => {
          if (!cid || cid === calleeEnvCellId || !heapForScan) return;
          const c = D.overlayGetRaw(heapForScan, cid);
          if (c && !envSeenCellObjs.has(c)) {
            // Any cell identical to its frozen `rawPreCallHeap` snapshot cannot
            // hold `calleeEnvCellId` (absent from `rawPreCallHeap`), and every
            // mutated pre-call cell is scanned by `scanHeapDeltaForEnv`.
            const preC = D.overlayGetRaw(rawPreCallHeap, cid);
            if (c !== preC) {
              envSeenCellObjs.add(c);
              forEachCellDiffValue(c, preC, (fv) => { st.push(fv); });
            }
          }
        };
        const oid = (v.kind === D.V.OBJECT && v.objId) ? v.objId : (v.fnCell || v.domCell || (v._promiseBox && v._promiseBox.objId) || null);
        if (oid) scanCellById(oid);
        if (v.fnCell && v.fnCell !== oid) scanCellById(v.fnCell);
        if (v._promiseBox && v._promiseBox.objId && v._promiseBox.objId !== oid) {
          scanCellById(v._promiseBox.objId);
        }
      }
    };
    const scannedDeltaHeaps = new Set();
    const scanHeapDeltaForEnv = (h) => {
      if (allEnvSlotsEscape || !h || h === rawPreCallHeap || scannedDeltaHeaps.has(h)) return;
      scannedDeltaHeaps.add(h);
      registerEnvScanHeap(h);
      const dKeys = getDeltaKeys(h);
      if (!dKeys || dKeys.size === 0) return;
      for (const dk of dKeys) {
        if (dk === calleeEnvCellId) continue;
        const c = D.overlayGetRaw(h, dk);
        if (!c || envSeenCellObjs.has(c)) continue;
        const preC = D.overlayGetRaw(rawPreCallHeap, dk);
        if (c === preC) continue;
        // Only cells that existed pre-call or are global/dom/builtin/env can
        // escape directly without being referenced from return/thrown values.
        const directlyEscapes = dk.startsWith('builtin:') || dk.startsWith('dom:') || dk.startsWith('env:') ||
          preC !== undefined;
        if (!directlyEscapes) continue;
        envSeenCellObjs.add(c);
        forEachCellDiffValue(c, preC, (fv) => {
          scanForEnvEscape(fv, h);
          return !allEnvSlotsEscape;
        });
        if (allEnvSlotsEscape) return;
      }
    };
    const scanPendingJobsForEnv = (st, h) => {
      if (allEnvSlotsEscape || !st || !Array.isArray(st.pendingJobs) || st.pendingJobs.length === 0) return;
      for (let ji = 0; ji < st.pendingJobs.length; ji++) {
        const job = st.pendingJobs[ji];
        if (!job) continue;
        if (job.fn) scanForEnvEscape(job.fn, h);
        if (job.thisVal) scanForEnvEscape(job.thisVal, h);
        if (Array.isArray(job.args)) {
          for (let ai = 0; ai < job.args.length; ai++) scanForEnvEscape(job.args[ai], h);
        }
        if (allEnvSlotsEscape) return;
      }
    };
    scanForEnvEscape(calleeResult.returnValue, rawExitHeap);
    scanForEnvEscape(calleeResult.thrownValue, rawThrownHeap || rawExitHeap);
    if (!allEnvSlotsEscape && calleeResult.exitState && calleeResult.exitState.dynIdx) {
      for (const dk in calleeResult.exitState.dynIdx) {
        const de = calleeResult.exitState.dynIdx[dk];
        if (!isExportableExitDynEntry(dk, de)) continue;
        if (de.val) scanForEnvEscape(de.val, rawExitHeap);
        if (allEnvSlotsEscape) break;
      }
    }
    scanHeapDeltaForEnv(rawExitHeap);
    scanHeapDeltaForEnv(rawThrownHeap);
    scanPendingJobsForEnv(calleeResult.exitState, rawExitHeap);
    scanPendingJobsForEnv(calleeResult.thrownState, rawThrownHeap || rawExitHeap);
    if (!allEnvSlotsEscape && Array.isArray(calleeResult.thrownStates)) {
      for (let ti = 0; ti < calleeResult.thrownStates.length; ti++) {
        const ts = calleeResult.thrownStates[ti];
        if (!ts) continue;
        const tsH = ts.heap ? D.overlayWithoutReadLog(ts.heap) : (rawThrownHeap || rawExitHeap);
        if (ts.throws && ts.throws.value) scanForEnvEscape(ts.throws.value, tsH);
        if (ts.throws && ts.throws.pending) scanForEnvEscape(ts.throws.pending, tsH);
        scanHeapDeltaForEnv(tsH);
        scanPendingJobsForEnv(ts, tsH);
        if (allEnvSlotsEscape) break;
      }
    }
    if (!allEnvSlotsEscape && Array.isArray(calleeResult.exitVariantReturns)) {
      for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
        const ev = calleeResult.exitVariants && calleeResult.exitVariants[vi];
        const evH = (ev && ev.heap) ? D.overlayWithoutReadLog(ev.heap) : rawExitHeap;
        scanForEnvEscape(calleeResult.exitVariantReturns[vi], evH);
        scanHeapDeltaForEnv(evH);
        scanPendingJobsForEnv(ev, evH);
        if (allEnvSlotsEscape) break;
      }
    }
    if (!allEnvSlotsEscape && ctx.events) {
      const scanSideVal = (val) => {
        if (!val) return;
        scanForEnvEscape(val, rawExitHeap);
        if (rawThrownHeap && rawThrownHeap !== rawExitHeap) scanForEnvEscape(val, rawThrownHeap);
      };
      const cbs = ctx.events.registeredCallbacks;
      if (Array.isArray(cbs) && cbs.length > 0) {
        for (let ci = 0; ci < cbs.length; ci++) {
          const cb = cbs[ci];
          if (!cb) continue;
          if (Array.isArray(cb.rawCaptures)) {
            for (let ri = 0; ri < cb.rawCaptures.length; ri++) {
              const cap = cb.rawCaptures[ri];
              if (!cap) continue;
              noteEscapedCapture(cap);
              if (allEnvSlotsEscape) break;
              if (cap.value) scanSideVal(cap.value);
            }
          }
          if (allEnvSlotsEscape) break;
          if (Array.isArray(cb.resolvedCaptures)) {
            for (let ri = 0; ri < cb.resolvedCaptures.length; ri++) {
              const rc = cb.resolvedCaptures[ri];
              if (rc && rc.value) scanSideVal(rc.value);
            }
          }
          if (cb.thisValue) scanSideVal(cb.thisValue);
          if (cb.firstParamValue) scanSideVal(cb.firstParamValue);
          if (cb.eventTarget) scanSideVal(cb.eventTarget);
          if (Array.isArray(cb.boundArgs)) {
            for (let bi = 0; bi < cb.boundArgs.length; bi++) scanSideVal(cb.boundArgs[bi]);
          }
          if (Array.isArray(cb.extraArgs)) {
            for (let ei = 0; ei < cb.extraArgs.length; ei++) scanSideVal(cb.extraArgs[ei]);
          }
          if (allEnvSlotsEscape) break;
        }
      }
      if (!allEnvSlotsEscape && ctx.events.promiseResolveBoxes && ctx.events.promiseResolveBoxes.size > 0) {
        for (const box of ctx.events.promiseResolveBoxes.values()) {
          if (!box) continue;
          if (box.value) scanSideVal(box.value);
          if (box.rejected) scanSideVal(box.rejected);
          if (box.objId && rawExitHeap) {
            const bc = D.overlayGetRaw(rawExitHeap, box.objId);
            if (bc && !envSeenCellObjs.has(bc)) {
              const preBc = D.overlayGetRaw(rawPreCallHeap, box.objId);
              if (bc !== preBc) {
                envSeenCellObjs.add(bc);
                forEachCellDiffValue(bc, preBc, (fv) => { scanForEnvEscape(fv, rawExitHeap); return !allEnvSlotsEscape; });
              }
            }
          }
          if (allEnvSlotsEscape) break;
        }
      }
      if (!allEnvSlotsEscape && ctx.events.channelListeners && ctx.events.channelListeners.size > 0) {
        for (const list of ctx.events.channelListeners.values()) {
          if (!Array.isArray(list)) continue;
          for (let li = 0; li < list.length; li++) {
            const item = list[li];
            if (!item) continue;
            if (item.cb) scanSideVal(item.cb);
            if (item.thisValue) scanSideVal(item.thisValue);
            if (item.eventTarget) scanSideVal(item.eventTarget);
          }
          if (allEnvSlotsEscape) break;
        }
      }
      if (!allEnvSlotsEscape && ctx.events.customEventListeners && ctx.events.customEventListeners.size > 0) {
        for (const list of ctx.events.customEventListeners.values()) {
          if (!Array.isArray(list)) continue;
          for (let li = 0; li < list.length; li++) {
            const item = list[li];
            if (!item) continue;
            if (item.cb) scanSideVal(item.cb);
            if (item.thisValue) scanSideVal(item.thisValue);
          }
          if (allEnvSlotsEscape) break;
        }
      }
      if (!allEnvSlotsEscape && ctx.events.dispatchedEvents && ctx.events.dispatchedEvents.size > 0) {
        for (const evVal of ctx.events.dispatchedEvents.values()) {
          scanSideVal(evVal);
          if (allEnvSlotsEscape) break;
        }
      }
      if (!allEnvSlotsEscape && ctx.events.emittedEventArgs && ctx.events.emittedEventArgs.size > 0) {
        for (const em of ctx.events.emittedEventArgs.values()) {
          if (!em) continue;
          if (em.thisValue) scanSideVal(em.thisValue);
          if (Array.isArray(em.args)) {
            for (let ei = 0; ei < em.args.length; ei++) scanSideVal(em.args[ei]);
          }
          if (allEnvSlotsEscape) break;
        }
      }
      if (!allEnvSlotsEscape && ctx.events.channelMessages && ctx.events.channelMessages.size > 0) {
        for (const msgList of ctx.events.channelMessages.values()) {
          if (!Array.isArray(msgList)) continue;
          for (let mi = 0; mi < msgList.length; mi++) {
            const msg = msgList[mi];
            if (!msg) continue;
            scanSideVal(msg.evRef || msg);
          }
          if (allEnvSlotsEscape) break;
        }
      }
    }
    if (!allEnvSlotsEscape && ctx.tamper && ctx.tamper.protoWrites && ctx.tamper.protoWrites.size > 0) {
      for (const arr of ctx.tamper.protoWrites.values()) {
        if (!Array.isArray(arr)) continue;
        for (let pi = 0; pi < arr.length; pi++) {
          const pw = arr[pi];
          if (!pw) continue;
          if (pw.value) scanForEnvEscape(pw.value, rawExitHeap);
          if (pw.target) scanForEnvEscape(pw.target, rawExitHeap);
        }
        if (allEnvSlotsEscape) break;
      }
    }
    if (!allEnvSlotsEscape && ctx.frame && Array.isArray(ctx.frame.generatorYields)) {
      for (let yi = 0; yi < ctx.frame.generatorYields.length; yi++) {
        scanForEnvEscape(ctx.frame.generatorYields[yi], rawExitHeap);
        if (allEnvSlotsEscape) break;
      }
    }
    // Transitive closure over escaped slots of `calleeEnvCellId`: an escaping
    // closure can invoke a hoisted or late-assigned sibling closure stored in
    // `freshEnvSnapshot[sk]` (whose `cap.value` at outer closure creation was
    // `undefined` or stale), which in turn reads further slots of the same env.
    for (let esq = 0; !allEnvSlotsEscape && esq < escapedSlotQueue.length; esq++) {
      const sk = escapedSlotQueue[esq];
      if (Object.prototype.hasOwnProperty.call(freshEnvSnapshot, sk) && freshEnvSnapshot[sk]) {
        const sv = freshEnvSnapshot[sk];
        if (envScanHeaps.length > 0) {
          for (let hi = 0; hi < envScanHeaps.length; hi++) {
            scanForEnvEscape(sv, envScanHeaps[hi]);
            if (allEnvSlotsEscape) break;
          }
        } else {
          scanForEnvEscape(sv, rawExitHeap);
        }
      }
      for (let hi = 0; !allEnvSlotsEscape && hi < envScanHeaps.length; hi++) {
        const h = envScanHeaps[hi];
        const ec = h ? D.overlayGetRaw(h, calleeEnvCellId) : null;
        if (ec && ec.fields && Object.prototype.hasOwnProperty.call(ec.fields, sk) && ec.fields[sk]) {
          scanForEnvEscape(ec.fields[sk], h);
        }
      }
    }
    if (!allEnvSlotsEscape) {
      if (!escapedEnvSlots || escapedEnvSlots.size === 0) {
        freshEnvSnapshot = null;
      } else {
        let filtered = null;
        let keptCount = 0;
        let totalCount = 0;
        for (const sk in freshEnvSnapshot) {
          totalCount++;
          if (escapedEnvSlots.has(sk)) {
            if (!filtered) filtered = Object.create(null);
            filtered[sk] = freshEnvSnapshot[sk];
            keptCount++;
          }
        }
        if (keptCount === 0) freshEnvSnapshot = null;
        else if (keptCount < totalCount) freshEnvSnapshot = Object.freeze(filtered);
      }
    }
  }
  // ECMA-262 §10.4.4 & garbage-collectible local temporaries: any
  // activation-local `Arguments` cell (`!isActive && !isEscaped`) or freshly
  // allocated local cell (`preVal === undefined`, non-builtin/dom/env) that
  // is unreachable from the return value, thrown value, env snapshot,
  // exitVariants, dynIdx, or any surviving modified heap cell is dead on
  // return. Reclaiming it prevents dead temporaries (e.g. `let n = []` or
  // `arguments`) from leaking into caller heaps and poisoning summary cache
  // footprints (`localAllocOnly`, `siteFreeEntry`, `passCache`).
  if (calleeResult && (rawExitHeap || rawThrownHeap)) {
    const canReclaimFresh = !!(
      cbsAfter === cbsBefore &&
      !calleeFn.isGenerator &&
      !calleeFn.isAsync &&
      (ctx.epochs.promise || 0) === preEp.promiseEpoch
    );
    const exitDeltaKeys = getDeltaKeys(rawExitHeap);
    const thrownDeltaKeys = getDeltaKeys(rawThrownHeap);
    const freshArgsSet = new Set();
    if (calleeFreshArgsIds && calleeFreshArgsIds.length > 0) {
      for (let ai = 0; ai < calleeFreshArgsIds.length; ai++) {
        const aid = calleeFreshArgsIds[ai];
        if (ctx.walk.activeArgsCount && ctx.walk.activeArgsCount.get(aid) > 0) continue;
        if (ctx.alloc.escapedArgsIds.has(aid)) continue;
        if (D.overlayGetRaw(rawPreCallHeap, aid) !== undefined) continue;
        freshArgsSet.add(aid);
      }
    }
    const candDead = new Set(freshArgsSet);
    const rootIds = [];
    const liveIds = new Set();
    let liveCandDead = 0;
    let distinctExtraVariantHeaps = null;
    const markLiveId = (id) => {
      if (typeof id === 'string' && !liveIds.has(id)) {
        liveIds.add(id);
        const isCand = candDead.has(id);
        if (isCand) liveCandDead++;
        if (isCand || distinctExtraVariantHeaps ||
            (exitDeltaKeys && exitDeltaKeys.has(id)) ||
            (thrownDeltaKeys && thrownDeltaKeys.has(id))) {
          rootIds.push(id);
        } else if (id.endsWith(':proto')) {
          const baseId = id.slice(0, -6);
          if (candDead.has(baseId)) markLiveId(baseId);
        }
      }
    };
    const classifyDelta = (dKeys, postH) => {
      if (!dKeys || !postH) return;
      for (const dk of dKeys) {
        if (freshArgsSet.has(dk)) continue;
        const preVal = D.overlayGetRaw(rawPreCallHeap, dk);
        const postVal = D.overlayGetRaw(postH, dk);
        const isFreshLocal = canReclaimFresh && preVal === undefined && postVal &&
          !dk.startsWith('builtin:') && !dk.startsWith('dom:') && !dk.startsWith('env:') &&
          !dk.startsWith('cjs_mod:') && !dk.startsWith('cjs_exp:') && !dk.startsWith('cjs_json:') &&
          !dk.startsWith('O:fn:') && !dk.startsWith('O:bfn:') && !dk.startsWith('O:cls:') &&
          !dk.endsWith(':proto') &&
          postVal.kind !== 'Env' && postVal.kind !== 'Generator' &&
          !(ctx.walk.activeArgsCount && ctx.walk.activeArgsCount.get(dk) > 0) &&
          !ctx.alloc.escapedArgsIds.has(dk);
        if (isFreshLocal && !liveIds.has(dk)) {
          candDead.add(dk);
        } else {
          markLiveId(dk);
        }
      }
    };
    classifyDelta(exitDeltaKeys, rawExitHeap);
    classifyDelta(thrownDeltaKeys, rawThrownHeap);
    if (candDead.size > 0 && liveCandDead < candDead.size) {
      if (Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length > 0) {
        const seenEvHeaps = new Set([rawPreCallHeap, rawExitHeap, rawThrownHeap]);
        for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
          const ev = calleeResult.exitVariants[vi];
          if (!ev || !ev.heap) continue;
          const rawVh = D.overlayWithoutReadLog(ev.heap);
          if (!rawVh || seenEvHeaps.has(rawVh)) continue;
          seenEvHeaps.add(rawVh);
          if (!distinctExtraVariantHeaps) distinctExtraVariantHeaps = [];
          distinctExtraVariantHeaps.push(rawVh);
        }
      }
      // Every `dk` in `candDead` was absent from `rawPreCallHeap`.
      // If its implicit `:proto` sibling already existed in `rawPreCallHeap`,
      // that pre-existing cell is live in the caller so `dk` must stay live.
      for (const dk of candDead) {
        if (liveCandDead >= candDead.size) break;
        if (dk.endsWith(':proto')) {
          const baseId = dk.slice(0, -6);
          if (D.overlayGetRaw(rawPreCallHeap, baseId) !== undefined) markLiveId(dk);
        } else if (D.overlayGetRaw(rawPreCallHeap, dk + ':proto') !== undefined) {
          markLiveId(dk);
        }
      }
      const seenVals = new Set();
      const scanLiveVal = (root) => {
        if (!root || liveCandDead >= candDead.size || seenVals.has(root)) return;
        const stk = [root];
        while (stk.length > 0 && liveCandDead < candDead.size) {
          const v = stk.pop();
          if (!v || seenVals.has(v)) continue;
          seenVals.add(v);
          if (v.objId) markLiveId(v.objId);
          if (v.fnCell) markLiveId(v.fnCell);
          if (v._promiseBox && v._promiseBox.objId) markLiveId(v._promiseBox.objId);
          if (v.domCell) {
            markLiveId(v.domCell);
            if (v.domCell.startsWith('celchild:cel:')) {
              markLiveId(v.domCell.slice('celchild:'.length));
            }
          }
          if (v._proxyRevokeTarget) markLiveId(v._proxyRevokeTarget);
          if (liveCandDead >= candDead.size) return;
          if (v.boundCall) {
            if (v.boundCall.callee) stk.push(v.boundCall.callee);
            if (v.boundCall.target) stk.push(v.boundCall.target);
            if (v.boundCall.thisArg) stk.push(v.boundCall.thisArg);
            if (v.boundCall.boundThis) stk.push(v.boundCall.boundThis);
            const bArgs = v.boundCall.boundArgs || v.boundCall.args;
            if (Array.isArray(bArgs)) {
              for (let bi = 0; bi < bArgs.length; bi++) stk.push(bArgs[bi]);
            }
          }
          if (v.refinedProps && typeof v.refinedProps === 'object') {
            for (const pk in v.refinedProps) {
              if (pk !== '_epoch') stk.push(v.refinedProps[pk]);
            }
          }
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
            for (let vi = 0; vi < v.variants.length; vi++) if (v.variants[vi]) stk.push(v.variants[vi]);
          } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
            for (let ci = 0; ci < v.captures.length; ci++) {
              const cap = v.captures[ci];
              if (cap) {
                if (cap.envCellId) markLiveId(cap.envCellId);
                if (cap.envCellIds) {
                  for (const eid of cap.envCellIds) markLiveId(eid);
                }
                if (cap.value) stk.push(cap.value);
              }
            }
          } else if (v.kind === D.V.OPAQUE) {
            if (v.resolutionValue) stk.push(v.resolutionValue);
            if (v.rejectionValue) stk.push(v.rejectionValue);
          }
        }
      };
      scanLiveVal(calleeResult.returnValue);
      scanLiveVal(calleeResult.thrownValue);
      if (liveCandDead < candDead.size && calleeResult.exitState && calleeResult.exitState.throws) {
        scanLiveVal(calleeResult.exitState.throws.pending);
      }
      if (liveCandDead < candDead.size) scanLiveVal(thisValue);
      if (liveCandDead < candDead.size && Array.isArray(effectiveArgs)) {
        for (let ai = 0; ai < effectiveArgs.length && liveCandDead < candDead.size; ai++) scanLiveVal(effectiveArgs[ai]);
      }
      if (liveCandDead < candDead.size && Array.isArray(closureCaptures)) {
        for (let ci = 0; ci < closureCaptures.length && liveCandDead < candDead.size; ci++) {
          const cap = closureCaptures[ci];
          if (!cap) continue;
          if (cap.envCellId) markLiveId(cap.envCellId);
          if (cap.envCellIds) {
            for (const eid of cap.envCellIds) markLiveId(eid);
          }
          if (cap.value) scanLiveVal(cap.value);
          if (cap.innerReg != null) scanLiveVal(D.getReg(calleeInit, cap.innerReg));
        }
      }
      if (liveCandDead < candDead.size && freshEnvSnapshot) {
        for (const sk in freshEnvSnapshot) {
          scanLiveVal(freshEnvSnapshot[sk]);
          if (liveCandDead >= candDead.size) break;
        }
      }
      if (liveCandDead < candDead.size && Array.isArray(calleeResult.exitVariantReturns)) {
        for (let ri = 0; ri < calleeResult.exitVariantReturns.length && liveCandDead < candDead.size; ri++) {
          scanLiveVal(calleeResult.exitVariantReturns[ri]);
        }
      }
      if (liveCandDead < candDead.size && Array.isArray(calleeResult.exitVariants)) {
        const pRegs = Array.isArray(calleeFn.params) ? calleeFn.params : null;
        for (let vi = 0; vi < calleeResult.exitVariants.length && liveCandDead < candDead.size; vi++) {
          const ev = calleeResult.exitVariants[vi];
          if (!ev) continue;
          if (ev.throws) scanLiveVal(ev.throws.pending);
          if (pRegs) {
            for (let pi = 0; pi < pRegs.length && liveCandDead < candDead.size; pi++) {
              if (pRegs[pi] != null) scanLiveVal(D.getReg(ev, pRegs[pi]));
            }
          }
        }
      }
      if (liveCandDead < candDead.size && (ctx.epochs.dispatchedEvent || 0) !== dispatchedEventBefore) {
        if (ctx.events.dispatchedEvents.size > 0) {
          for (const evVal of ctx.events.dispatchedEvents.values()) {
            scanLiveVal(evVal);
            if (liveCandDead >= candDead.size) break;
          }
        }
        if (liveCandDead < candDead.size && ctx.events.emittedEventArgs && ctx.events.emittedEventArgs.size > 0) {
          for (const em of ctx.events.emittedEventArgs.values()) {
            if (!em) continue;
            if (em.thisValue) scanLiveVal(em.thisValue);
            if (Array.isArray(em.args)) {
              for (let ei = 0; ei < em.args.length && liveCandDead < candDead.size; ei++) {
                scanLiveVal(em.args[ei]);
              }
            }
            if (liveCandDead >= candDead.size) break;
          }
        }
      }
      if (liveCandDead < candDead.size && (ctx.epochs.channelMsg || 0) !== channelMsgBefore &&
          ctx.events.channelMessages.size > 0) {
        for (const msgList of ctx.events.channelMessages.values()) {
          if (liveCandDead >= candDead.size) break;
          if (Array.isArray(msgList)) {
            for (let mi = 0; mi < msgList.length && liveCandDead < candDead.size; mi++) {
              const msg = msgList[mi];
              if (!msg) continue;
              if (msg.senderObjId) markLiveId(msg.senderObjId);
              if (msg.evRef) scanLiveVal(msg.evRef);
            }
          }
        }
      }
      if (liveCandDead < candDead.size && (ctx.epochs.generatorMeta || 0) !== generatorMetaBefore &&
          ctx.walk.generatorMeta && ctx.walk.generatorMeta.size > 0) {
        for (const [gid, gm] of ctx.walk.generatorMeta) {
          if (liveCandDead >= candDead.size) break;
          markLiveId(gid);
          if (gm) {
            scanLiveVal(gm.callee);
            scanLiveVal(gm.thisValue);
            scanLiveVal(gm.nextArg);
            if (Array.isArray(gm.args)) {
              for (let gi = 0; gi < gm.args.length && liveCandDead < candDead.size; gi++) scanLiveVal(gm.args[gi]);
            }
            if (Array.isArray(gm.captures)) {
              for (let ci = 0; ci < gm.captures.length && liveCandDead < candDead.size; ci++) {
                const cap = gm.captures[ci];
                if (cap) {
                  if (cap.envCellId) markLiveId(cap.envCellId);
                  if (cap.value) scanLiveVal(cap.value);
                }
              }
            }
          }
        }
      }
      const scanLiveDyn = (dm) => {
        if (!dm || liveCandDead >= candDead.size) return;
        for (const dk in dm) {
          if (liveCandDead >= candDead.size) return;
          const de = dm[dk];
          if (!isExportableExitDynEntry(dk, de)) continue;
          scanLiveVal(de.val);
          scanLiveVal(de.obj);
          scanLiveVal(de.key);
          if (Array.isArray(de.objIds)) {
            for (let oi = 0; oi < de.objIds.length; oi++) markLiveId(de.objIds[oi]);
          }
          if (Array.isArray(de.coveredObjIds)) {
            for (let oi = 0; oi < de.coveredObjIds.length; oi++) markLiveId(de.coveredObjIds[oi]);
          }
          if (de.cells) {
            for (const cid in de.cells) markLiveId(cid);
          }
        }
      };
      if (liveCandDead < candDead.size && calleeResult.exitState) scanLiveDyn(calleeResult.exitState.dynIdx);
      if (liveCandDead < candDead.size && Array.isArray(calleeResult.exitVariants)) {
        for (let vi = 0; vi < calleeResult.exitVariants.length && liveCandDead < candDead.size; vi++) {
          const ev = calleeResult.exitVariants[vi];
          if (ev) scanLiveDyn(ev.dynIdx);
        }
      }
      const markCellLinkIds = (linkVal) => {
        if (!linkVal || linkVal.kind === D.V.BOTTOM) return;
        if (linkVal.kind === D.V.CONCRETE && typeof linkVal.value === 'string') {
          markLiveId(linkVal.value);
        } else if (linkVal.kind === D.V.ONE_OF && linkVal.typeName === 'string' && Array.isArray(linkVal.values)) {
          for (let li = 0; li < linkVal.values.length; li++) markLiveId(linkVal.values[li]);
        }
      };
      const scanCellObj = (c, preC) => {
        if (!c || liveCandDead >= candDead.size) return;
        if (!preC || c.protos !== preC.protos || c.proto !== preC.proto) {
          const ps = D.cellProtos(c);
          for (let pi = 0; pi < ps.length; pi++) if (typeof ps[pi] === 'string') markLiveId(ps[pi]);
        }
        if (Array.isArray(c.classChain) && (!preC || c.classChain !== preC.classChain)) {
          for (let ci = 0; ci < c.classChain.length; ci++) if (typeof c.classChain[ci] === 'string') markLiveId(c.classChain[ci]);
        }
        if (c.meta && (!preC || c.meta !== preC.meta)) {
          const preMeta = preC && preC.meta;
          if (c.meta.domParentCell && (!preMeta || c.meta.domParentCell !== preMeta.domParentCell)) {
            markCellLinkIds(c.meta.domParentCell);
          }
          if (c.meta.domSubtreeChildren && (!preMeta || c.meta.domSubtreeChildren !== preMeta.domSubtreeChildren)) {
            markCellLinkIds(c.meta.domSubtreeChildren);
          }
        }
        if (liveCandDead >= candDead.size) return;
        forEachCellDiffValue(c, preC, (fv) => {
          scanLiveVal(fv);
          return liveCandDead < candDead.size;
        });
      };
      for (let qi = 0; qi < rootIds.length && liveCandDead < candDead.size; qi++) {
        const id = rootIds[qi];
        // Implicit `:proto` sibling cell pairing (ECMA-262 constructor/class
        // `.prototype` cells live at `<id>:proto` and inherit class methods
        // from `<id>` without an explicit `fields.prototype` pointer).
        if (id.endsWith(':proto')) {
          const baseId = id.slice(0, -6);
          if (candDead.has(baseId)) markLiveId(baseId);
        } else {
          const protoId = id + ':proto';
          if (candDead.has(protoId)) markLiveId(protoId);
        }
        if (liveCandDead >= candDead.size) break;
        // Any cell identical to its frozen `rawPreCallHeap` snapshot cannot
        // reference a fresh cell in `candDead` (absent from `rawPreCallHeap`),
        // and every modified pre-entry cell is already seeded in `rootIds`.
        const preC = D.overlayGetRaw(rawPreCallHeap, id);
        const ec = rawExitHeap ? D.overlayGetRaw(rawExitHeap, id) : undefined;
        const tc = rawThrownHeap ? D.overlayGetRaw(rawThrownHeap, id) : undefined;
        if (ec && ec !== preC) scanCellObj(ec, preC);
        if (tc && tc !== ec && tc !== preC) scanCellObj(tc, preC);
        if (distinctExtraVariantHeaps && liveCandDead < candDead.size) {
          for (let vi = 0; vi < distinctExtraVariantHeaps.length && liveCandDead < candDead.size; vi++) {
            const vc = D.overlayGetRaw(distinctExtraVariantHeaps[vi], id);
            if (vc && vc !== ec && vc !== tc && vc !== preC) scanCellObj(vc, preC);
          }
        }
      }
      const deadIds = [];
      for (const dk of candDead) {
        if (!liveIds.has(dk)) deadIds.push(dk);
      }
      if (deadIds.length > 0) {
        const deadSet = new Set(deadIds);
        const cleanedHeapMap = new Map();
        const restoreDeadInHeap = (h) => {
          if (!h || h === rawPreCallHeap) return h;
          if (cleanedHeapMap.has(h)) return cleanedHeapMap.get(h);
          let out = h;
          for (let di = 0; di < deadIds.length; di++) {
            const dk = deadIds[di];
            // Every `dk` in `candDead` was strictly absent from `rawPreCallHeap`,
            // so restoring it simply deletes it from `out`.
            if (D.overlayGetRaw(out, dk) !== undefined) {
              out = D.overlayDelete(out, dk);
            }
          }
          if (out !== h) {
            const preDelta = getDeltaKeys(h);
            const remaining = new Set();
            if (preDelta) {
              for (const k of preDelta) {
                if (!deadSet.has(k)) remaining.add(k);
              }
            }
            if (remaining.size === 0) {
              out = rawPreCallHeap;
            } else {
              deltaKeyCache.set(out, remaining);
            }
          }
          cleanedHeapMap.set(h, out);
          return out;
        };
        rawExitHeap = restoreDeadInHeap(rawExitHeap);
        rawThrownHeap = restoreDeadInHeap(rawThrownHeap);
        if (calleeReadLog) {
          for (let di = 0; di < deadIds.length; di++) {
            const dk = deadIds[di];
            calleeReadLog.delete(dk);
            if (calleeReadLog._full) calleeReadLog._full.delete(dk);
            if (calleeReadLog._fields) calleeReadLog._fields.delete(dk);
            if (calleeReadLog._freshAllocs) calleeReadLog._freshAllocs.delete(dk);
            if (calleeReadLog._freshMrabAllocs) calleeReadLog._freshMrabAllocs.delete(dk);
            if (calleeReadLog._auxMeta) calleeReadLog._auxMeta.delete(dk);
            if (calleeReadLog._saveOnlyFields) calleeReadLog._saveOnlyFields.delete(dk);
          }
        }
        if (Array.isArray(calleeResult.exitVariants)) {
          let nextEvs = null;
          for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
            const ev = calleeResult.exitVariants[vi];
            if (!ev || !ev.heap) continue;
            const rawVh = D.overlayWithoutReadLog(ev.heap);
            const cleanedVh = restoreDeadInHeap(rawVh);
            if (cleanedVh !== rawVh) {
              if (!nextEvs) nextEvs = calleeResult.exitVariants.slice();
              nextEvs[vi] = D.withHeap(ev, cleanedVh);
            }
          }
          if (nextEvs) {
            calleeResult = Object.assign({}, calleeResult, { exitVariants: nextEvs });
          }
        }
        // Any allocation site whose freshly allocated cell (or constructor `#sN`
        // split instances) never existed in `rawPreCallHeap`, suffered zero
        // stack/receiver slot collision during this walk, and died completely
        // before return (`deadSet`) is observationally alpha-equivalent across
        // call sites (ECMA-262 §10.1.12) and does not need to block
        // `localAllocMutator` / `siteFreeCtx` or pollute the parent frame's
        // alloc guards.
        const stripCtorSplit = (id) => {
          const si = id.lastIndexOf('#s');
          if (si <= 0 || si + 2 >= id.length) return id;
          for (let k = si + 2; k < id.length; k++) {
            const c = id.charCodeAt(k);
            if (c < 48 || c > 57) return id;
          }
          return id.slice(0, si);
        };
        const deadBases = new Set();
        for (let di = 0; di < deadIds.length; di++) {
          const dk = deadIds[di];
          deadBases.add(dk);
          const db = stripCtorSplit(dk);
          if (db !== dk) deadBases.add(db);
        }
        const survExitDelta = getDeltaKeys(rawExitHeap);
        const survThrownDelta = getDeltaKeys(rawThrownHeap);
        const survBases = new Set();
        if (survExitDelta) {
          for (const sk of survExitDelta) {
            survBases.add(sk);
            const sb = stripCtorSplit(sk);
            if (sb !== sk) survBases.add(sb);
          }
        }
        if (survThrownDelta) {
          for (const sk of survThrownDelta) {
            survBases.add(sk);
            const sb = stripCtorSplit(sk);
            if (sb !== sk) survBases.add(sb);
          }
        }
        const preReadBases = new Set();
        if (calleeReadLog) {
          for (const rk of calleeReadLog) {
            if (D.overlayGetRaw(rawPreCallHeap, rk) !== undefined) {
              preReadBases.add(rk);
              const rb = stripCtorSplit(rk);
              if (rb !== rk) preReadBases.add(rb);
            }
          }
        }
        const isDeadUnaliasedAllocBase = (rawBid, mask) => {
          let hasDeadUncollided = false;
          for (let s = 0; s <= 3; s++) {
            const sid = s === 0 ? rawBid : (rawBid + '~' + s);
            if (survBases.has(sid) || preReadBases.has(sid) ||
                D.overlayGetRaw(rawPreCallHeap, sid) !== undefined) {
              return false;
            }
            if (!hasDeadUncollided && deadBases.has(sid) && (mask & (1 << s)) === 0) {
              hasDeadUncollided = true;
            }
          }
          return hasDeadUncollided;
        };
        if (calleeStackAllocObjIds && calleeStackAllocObjIds.length > 0) {
          let kept = null;
          for (let si = 0; si < calleeStackAllocObjIds.length; si++) {
            const bid = calleeStackAllocObjIds[si];
            const rawBid = bid.charCodeAt(0) === 1 ? bid.slice(1) : bid;
            const mask = stackAllocMask(state.callStack, bid, rawPreCallHeap);
            if (isDeadUnaliasedAllocBase(rawBid, mask)) {
              if (!kept) kept = calleeStackAllocObjIds.slice(0, si);
            } else if (kept) {
              kept.push(bid);
            }
          }
          if (kept) calleeStackAllocObjIds = kept.length > 0 ? kept : null;
        }
        if (calleeRecvAllocObjIds && calleeRecvAllocObjIds.length > 0) {
          let kept = null;
          for (let ri = 0; ri < calleeRecvAllocObjIds.length; ri++) {
            const entry = calleeRecvAllocObjIds[ri];
            const bid = entry[0];
            const tids = entry[1];
            const preTids = [];
            for (let ti = 0; ti < tids.length; ti++) {
              if (D.overlayGetRaw(rawPreCallHeap, tids[ti]) !== undefined) preTids.push(tids[ti]);
            }
            const mask = preTids.length > 0 ? recvAllocMask(rawPreCallHeap, preTids, bid) : 0;
            if (preTids.length === 0 || isDeadUnaliasedAllocBase(bid, mask)) {
              if (!kept) kept = calleeRecvAllocObjIds.slice(0, ri);
            } else if (kept) {
              kept.push(entry);
            }
          }
          if (kept) calleeRecvAllocObjIds = kept.length > 0 ? kept : null;
        }
        if (calleeDeadGcObjIds && calleeDeadGcObjIds.length > 0) {
          let kept = null;
          for (let di = 0; di < calleeDeadGcObjIds.length; di++) {
            const doid = calleeDeadGcObjIds[di];
            if (deadSet.has(doid) ||
                (deadBases.has(doid) && !survBases.has(doid) && !preReadBases.has(doid) &&
                 D.overlayGetRaw(rawPreCallHeap, doid) === undefined)) {
              if (!kept) kept = calleeDeadGcObjIds.slice(0, di);
            } else if (kept) {
              kept.push(doid);
            }
          }
          if (kept) calleeDeadGcObjIds = kept.length > 0 ? kept : null;
        }
        if (calleeUnaliasedObjIds && calleeUnaliasedObjIds.length > 0) {
          let kept = null;
          for (let ui = 0; ui < calleeUnaliasedObjIds.length; ui++) {
            const uoid = calleeUnaliasedObjIds[ui];
            if (deadSet.has(uoid) ||
                (deadBases.has(uoid) && !survBases.has(uoid) && !preReadBases.has(uoid) &&
                 D.overlayGetRaw(rawPreCallHeap, uoid) === undefined)) {
              if (!kept) kept = calleeUnaliasedObjIds.slice(0, ui);
            } else if (kept) {
              kept.push(uoid);
            }
          }
          if (kept) calleeUnaliasedObjIds = kept.length > 0 ? kept : null;
        }
      }
      // Per-exit-variant dead-local-cell GC: a fresh local allocation may
      // escape on one exit path (e.g. `return r`) while remaining completely
      // unreachable on another exit path (e.g. early `return undefined`).
      // Reclaiming unreachable fresh local cells per variant prevents dead
      // allocations from leaking into caller heaps, splitting identical early
      // exits, or poisoning joined exit fields with dead-path initial values.
      if (canReclaimFresh && !calleeResult.alwaysThrows &&
          Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length >= 2 &&
          Array.isArray(calleeResult.exitVariantReturns) &&
          calleeResult.exitVariantReturns.length === calleeResult.exitVariants.length) {
        const globalDeadSet = deadIds.length > 0 ? new Set(deadIds) : null;
        const remCandDead = [];
        for (const dk of candDead) {
          if (globalDeadSet && globalDeadSet.has(dk)) continue;
          if (dk.endsWith(':proto')) {
            if (D.overlayGetRaw(rawPreCallHeap, dk.slice(0, -6)) !== undefined) continue;
          } else if (D.overlayGetRaw(rawPreCallHeap, dk + ':proto') !== undefined) {
            continue;
          }
          remCandDead.push(dk);
        }
        if (remCandDead.length > 0) {
          const evsCur = calleeResult.exitVariants;
          const evRetsCur = calleeResult.exitVariantReturns;
          const pRegs = Array.isArray(calleeFn.params) ? calleeFn.params : null;
          const slotRegs = freshEnvSnapshot && calleeFn._finalSlotRegs ? Object.values(calleeFn._finalSlotRegs) : null;
          let staticRootIds = null;
          const getStaticRootIds = () => {
            if (staticRootIds !== null) return staticRootIds;
            staticRootIds = new Set();
            const seenStatic = new Set();
            const addStaticId = (id) => {
              if (typeof id === 'string') staticRootIds.add(id);
            };
            const scanStaticVal = (root) => {
              if (!root || seenStatic.has(root)) return;
              const stk = [root];
              while (stk.length > 0) {
                const v = stk.pop();
                if (!v || seenStatic.has(v)) continue;
                seenStatic.add(v);
                if (v.objId) addStaticId(v.objId);
                if (v.fnCell) addStaticId(v.fnCell);
                if (v._promiseBox && v._promiseBox.objId) addStaticId(v._promiseBox.objId);
                if (v.domCell) {
                  addStaticId(v.domCell);
                  if (v.domCell.startsWith('celchild:cel:')) {
                    addStaticId(v.domCell.slice('celchild:'.length));
                  }
                }
                if (v._proxyRevokeTarget) addStaticId(v._proxyRevokeTarget);
                if (v.boundCall) {
                  if (v.boundCall.callee) stk.push(v.boundCall.callee);
                  if (v.boundCall.target) stk.push(v.boundCall.target);
                  if (v.boundCall.thisArg) stk.push(v.boundCall.thisArg);
                  if (v.boundCall.boundThis) stk.push(v.boundCall.boundThis);
                  if (Array.isArray(v.boundCall.boundArgs)) {
                    for (let bi = 0; bi < v.boundCall.boundArgs.length; bi++) stk.push(v.boundCall.boundArgs[bi]);
                  }
                  if (Array.isArray(v.boundCall.args) && v.boundCall.args !== v.boundCall.boundArgs) {
                    for (let bi = 0; bi < v.boundCall.args.length; bi++) stk.push(v.boundCall.args[bi]);
                  }
                }
                if (v.refinedProps && typeof v.refinedProps === 'object') {
                  for (const pk in v.refinedProps) {
                    if (pk !== '_epoch') stk.push(v.refinedProps[pk]);
                  }
                }
                if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                  for (let di = 0; di < v.variants.length; di++) if (v.variants[di]) stk.push(v.variants[di]);
                } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
                  for (let ci = 0; ci < v.captures.length; ci++) {
                    const cap = v.captures[ci];
                    if (cap) {
                      if (cap.envCellId) addStaticId(cap.envCellId);
                      if (cap.envCellIds) {
                        for (const eid of cap.envCellIds) addStaticId(eid);
                      }
                      if (cap.value) stk.push(cap.value);
                    }
                  }
                } else if (v.kind === D.V.OPAQUE) {
                  if (v.resolutionValue) stk.push(v.resolutionValue);
                  if (v.rejectionValue) stk.push(v.rejectionValue);
                }
              }
            };
            scanStaticVal(thisValue);
            if (Array.isArray(effectiveArgs)) {
              for (let ai = 0; ai < effectiveArgs.length; ai++) scanStaticVal(effectiveArgs[ai]);
            }
            if (Array.isArray(closureCaptures)) {
              for (let ci = 0; ci < closureCaptures.length; ci++) {
                const cap = closureCaptures[ci];
                if (!cap) continue;
                if (cap.envCellId) addStaticId(cap.envCellId);
                if (cap.envCellIds) {
                  for (const eid of cap.envCellIds) addStaticId(eid);
                }
                if (cap.value) scanStaticVal(cap.value);
                if (cap.innerReg != null) scanStaticVal(D.getReg(calleeInit, cap.innerReg));
              }
            }
            if (freshEnvSnapshot) {
              for (const sk in freshEnvSnapshot) scanStaticVal(freshEnvSnapshot[sk]);
            }
            if ((ctx.epochs.dispatchedEvent || 0) !== dispatchedEventBefore) {
              if (ctx.events.dispatchedEvents.size > 0) {
                for (const evVal of ctx.events.dispatchedEvents.values()) scanStaticVal(evVal);
              }
              if (ctx.events.emittedEventArgs && ctx.events.emittedEventArgs.size > 0) {
                for (const em of ctx.events.emittedEventArgs.values()) {
                  if (!em) continue;
                  if (em.thisValue) scanStaticVal(em.thisValue);
                  if (Array.isArray(em.args)) {
                    for (let ei = 0; ei < em.args.length; ei++) scanStaticVal(em.args[ei]);
                  }
                }
              }
            }
            if ((ctx.epochs.channelMsg || 0) !== channelMsgBefore &&
                ctx.events.channelMessages.size > 0) {
              for (const msgList of ctx.events.channelMessages.values()) {
                if (Array.isArray(msgList)) {
                  for (let mi = 0; mi < msgList.length; mi++) {
                    const msg = msgList[mi];
                    if (!msg) continue;
                    if (msg.senderObjId) addStaticId(msg.senderObjId);
                    if (msg.evRef) scanStaticVal(msg.evRef);
                  }
                }
              }
            }
            if ((ctx.epochs.generatorMeta || 0) !== generatorMetaBefore &&
                ctx.walk.generatorMeta && ctx.walk.generatorMeta.size > 0) {
              for (const [gid, gm] of ctx.walk.generatorMeta) {
                addStaticId(gid);
                if (gm) {
                  scanStaticVal(gm.callee);
                  scanStaticVal(gm.thisValue);
                  scanStaticVal(gm.nextArg);
                  if (Array.isArray(gm.args)) {
                    for (let gi = 0; gi < gm.args.length; gi++) scanStaticVal(gm.args[gi]);
                  }
                  if (Array.isArray(gm.captures)) {
                    for (let ci = 0; ci < gm.captures.length; ci++) {
                      const cap = gm.captures[ci];
                      if (cap) {
                        if (cap.envCellId) addStaticId(cap.envCellId);
                        if (cap.value) scanStaticVal(cap.value);
                      }
                    }
                  }
                }
              }
            }
            return staticRootIds;
          };
          let cleanedEvs = null;
          let anyEvCleaned = false;
          for (let vi = 0; vi < evsCur.length; vi++) {
            const ev = evsCur[vi];
            if (!ev || !ev.heap) continue;
            const rawVh = D.overlayWithoutReadLog(ev.heap);
            if (!rawVh || rawVh === rawPreCallHeap) continue;
            const evCand = new Set();
            for (let ci = 0; ci < remCandDead.length; ci++) {
              const dk = remCandDead[ci];
              if (D.overlayGetRaw(rawVh, dk) !== undefined) evCand.add(dk);
            }
            if (evCand.size === 0) continue;
            const evDelta = getDeltaKeys(rawVh);
            const evLive = new Set();
            const evQ = [];
            let evLiveCand = 0;
            const markEvLive = (id) => {
              if (typeof id === 'string' && !evLive.has(id)) {
                evLive.add(id);
                const isC = evCand.has(id);
                if (isC) evLiveCand++;
                if (isC || (evDelta && evDelta.has(id))) {
                  evQ.push(id);
                } else if (id.endsWith(':proto')) {
                  const baseId = id.slice(0, -6);
                  if (evCand.has(baseId)) markEvLive(baseId);
                }
              }
            };
            if (evDelta) {
              for (const dk of evDelta) {
                if (!evCand.has(dk)) markEvLive(dk);
              }
            }
            const evSeenVals = new Set();
            const scanEvVal = (root) => {
              if (!root || evLiveCand >= evCand.size || evSeenVals.has(root)) return;
              const stk = [root];
              while (stk.length > 0 && evLiveCand < evCand.size) {
                const v = stk.pop();
                if (!v || evSeenVals.has(v)) continue;
                evSeenVals.add(v);
                if (v.objId) markEvLive(v.objId);
                if (v.fnCell) markEvLive(v.fnCell);
                if (v._promiseBox && v._promiseBox.objId) markEvLive(v._promiseBox.objId);
                if (v.domCell) {
                  markEvLive(v.domCell);
                  if (v.domCell.startsWith('celchild:cel:')) {
                    markEvLive(v.domCell.slice('celchild:'.length));
                  }
                }
                if (v._proxyRevokeTarget) markEvLive(v._proxyRevokeTarget);
                if (evLiveCand >= evCand.size) return;
                if (v.boundCall) {
                  if (v.boundCall.callee) stk.push(v.boundCall.callee);
                  if (v.boundCall.target) stk.push(v.boundCall.target);
                  if (v.boundCall.thisArg) stk.push(v.boundCall.thisArg);
                  if (v.boundCall.boundThis) stk.push(v.boundCall.boundThis);
                  if (Array.isArray(v.boundCall.boundArgs)) {
                    for (let bi = 0; bi < v.boundCall.boundArgs.length; bi++) stk.push(v.boundCall.boundArgs[bi]);
                  }
                  if (Array.isArray(v.boundCall.args) && v.boundCall.args !== v.boundCall.boundArgs) {
                    for (let bi = 0; bi < v.boundCall.args.length; bi++) stk.push(v.boundCall.args[bi]);
                  }
                }
                if (v.refinedProps && typeof v.refinedProps === 'object') {
                  for (const pk in v.refinedProps) {
                    if (pk !== '_epoch') stk.push(v.refinedProps[pk]);
                  }
                }
                if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                  for (let di = 0; di < v.variants.length; di++) if (v.variants[di]) stk.push(v.variants[di]);
                } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
                  for (let ci = 0; ci < v.captures.length; ci++) {
                    const cap = v.captures[ci];
                    if (cap) {
                      if (cap.envCellId) markEvLive(cap.envCellId);
                      if (cap.envCellIds) {
                        for (const eid of cap.envCellIds) markEvLive(eid);
                      }
                      if (cap.value) stk.push(cap.value);
                    }
                  }
                } else if (v.kind === D.V.OPAQUE) {
                  if (v.resolutionValue) stk.push(v.resolutionValue);
                  if (v.rejectionValue) stk.push(v.rejectionValue);
                }
              }
            };
            scanEvVal(evRetsCur[vi]);
            if (evLiveCand < evCand.size && ev.throws) scanEvVal(ev.throws.pending);
            if (evLiveCand < evCand.size) {
              const sIds = getStaticRootIds();
              for (const sid of sIds) {
                markEvLive(sid);
                if (evLiveCand >= evCand.size) break;
              }
            }
            if (evLiveCand < evCand.size && Array.isArray(closureCaptures)) {
              for (let ci = 0; ci < closureCaptures.length && evLiveCand < evCand.size; ci++) {
                const cap = closureCaptures[ci];
                if (cap && cap.innerReg != null) scanEvVal(D.getReg(ev, cap.innerReg));
              }
            }
            if (evLiveCand < evCand.size && pRegs) {
              for (let pi = 0; pi < pRegs.length && evLiveCand < evCand.size; pi++) {
                if (pRegs[pi] != null) scanEvVal(D.getReg(ev, pRegs[pi]));
              }
            }
            if (evLiveCand < evCand.size && slotRegs) {
              for (let si = 0; si < slotRegs.length && evLiveCand < evCand.size; si++) {
                if (slotRegs[si] != null) scanEvVal(D.getReg(ev, slotRegs[si]));
              }
            }
            if (evLiveCand < evCand.size && ev.dynIdx) {
              for (const dk in ev.dynIdx) {
                if (evLiveCand >= evCand.size) break;
                const de = ev.dynIdx[dk];
                if (!isExportableExitDynEntry(dk, de)) continue;
                scanEvVal(de.val);
                scanEvVal(de.obj);
                scanEvVal(de.key);
                if (Array.isArray(de.objIds)) {
                  for (let oi = 0; oi < de.objIds.length; oi++) markEvLive(de.objIds[oi]);
                }
                if (Array.isArray(de.coveredObjIds)) {
                  for (let oi = 0; oi < de.coveredObjIds.length; oi++) markEvLive(de.coveredObjIds[oi]);
                }
                if (de.cells) {
                  for (const cid in de.cells) markEvLive(cid);
                }
              }
            }
            for (let qi = 0; qi < evQ.length && evLiveCand < evCand.size; qi++) {
              const id = evQ[qi];
              if (id.endsWith(':proto')) {
                const baseId = id.slice(0, -6);
                if (evCand.has(baseId)) markEvLive(baseId);
              } else {
                const protoId = id + ':proto';
                if (evCand.has(protoId)) markEvLive(protoId);
              }
              if (evLiveCand >= evCand.size) break;
              const preC = D.overlayGetRaw(rawPreCallHeap, id);
              const vc = D.overlayGetRaw(rawVh, id);
              if (!vc || vc === preC) continue;
              if (!preC || vc.protos !== preC.protos || vc.proto !== preC.proto) {
                const ps = D.cellProtos(vc);
                for (let pi = 0; pi < ps.length; pi++) if (typeof ps[pi] === 'string') markEvLive(ps[pi]);
              }
              if (Array.isArray(vc.classChain) && (!preC || vc.classChain !== preC.classChain)) {
                for (let ci = 0; ci < vc.classChain.length; ci++) if (typeof vc.classChain[ci] === 'string') markEvLive(vc.classChain[ci]);
              }
              if (vc.meta && (!preC || vc.meta !== preC.meta)) {
                const preMeta = preC && preC.meta;
                const markLink = (lv) => {
                  if (!lv || lv.kind === D.V.BOTTOM) return;
                  if (lv.kind === D.V.CONCRETE && typeof lv.value === 'string') markEvLive(lv.value);
                  else if (lv.kind === D.V.ONE_OF && lv.typeName === 'string' && Array.isArray(lv.values)) {
                    for (let li = 0; li < lv.values.length; li++) markEvLive(lv.values[li]);
                  }
                };
                if (vc.meta.domParentCell && (!preMeta || vc.meta.domParentCell !== preMeta.domParentCell)) {
                  markLink(vc.meta.domParentCell);
                }
                if (vc.meta.domSubtreeChildren && (!preMeta || vc.meta.domSubtreeChildren !== preMeta.domSubtreeChildren)) {
                  markLink(vc.meta.domSubtreeChildren);
                }
              }
              if (evLiveCand >= evCand.size) break;
              forEachCellDiffValue(vc, preC, (fv) => {
                scanEvVal(fv);
                return evLiveCand < evCand.size;
              });
            }
            if (evLiveCand < evCand.size) {
              let outH = rawVh;
              const evDeadSet = new Set();
              for (const dk of evCand) {
                if (!evLive.has(dk)) {
                  evDeadSet.add(dk);
                  outH = D.overlayDelete(outH, dk);
                }
              }
              if (outH !== rawVh) {
                const remaining = new Set();
                if (evDelta) {
                  for (const k of evDelta) {
                    if (!evDeadSet.has(k)) remaining.add(k);
                  }
                }
                if (remaining.size === 0) {
                  outH = rawPreCallHeap;
                } else {
                  deltaKeyCache.set(outH, remaining);
                }
                if (!cleanedEvs) cleanedEvs = evsCur.slice();
                cleanedEvs[vi] = D.withHeap(ev, outH);
                anyEvCleaned = true;
              }
            }
          }
          if (anyEvCleaned && cleanedEvs) {
            let nextRawExit = null;
            let seenEvH = null;
            for (let vi = 0; vi < cleanedEvs.length; vi++) {
              const vh = cleanedEvs[vi] && cleanedEvs[vi].heap
                ? D.overlayWithoutReadLog(cleanedEvs[vi].heap)
                : rawPreCallHeap;
              if (!nextRawExit) {
                nextRawExit = vh;
              } else if (vh !== nextRawExit) {
                if (!seenEvH) seenEvH = new Set([nextRawExit]);
                if (!seenEvH.has(vh)) {
                  seenEvH.add(vh);
                  nextRawExit = D.joinHeaps(nextRawExit, vh, ctx.typeDB);
                }
              }
            }
            const patchObj = { exitVariants: cleanedEvs };
            if (nextRawExit && nextRawExit !== rawExitHeap) {
              rawExitHeap = nextRawExit;
              if (calleeResult.exitState) {
                patchObj.exitState = D.withHeap(calleeResult.exitState, rawExitHeap);
              }
            }
            calleeResult = Object.assign({}, calleeResult, patchObj);
          }
        }
      }
    }
    // Collapse observationally identical exit variants (exact same return value,
    // heap, path, dynIdx, live param/capture/slot registers, and compatible
    // throws) after per-variant dead-cell GC and recency-fold cleanup.
    if (!calleeResult.alwaysThrows &&
        Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length >= 2 &&
        Array.isArray(calleeResult.exitVariantReturns) &&
        calleeResult.exitVariantReturns.length === calleeResult.exitVariants.length) {
      const evsIn = calleeResult.exitVariants;
      const retsIn = calleeResult.exitVariantReturns;
      const isUntaintedBuiltinErrOrBot = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return true;
        const vs = D.disjunctVariants(v);
        for (let i = 0; i < vs.length; i++) {
          const u = vs[i];
          if (!u || u.kind === D.V.BOTTOM) continue;
          if (u.kind !== D.V.OPAQUE || u.formula || u.domCell || u.entityId || u.globalName || u.boundCall) return false;
          if (u.labels && u.labels.size > 0) return false;
          if (u.sanitizedFor && u.sanitizedFor.size > 0) return false;
          const tn = u.typeName;
          if (tn !== 'TypeError' && tn !== 'RangeError' && tn !== 'ReferenceError' &&
              tn !== 'SyntaxError' && tn !== 'URIError' && tn !== 'Error') {
            return false;
          }
        }
        return true;
      };
      const checkRegs = [];
      if (Array.isArray(calleeFn.params)) {
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (calleeFn.params[pi] != null) checkRegs.push(calleeFn.params[pi]);
        }
      }
      if (Array.isArray(closureCaptures)) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (cap && cap.innerReg != null) checkRegs.push(cap.innerReg);
        }
      }
      if (freshEnvSnapshot && calleeFn._finalSlotRegs) {
        for (const sk in calleeFn._finalSlotRegs) {
          if (calleeFn._finalSlotRegs[sk] != null) checkRegs.push(calleeFn._finalSlotRegs[sk]);
        }
      }
      const evCanDedupSameHeap = (stA, retA, stB, retB) => {
        if (retA !== retB && !D.equals(retA, retB)) return false;
        if ((stA.path || null) !== (stB.path || null)) return false;
        if ((stA.dynIdx || null) !== (stB.dynIdx || null)) return false;
        const tA = stA.throws || D.EMPTY_THROWS;
        const tB = stB.throws || D.EMPTY_THROWS;
        if (!!tA.definite !== !!tB.definite) return false;
        const pA = tA.pending || D.bottom();
        const pB = tB.pending || D.bottom();
        if (pA !== pB && !D.equals(pA, pB)) {
          if (tA.definite || !isUntaintedBuiltinErrOrBot(pA) || !isUntaintedBuiltinErrOrBot(pB)) {
            return false;
          }
        }
        for (let ri = 0; ri < checkRegs.length; ri++) {
          const rk = checkRegs[ri];
          const vA = D.getReg(stA, rk);
          const vB = D.getReg(stB, rk);
          if (vA !== vB && !D.equals(vA, vB)) return false;
        }
        return true;
      };
      const dedupLiveRegs = calleeFn._exitLiveRegs || null;
      const dedupEvs = [];
      const dedupRets = [];
      const dedupHeaps = [];
      const heapBuckets = evsIn.length >= 4 ? new Map() : null;
      let didDedup = false;
      for (let vi = 0; vi < evsIn.length; vi++) {
        const ev = evsIn[vi];
        const rv = retsIn[vi];
        const evH = ev && ev.heap ? D.overlayWithoutReadLog(ev.heap) : rawPreCallHeap;
        let merged = false;
        if (heapBuckets) {
          const cands = heapBuckets.get(evH);
          if (cands) {
            for (let ci = 0; ci < cands.length; ci++) {
              const di = cands[ci];
              if (dedupHeaps[di] === evH && evCanDedupSameHeap(dedupEvs[di], dedupRets[di], ev, rv)) {
                const joined = D.joinStates(dedupEvs[di], ev, ctx.typeDB, dedupLiveRegs);
                dedupEvs[di] = joined;
                dedupRets[di] = D.join(dedupRets[di], rv, ctx.typeDB);
                const mergedH = joined && joined.heap ? D.overlayWithoutReadLog(joined.heap) : rawPreCallHeap;
                if (mergedH !== evH) {
                  dedupHeaps[di] = mergedH;
                  let nb = heapBuckets.get(mergedH);
                  if (!nb) { nb = []; heapBuckets.set(mergedH, nb); }
                  nb.push(di);
                }
                merged = true;
                didDedup = true;
                break;
              }
            }
          }
        } else {
          for (let di = 0; di < dedupEvs.length; di++) {
            if (dedupHeaps[di] === evH && evCanDedupSameHeap(dedupEvs[di], dedupRets[di], ev, rv)) {
              const joined = D.joinStates(dedupEvs[di], ev, ctx.typeDB, dedupLiveRegs);
              dedupEvs[di] = joined;
              dedupRets[di] = D.join(dedupRets[di], rv, ctx.typeDB);
              dedupHeaps[di] = joined && joined.heap ? D.overlayWithoutReadLog(joined.heap) : rawPreCallHeap;
              merged = true;
              didDedup = true;
              break;
            }
          }
        }
        if (!merged) {
          const idx = dedupEvs.length;
          dedupEvs.push(ev);
          dedupRets.push(rv);
          dedupHeaps.push(evH);
          if (heapBuckets) {
            let b = heapBuckets.get(evH);
            if (!b) { b = []; heapBuckets.set(evH, b); }
            b.push(idx);
          }
        }
      }
      if (didDedup) {
        calleeResult = Object.assign({}, calleeResult, {
          exitVariants: dedupEvs,
          exitVariantReturns: dedupRets,
        });
      }
    }
  }
  if (calleeRecvAllocObjIds && calleeRecvAllocObjIds.length > 0) {
    let kept = null;
    for (let ri = 0; ri < calleeRecvAllocObjIds.length; ri++) {
      const tids = calleeRecvAllocObjIds[ri][1];
      let hasPreTid = false;
      for (let ti = 0; ti < tids.length; ti++) {
        if (D.overlayGetRaw(rawPreCallHeap, tids[ti]) !== undefined) { hasPreTid = true; break; }
      }
      if (!hasPreTid) {
        if (!kept) kept = calleeRecvAllocObjIds.slice(0, ri);
      } else if (kept) {
        kept.push(calleeRecvAllocObjIds[ri]);
      }
    }
    if (kept) calleeRecvAllocObjIds = kept.length > 0 ? kept : null;
  }
  propagateAllocGuardsToParent();
  if (calleeReadLog && parentReadLog !== undefined) {
    if (calleeReadLog._fullScan) {
      parentReadLog._fullScan = true;
    } else {
      if (calleeReadLog._freshAllocs && calleeReadLog._freshAllocs.size > 0) {
        for (const fk of calleeReadLog._freshAllocs) {
          if (!parentReadLog.has(fk)) {
            if (!parentReadLog._freshAllocs) parentReadLog._freshAllocs = new Set();
            parentReadLog._freshAllocs.add(fk);
          }
        }
      }
      for (const rk of calleeReadLog) {
        parentReadLog.add(rk);
        if (!parentReadLog._full) continue;
        const isFull = !calleeReadLog._full || calleeReadLog._full.has(rk);
        if (isFull) {
          parentReadLog._full.add(rk);
          if (parentReadLog._auxMeta) {
            const srcAux = calleeReadLog._auxMeta ? (calleeReadLog._auxMeta.get(rk) || 0) : D.AUX_META_ALL;
            if (srcAux) {
              const prevAux = parentReadLog._auxMeta.get(rk) || 0;
              if ((prevAux | srcAux) !== prevAux) parentReadLog._auxMeta.set(rk, prevAux | srcAux);
            }
          }
        } else {
          const srcAux = calleeReadLog._auxMeta ? (calleeReadLog._auxMeta.get(rk) || 0) : 0;
          if (srcAux && parentReadLog._auxMeta) {
            const prevAux = parentReadLog._auxMeta.get(rk) || 0;
            if ((prevAux | srcAux) !== prevAux) parentReadLog._auxMeta.set(rk, prevAux | srcAux);
          }
          if (!parentReadLog._full.has(rk)) {
            const srcFields = calleeReadLog._fields && calleeReadLog._fields.get(rk);
            if (srcFields) {
              const parentBso = ctx && ctx.frame && ctx.frame.blockStrongOverwritten;
              let dstFields = parentReadLog._fields.get(rk);
              if (!dstFields) {
                dstFields = new Set();
                parentReadLog._fields.set(rk, dstFields);
              }
              for (const fn of srcFields) {
                if (parentBso && parentBso.has(rk + '\x00' + fn)) continue;
                dstFields.add(fn);
              }
            } else if (rk === 'dom:__untracked_writes__' &&
                calleeReadLog._uwQueries && calleeReadLog._uwQueries.length > 0) {
              if (!parentReadLog._uwQueries) {
                parentReadLog._uwQueries = [];
                parentReadLog._uwQueryKeys = new Set();
              }
              for (let ui = 0; ui < calleeReadLog._uwQueries.length; ui++) {
                const q = calleeReadLog._uwQueries[ui];
                const dk = q && q.dedupKey;
                if (dk) {
                  if (parentReadLog._uwQueryKeys.has(dk)) continue;
                  parentReadLog._uwQueryKeys.add(dk);
                }
                parentReadLog._uwQueries.push(q);
              }
            } else if (calleeReadLog._recencyJoinWrites && calleeReadLog._recencyJoinWrites.has(rk) &&
                !(parentReadLog._fields && parentReadLog._fields.has(rk))) {
              const rj = calleeReadLog._recencyJoinWrites.get(rk);
              if (rj && rj.exitSummaryCell) {
                if (!parentReadLog._recencyJoinWrites) parentReadLog._recencyJoinWrites = new Map();
                const prev = parentReadLog._recencyJoinWrites.get(rk);
                if (!prev) {
                  parentReadLog._recencyJoinWrites.set(rk, { byPostCell: null, exitSummaryCell: rj.exitSummaryCell, allocFnId: rj.allocFnId || null });
                } else {
                  const merged = prev.exitSummaryCell
                    ? D.joinObject(prev.exitSummaryCell, rj.exitSummaryCell, null, null, { typeDB: ctx.typeDB }, D.join)
                    : rj.exitSummaryCell;
                  parentReadLog._recencyJoinWrites.set(rk, { byPostCell: null, exitSummaryCell: merged, allocFnId: prev.allocFnId || rj.allocFnId || null });
                }
              } else {
                parentReadLog._full.add(rk);
              }
            } else {
              parentReadLog._full.add(rk);
            }
          }
        }
      }
      if (calleeReadLog._saveOnlyFields && calleeReadLog._saveOnlyFields.size > 0) {
        const parentBso = ctx && ctx.frame && ctx.frame.blockStrongOverwritten;
        for (const [srk, sSet] of calleeReadLog._saveOnlyFields) {
          if (parentReadLog._full && parentReadLog._full.has(srk)) continue;
          parentReadLog.add(srk);
          if (parentReadLog._fields && !parentReadLog._fields.has(srk)) {
            parentReadLog._fields.set(srk, new Set());
          }
          for (const sfk of sSet) {
            if (parentBso && parentBso.has(srk + '\x00' + sfk)) continue;
            if (!parentReadLog._saveOnlyFields) parentReadLog._saveOnlyFields = new Map();
            let dstSo = parentReadLog._saveOnlyFields.get(srk);
            if (!dstSo) { dstSo = new Set(); parentReadLog._saveOnlyFields.set(srk, dstSo); }
            dstSo.add(sfk);
          }
        }
      }
      if (calleeReadLog._uwWrites && calleeReadLog._uwWrites.size > 0) {
        if (!parentReadLog._uwWrites) parentReadLog._uwWrites = new Map();
        for (const [bk, info] of calleeReadLog._uwWrites) {
          const prev = parentReadLog._uwWrites.get(bk);
          if (!prev) {
            parentReadLog._uwWrites.set(bk, { val: info.val, keyMeta: info.keyMeta });
          } else {
            const nextV = prev.val === info.val ? prev.val : D.join(prev.val, info.val, ctx.typeDB);
            const nextK = prev.keyMeta === info.keyMeta
              ? prev.keyMeta
              : (prev.keyMeta && info.keyMeta ? D.join(prev.keyMeta, info.keyMeta, ctx.typeDB) : (prev.keyMeta || info.keyMeta));
            if (nextV !== prev.val || nextK !== prev.keyMeta) {
              parentReadLog._uwWrites.set(bk, { val: nextV, keyMeta: nextK });
            }
          }
        }
      }
      if (calleeReadLog._arrPushWrites && calleeReadLog._arrPushWrites.size > 0) {
        if (!parentReadLog._arrPushWrites) parentReadLog._arrPushWrites = new Map();
        for (const [oid, info] of calleeReadLog._arrPushWrites) {
          if (!info || !info.pushedVal) continue;
          const prev = parentReadLog._arrPushWrites.get(oid);
          if (!prev) {
            parentReadLog._arrPushWrites.set(oid, { oldLo: info.oldLo, pushedVal: info.pushedVal });
          } else {
            const nextLo = info.oldLo < prev.oldLo ? info.oldLo : prev.oldLo;
            const nextV = prev.pushedVal === info.pushedVal ? prev.pushedVal : D.join(prev.pushedVal, info.pushedVal, ctx.typeDB);
            if (nextLo !== prev.oldLo || nextV !== prev.pushedVal) {
              parentReadLog._arrPushWrites.set(oid, { oldLo: nextLo, pushedVal: nextV });
            }
          }
        }
      }
    }
  }
  if (calleeTaintReachChecks && calleeTaintReachChecks.length > 0 && parentReadLog !== undefined) {
    for (let ti = 0; ti < calleeTaintReachChecks.length; ti++) {
      const tc = calleeTaintReachChecks[ti];
      propagateTaintReachCheckToParent(ctx, state.heap, rawPreCallHeap, tc.roots, tc.stopIds, tc.baseLabels, tc.baseChains);
    }
  }
  if (calleeSlotReadLog && parentSlotReadLog && calleeSlotReadLog.size > 0) {
    const ck = getCallerCapturedKeys();
    for (const sk of calleeSlotReadLog) {
      if (!callerShadowsLiveSlot(state, callerLiveBindings, callerFinalSlots, ck, sk)) {
        parentSlotReadLog.add(sk);
      }
    }
  }
  if (calleeResult) {
    if (ancestorRecFrame && ancestorRecFrame.recFixpoint) {
      const effRf = resolveEffectiveHeadRf(ancestorRecFrame.recFixpoint);
      const targetObs = (effRf && effRf !== ancestorRecFrame.recFixpoint)
        ? getOrCreateSccObs(effRf, ancestorRecFrame.recFixpoint.delegatedMemberKey || recMemberKey)
        : (effRf && effRf.obs);
      if (effRf && targetObs) {
        recordRecPassObservation(
          targetObs, rawPreCallHeap, rawExitHeap,
          thisValue, effectiveArgs, calleeResult.returnValue,
          !!calleeResult.alwaysThrows, ctx.typeDB
        );
        effRf.obsCount = (effRf.obsCount || 0) + 1;
      }
    } else if (enclosingSccHead) {
      const effRf = resolveEffectiveHeadRf(enclosingSccHead);
      if (effRf) {
        recordRecPassObservation(
          getOrCreateSccObs(effRf, recMemberKey), rawPreCallHeap, rawExitHeap,
          thisValue, effectiveArgs, calleeResult.returnValue,
          !!calleeResult.alwaysThrows, ctx.typeDB
        );
        effRf.obsCount = (effRf.obsCount || 0) + 1;
      }
    }
  }
  let freshExitPath, freshThrownPath, freshHasThrown, freshParamAddedSan, freshParamTruth;
  ({
    callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit,
    splitChangedParamIndices, splitDiscPropPairs,
    freshExitPath, freshThrownPath, freshHasThrown, freshParamAddedSan, freshParamTruth,
  } = computeFreshExitSplits({
    isEmptyOverlayOver, calleeFn, calleeInit, calleeResult, calleeThisDynKey, callerFn, callerThisArgReg, callerThisDynKey, closureCaptures, ctx, effectiveArgs, callerWantsExitSplits, getDeltaKeys, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, isRecursive, origCallerEffectiveArgs, paramToCallerDyn, rawExitHeap, rawPreCallHeap, rawThrownHeap, rebindDynIdx, restEntryCell, restEntryObjId, splitChangedParamIndices, splitDiscPropPairs, spreadTail, state, thisObjIdForDyn
  }));
  let cachedExitDynIdx = null;
  if (!calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows &&
      calleeResult.exitState && calleeResult.exitState.dynIdx) {
    cachedExitDynIdx = filterRebindableExitDynIdx(
      calleeResult.exitState.dynIdx,
      calleeFn,
      calleeThisDynKey,
      entryDynEntryByKey
    );
  }
  // Safe even when `ctx.walk.inRecPass1 > 0`: every `exactFlowOnly` summary is
  // stamped with `ctx.epochs.recRollback`, which `rollbackCtxForRecPass`
  // increments whenever any pass rolls back `ctx.taintFlows` / `taintEscapes`.
  const flowEmitDelta = flowsAfter - flowsBefore;
  const exactNoOpFlowReplay = !!(
    flowEmitDelta > 0 &&
    taintEscapesAfter === taintEscapesBefore &&
    innerHtmlAfter === innerHtmlBefore &&
    calleeEmittedFlowCalls === flowEmitDelta &&
    calleeEmittedFlows &&
    calleeEmittedFlows.length > 0
  );
  const allocFreeWalk = (ctx.epochs.siteAlloc || 0) === siteAllocBefore;
  const forInKeyFreeWalk = (ctx.epochs.forInKeyUsed || 0) === forInKeyUsedBefore;
  const ceLog = ctx.walk && ctx.walk.closureEnvAllocLog;
  let walkClosureEnvAllocs = null;
  if (completedResume) {
    walkClosureEnvAllocs = true;
  } else if (ceLog && ceLog.length > closureEnvAllocBefore) {
    walkClosureEnvAllocs = new Set();
    for (let ci = closureEnvAllocBefore; ci < ceLog.length; ci++) walkClosureEnvAllocs.add(ceLog[ci]);
  }
  const headPromotionCtx = storeCallSummary({
    isEmptyOverlayOver, readLiveSlotFrame, activeForInKey, allocFreeWalk, ancestorCutoffsClean, baseEpochKey, buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, cacheAllowed: cacheAllowed && !calleeHoistedRolledOver && !resumedEpochShifted && (ctx.walk.currentScriptReads || 0) === currentScriptReadsBefore && (ctx.alloc.nextExactHoleId || 0) === exactHoleIdBefore, cacheArgsFp, cachedExitDynIdx, calleeBranchSyms, calleeCalledFns, calleeCalledMemberKeys, calleeCalledUnknownMemberFns, calleeDeadGcObjIds, calleeEmittedFlows, calleeExtraAncNeededFns, calleeFn, calleeHitEntryDynKeys, calleeHoistedRecency, calleeInit, calleeNonCutoffStructFps, calleeObservedPromiseBox, calleeObservedSingletonId, calleeReadLog, calleeRecFpUsedFns, calleeResult, calleeRootHeapUsedFns, calleeShrunkArrLength, calleeSlotReadLog, calleeStackAllocObjIds, calleeRecvAllocObjIds, calleeUsedRecvAllowDeepFalse, calleeSiteAllocDepthFns, calleeSiteCtxFlags, calleeUsedEnvCellFns, calleeTaintReachChecks, calleeUnaliasedObjIds, calleeThisDynKey, callerPath, callerThisArgReg, callerThisDynKey, canParamMask, cbsAfter, cbsBefore, closureCaptures, ctx, deferredOwnRecFixpoint, eff, effectiveArgs, entryDynEntryByKey, epochKey, exactNoOpFlowReplay, extraArgsTag, flowsAfter, flowsBefore, forInKeyFreeWalk, freshEnvSnapshot, freshExitPath, freshHasThrown, freshParamAddedSan, freshParamTruth, freshThrownPath, getAlphaCanon, getBaseCacheKey, getDeltaKeys, getFlowInputKey, getFpAnyPBaseKey, getFpAnyPSiteKey, getFpAnyPSiteKeyNoFk, getFpBaseKey, getFpSiteKey, getFpSiteKeyNoFk, getHeapTag, getPureAnyPathKey, getPureCacheKey, getSiteCacheKey, getSiteCacheKeyNoFk, getStructCanon, hasDiscriminatedExitSplits, hasParamCallabilitySplit, hasPureKeys, instr, loc, mergedLiveSlots, noThisSafe, ownRecFixpoint: canPromoteOwnRec ? ownRecFixpoint : null, paramToCallerDyn, passCacheHasCutoff, passCacheHitList, passCacheStoreRf, pathKey, pathObsBefore, pathPrunedBefore, preEp, projectPathKeyForSyms, rawExitHeap, rawPreCallHeap, rawThrownHeap, rebindDynIdx, recFpParts, recordedIntoHeadRf, sideEffBefore, sideOutputBefore, sinkObsBefore, splitChangedParamIndices, splitDiscPropPairs, state, staticUsedParams, thisObjIdForDyn, thisValue, valHasRefinedProps, valueHasHeapHandle, walkClosureEnvAllocs
  });
  if (ceLog && closureEnvAllocBefore === 0 && ceLog.length > 0) ceLog.length = 0;
  if (canPromoteOwnRec) {
    const headObsReplayList = (!ancestorCutoffsClean && Array.isArray(passCacheHitList))
      ? passCacheHitList.filter(h => h && !h.cutoffInc && h.obsInc && (h.obsSnap || h.sccObsSnap))
      : null;
    promoteConvergedPassCache(ownRecFixpoint, headPromotionCtx, headObsReplayList, ctx);
  }
  if (calleeResult) {
    const calleeDidOpaqueDelete = !!((ctx.opaque.jsonPropDeletedEpoch || 0) > (sideEffBefore.opaqueJsonPropDeletedEpoch || 0));
    calleeResult = Object.assign({}, calleeResult, {
      exitHeap: rawExitHeap,
      thrownHeap: rawThrownHeap,
      exitPath: freshExitPath,
      thrownPath: freshThrownPath,
      paramAddedSan: freshParamAddedSan,
      paramTruth: freshParamTruth,
      envSnapshot: freshEnvSnapshot,
      hadOpaqueDelete: calleeDidOpaqueDelete,
    });
  }
  return { calleeDeadGcObjIds, calleeInit, calleeResult, calleeShrunkArrLength, calleeStackAllocObjIds, callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit, splitChangedParamIndices, splitDiscPropPairs };
  }
}

module.exports = { runCalleeWalkAndFixpoint };
