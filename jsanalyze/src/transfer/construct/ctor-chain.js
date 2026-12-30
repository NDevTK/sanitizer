// transfer/construct/ctor-chain.js — constructor chain execution, constructor
// summary cache lookup/replay/storage (with fresh-this alpha canonicalization,
// valId canonicalization, field-granular read snapshots/patches, and profiler
// diagnostics), and explicit object-return resolution.
//
// Strictly iterative, zero catch clauses, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const GEN = require('../../generations.js');
const { REASONS } = require('../../assumptions.js');
const { pushFrameEnv, popFrameEnv } = require('../frame-env.js');
const { markEscapedArgsValue, findHeapCellMentioningObjId } = require('../primitives.js');
const { effectSummaryOf, snapshotEpochs, epochCacheTag } = require('../effects.js');
const {
  profilerRecordSummaryHit,
  profilerRecordSummaryMiss,
  profilerRecordSummaryStore,
  profilerRecordSummaryStoreSkip,
  profilerNeedsMissDetail,
  describeCellDiffForProfile,
} = require('../../pipeline/context.js');
const {
  findValIdDiffKeys,
  collectValIdsFromVal,
  collectValIdsFromCell,
  remapValIdInVal,
  remapValIdInCell,
  remapValIdInFieldDelta,
  remapValIdInHeapKeys,
} = require('../interproc/param-remap.js');
const {
  CTOR_THIS_CANON,
  UNMAPPABLE,
  valHasAnyObjIdRef,
  cellHasAnyObjIdRef,
  remapObjIdInVal,
  remapObjIdInCell,
  remapObjIdInPatchMap,
  remapObjIdInFieldPatchMap,
  remapObjIdInKeyList,
} = require('./ctor-canon.js');
const { getSpreadTail } = require('./spread-args.js');
const { valueHasLiveEpochRefinedProps } = require('../interproc/recursion-helpers.js');

function computeCtorReturn(ctorFn, exitSt) {
  if (!ctorFn || !exitSt || !ctorFn.returns || ctorFn.returns.length === 0) return null;
  let nonPrimRet = null;
  let hasPrimRet = false;
  let hasUndefRet = false;
  let hasNonUndefPrimRet = false;
  for (const retReg of ctorFn.returns) {
    const v = D.getReg(exitSt, retReg);
    if (!v || v.kind === D.V.BOTTOM) continue;
    for (const variant of D.disjunctVariants(v)) {
      if (!variant || variant.kind === D.V.BOTTOM) continue;
      if (variant.kind === D.V.OBJECT || variant.kind === D.V.CLOSURE) {
        nonPrimRet = nonPrimRet ? D.join(nonPrimRet, variant) : variant;
      } else {
        hasPrimRet = true;
        if (variant.kind === D.V.CONCRETE && variant.value === undefined) {
          hasUndefRet = true;
        } else if (variant.kind === D.V.CONCRETE || variant.kind === D.V.INTERVAL || variant.kind === D.V.STR_PATTERN ||
            (variant.kind === D.V.OPAQUE && (variant.typeName === 'Number' || variant.typeName === 'String' ||
              variant.typeName === 'Boolean' || variant.typeName === 'BigInt' || variant.typeName === 'Symbol'))) {
          hasNonUndefPrimRet = true;
        } else {
          hasUndefRet = true;
          hasNonUndefPrimRet = true;
        }
      }
    }
  }
  return (nonPrimRet || hasNonUndefPrimRet) ? { nonPrimRet, hasPrimRet, hasUndefRet, hasNonUndefPrimRet } : null;
}

function applyFieldDeltaMapToHeap(baseHeap, fPatch, typeDB) {
  if (!fPatch || fPatch.size === 0) return baseHeap;
  const trackParentWrites = !!(baseHeap && baseHeap._readLog !== undefined);
  let updates = null;
  for (const [fk, delta] of fPatch) {
    if (trackParentWrites) {
      if (!delta || delta.isRecencyJoinDelta || delta.isUwDelta || delta.isArrPushDelta) {
        D.noteFieldWritePoison(baseHeap, fk, null);
      } else if (delta.entries) {
        for (let di = 0; di < delta.entries.length; di++) {
          const de = delta.entries[di];
          if (de && (de.isJoinWrite || (de.hasVal && !de.ma && !de.ao)) && de.val) {
            D.noteFieldWrite(baseHeap, fk, de.key, de.val, D.join, typeDB);
          } else if (de) {
            D.noteFieldWritePoison(baseHeap, fk, de.key);
          }
        }
      }
    }
    const curC = D.overlayGetRaw(baseHeap, fk);
    const nextC = D.applyCellFieldDeltaPatch(curC, delta, typeDB);
    if (nextC !== curC) {
      if (!updates) updates = new Map();
      updates.set(fk, nextC);
    }
  }
  return updates ? D.overlayMergeMap(baseHeap, updates) : baseHeap;
}

function remapVidPatchMap(patch, vidMap) {
  if (!patch || patch.size === 0 || !vidMap) return patch;
  let out = null;
  for (const [k, cell] of patch) {
    const nc = remapValIdInCell(cell, vidMap, null);
    if (nc !== cell) {
      if (!out) out = new Map(patch);
      out.set(k, nc);
    }
  }
  return out || patch;
}

function remapVidFieldPatchMap(fPatch, vidMap) {
  if (!fPatch || fPatch.size === 0 || !vidMap) return fPatch;
  let out = null;
  for (const [k, delta] of fPatch) {
    const nd = remapValIdInFieldDelta(delta, vidMap, null);
    if (nd !== delta) {
      if (!out) out = new Map(fPatch);
      out.set(k, nd);
    }
  }
  return out || fPatch;
}

function createCtorChain(deps, helpers) {
  const {
    getAnalyseFunction, buildArgsFingerprint, resolveCaptureValue, readLiveSlotFrame,
    markMayThrow, markDefiniteThrow, writeHeapCell,
  } = deps;
  const { allocRestArray } = helpers;

  async function executeCtorChain(params) {
    let {
      ctx, state, newState, instr, loc, chainEntries, thisRef,
      effectiveNewTarget, effectiveArgs, mergedLiveSlots,
      existedBefore, useFreshInit, workObjId, finalizeFreshInitOnThrow,
    } = params;

    let lastExitState = null;
    let lastExitVariants = null;
    let lastShapeSplitCells = null;
    let lastFn = null;
    let lastCachedReturn = null;
    let anyThrownVal = null;
    const valHasRefinedPropsCtor = (root, entryMutCount) =>
      valueHasLiveEpochRefinedProps(ctx, root, entryMutCount);

    for (let entryIdx = 0; entryIdx < chainEntries.length; entryIdx++) {
      const entry = chainEntries[entryIdx];
      const fn = entry.fn;
      const closure = entry.closure;
      if (!ctx.walk.invokedFns) ctx.walk.invokedFns = new Set();
      ctx.walk.invokedFns.add(fn.id);
      let calleeInit = D.createStateSharingHeap(newState);
      let closureCaptures = (closure && closure.captures) || fn.captures || [];
      for (const cap of closureCaptures) {
        if (!cap || cap.innerReg == null) continue;
        const val = resolveCaptureValue(ctx, state, instr, cap);
        if (val) {
          calleeInit = D.setReg(calleeInit, cap.innerReg, val);
        }
      }
      if (fn.selfReg != null && closure) {
        calleeInit = D.setReg(calleeInit, fn.selfReg, closure);
      }
      if (fn.thisReg != null) {
        calleeInit = D.setReg(calleeInit, fn.thisReg, thisRef);
      }
      if (fn.newTargetReg != null) {
        calleeInit = D.setReg(calleeInit, fn.newTargetReg, effectiveNewTarget || D.concrete(undefined, undefined, loc));
      }
      const spreadTail = getSpreadTail(effectiveArgs);
      const restIdx = fn.restParamIndex != null ? fn.restParamIndex : -1;
      const normalParamCount = restIdx >= 0 ? restIdx : fn.params.length;
      for (let i = 0; i < normalParamCount && i < fn.params.length; i++) {
        const paramReg = fn.params[i];
        let argValue;
        if (spreadTail && i >= spreadTail.tailStart) {
          argValue = spreadTail.exactMaxLen != null
            ? D.concrete(undefined, undefined, loc)
            : (i < spreadTail.minLen
                ? spreadTail.tail
                : D.join(spreadTail.tail, D.concrete(undefined, undefined, loc)));
        } else {
          argValue = effectiveArgs[i] || D.concrete(undefined, undefined, loc);
        }
        calleeInit = D.setReg(calleeInit, paramReg, argValue);
      }
      if (restIdx >= 0 && restIdx < fn.params.length) {
        const restParamReg = fn.params[restIdx];
        const tailArgs = effectiveArgs.slice(restIdx);
        const restObj = allocRestArray(ctx, newState, instr, tailArgs, loc, spreadTail, restIdx);
        calleeInit = writeHeapCell(calleeInit, restObj.objId, restObj.cell);
        calleeInit = D.setReg(calleeInit, restParamReg, restObj.ref);
      }

      const parentReadLog = newState.heap ? newState.heap._readLog : undefined;
      const parentSlotReadLog = ctx.frame.slotReadLog || null;
      const origRawPreCtorHeap = D.overlayWithoutReadLog(calleeInit.heap);
      let rawPreCtorHeap = origRawPreCtorHeap;
      let curThisRef = thisRef;
      let curNewTarget = effectiveNewTarget;
      let curEffectiveArgs = effectiveArgs;

      // Canonicalize call-scoped `valId`s across constructor inputs and heap
      // delta so repeated `new Ctor(x)` invocations differing only in per-call
      // `valId` tags share cached constructor summaries.
      let entryCanonToVid = null;
      let entryValIdCellKeys = null;
      if (ctx.walk.liveValIdCount > 0) {
        const vidToCanon = new Map();
        const canonToVid = [];
        collectValIdsFromVal(curThisRef, vidToCanon, canonToVid);
        if (curNewTarget) collectValIdsFromVal(curNewTarget, vidToCanon, canonToVid);
        if (curEffectiveArgs) {
          for (let ai = 0; ai < curEffectiveArgs.length; ai++) {
            collectValIdsFromVal(curEffectiveArgs[ai], vidToCanon, canonToVid);
          }
        }
        if (closureCaptures && closureCaptures.length > 0) {
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            const cap = closureCaptures[ci];
            if (!cap) continue;
            if (cap.innerReg != null) {
              collectValIdsFromVal(D.getReg(calleeInit, cap.innerReg), vidToCanon, canonToVid);
            } else if (cap.value) {
              collectValIdsFromVal(cap.value, vidToCanon, canonToVid);
            }
          }
        }
        const vidDeltaKeys = [];
        if (ctx.walk.valIdBaseHeap && rawPreCtorHeap && rawPreCtorHeap !== ctx.walk.valIdBaseHeap) {
          const matchedKeys = findValIdDiffKeys(ctx.walk.valIdBaseHeap, rawPreCtorHeap);
          if (matchedKeys.length > 1) matchedKeys.sort();
          for (let ki = 0; ki < matchedKeys.length; ki++) {
            const k = matchedKeys[ki];
            const c = D.overlayGetRaw(rawPreCtorHeap, k);
            if (c && collectValIdsFromCell(c, vidToCanon, canonToVid)) {
              vidDeltaKeys.push(k);
            }
          }
        }
        if (canonToVid.length > 0) {
          let needsVidRemap = false;
          for (let vi = 0; vi < canonToVid.length; vi++) {
            if (canonToVid[vi] !== '$v' + vi) { needsVidRemap = true; break; }
          }
          if (needsVidRemap) {
            entryCanonToVid = canonToVid;
            if (vidDeltaKeys.length > 0) entryValIdCellKeys = vidDeltaKeys;
            const entryValMemo = new Map();
            const nThis = remapValIdInVal(curThisRef, vidToCanon, null, entryValMemo);
            if (nThis !== curThisRef) curThisRef = nThis;
            if (curNewTarget) {
              const nNt = remapValIdInVal(curNewTarget, vidToCanon, null, entryValMemo);
              if (nNt !== curNewTarget) curNewTarget = nNt;
            }
            if (curEffectiveArgs && curEffectiveArgs.length > 0) {
              let nextEA = null;
              for (let ai = 0; ai < curEffectiveArgs.length; ai++) {
                const nv = remapValIdInVal(curEffectiveArgs[ai], vidToCanon, null, entryValMemo);
                if (nv !== curEffectiveArgs[ai]) {
                  if (!nextEA) nextEA = curEffectiveArgs.slice();
                  nextEA[ai] = nv;
                }
              }
              if (nextEA) curEffectiveArgs = nextEA;
            }
            if (closureCaptures && closureCaptures.length > 0) {
              let nextCC = null;
              for (let ci = 0; ci < closureCaptures.length; ci++) {
                const cap = closureCaptures[ci];
                if (!cap || !cap.value) continue;
                const nv = remapValIdInVal(cap.value, vidToCanon, null, entryValMemo);
                if (nv !== cap.value) {
                  if (!nextCC) nextCC = closureCaptures.slice();
                  nextCC[ci] = Object.freeze(Object.assign({}, cap, { value: nv }));
                }
              }
              if (nextCC) closureCaptures = nextCC;
            }
            if (calleeInit.regs) {
              for (const [r, rv] of D.overlayEntries(calleeInit.regs)) {
                const nv = remapValIdInVal(rv, vidToCanon, null, entryValMemo);
                if (nv !== rv) calleeInit = D.setReg(calleeInit, r, nv);
              }
            }
            if (vidDeltaKeys.length > 0) {
              const nH = remapValIdInHeapKeys(rawPreCtorHeap, vidDeltaKeys, vidToCanon, null, null, entryValMemo);
              if (nH !== rawPreCtorHeap) {
                rawPreCtorHeap = nH;
                calleeInit = D.withHeap(calleeInit, nH);
              }
            }
          }
        }
      }

      // Alpha-canonicalize fresh unreferenced receiver `workObjId` -> `$CTOR_THIS$`
      // so calls across different call stacks (`O:n:i3772@c40691` vs `@c40700`)
      // and across call sites (when inner-allocation-free) share one summary.
      let canCanonThis = !!(
        !existedBefore &&
        entryIdx === 0 &&
        curThisRef && curThisRef.kind === D.V.OBJECT && curThisRef.objId === workObjId &&
        typeof workObjId === 'string' && workObjId.length > 0 &&
        !D.isDomCellKey(workObjId) &&
        !workObjId.startsWith('builtin:') && !workObjId.startsWith('env:') &&
        !(curNewTarget && valHasAnyObjIdRef(curNewTarget, workObjId))
      );
      if (canCanonThis && curEffectiveArgs) {
        for (let ai = 0; ai < curEffectiveArgs.length; ai++) {
          if (curEffectiveArgs[ai] && valHasAnyObjIdRef(curEffectiveArgs[ai], workObjId)) {
            canCanonThis = false; break;
          }
        }
      }
      if (canCanonThis && closureCaptures) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          const cv = cap && (cap.innerReg != null ? D.getReg(calleeInit, cap.innerReg) : cap.value);
          if (cv && valHasAnyObjIdRef(cv, workObjId)) {
            canCanonThis = false; break;
          }
        }
      }
      const preThisCell = canCanonThis ? D.overlayGetRaw(rawPreCtorHeap, workObjId) : null;
      if (canCanonThis && preThisCell && cellHasAnyObjIdRef(preThisCell, workObjId)) {
        canCanonThis = false;
      }

      // Compute fingerprints AFTER binding params/captures and canonicalizing valIds.
      const ctorArgsFp = buildArgsFingerprint(fn, calleeInit, closureCaptures, curThisRef, false, curEffectiveArgs, true);
      const canonThisRef = canCanonThis
        ? Object.freeze(Object.assign({}, curThisRef, { objId: CTOR_THIS_CANON }))
        : null;
      const canonArgsFp = canCanonThis
        ? buildArgsFingerprint(fn, calleeInit, closureCaptures, canonThisRef, false, curEffectiveArgs, true)
        : null;

      const activeForInKey = typeof ctx.frame.activeForInKey === 'string' ? ctx.frame.activeForInKey : null;
      const isRecursiveCtor = !!(newState.callStack && newState.callStack.some(f => f && f.funcId === fn.id && f.isConstruct));
      const ctorFrame = {
        funcId: fn.id,
        isConstruct: true,
        argsFp: ctorArgsFp,
        callSiteId: instr._id,
        forInKey: activeForInKey,
        isRecursive: isRecursiveCtor,
        thisVal: curThisRef,
        usesThis: !!(effectSummaryOf(ctx, fn).usesThis),
      };
      if (D.callStackContains(newState, ctorFrame)) continue;
      const ctorCallerPath = ctx.frame.path || null;
      if (ctorCallerPath) calleeInit = D.withPath(calleeInit, ctorCallerPath);
      calleeInit = D.pushCallStack(calleeInit, ctorFrame);

      const ctorCacheAllowed = !fn.isGenerator &&
        (ctx.accept == null || ctx.accept.has(REASONS.SUMMARY_REUSED));
      let inputsHaveRefProps = false;
      if (ctx.gens.hasRefinements) {
        if (valHasRefinedPropsCtor(curThisRef) || valHasRefinedPropsCtor(curNewTarget)) {
          inputsHaveRefProps = true;
        }
        if (!inputsHaveRefProps && curEffectiveArgs) {
          for (let ai = 0; ai < curEffectiveArgs.length; ai++) {
            if (valHasRefinedPropsCtor(curEffectiveArgs[ai])) { inputsHaveRefProps = true; break; }
          }
        }
        if (!inputsHaveRefProps && closureCaptures) {
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            if (valHasRefinedPropsCtor(closureCaptures[ci] && closureCaptures[ci].value)) {
              inputsHaveRefProps = true; break;
            }
          }
        }
      }
      const preEp = snapshotEpochs(ctx);
      const epochKey = epochCacheTag(preEp, inputsHaveRefProps, true);
      const pathKey = ctorCallerPath ? ctorCallerPath.expr : '';
      const ntTag = curNewTarget ? ('|nt=' + D.valueFingerprint(curNewTarget, true)) : '';
      const fkTag = activeForInKey ? ('|fk=' + activeForInKey) : '';
      const siteTag = '|cs=' + instr._id;
      const ctorCanonBaseKey = canCanonThis
        ? ('cfpc=' + fn.id + '|a=' + canonArgsFp + ntTag + '|p=' + pathKey + epochKey + fkTag)
        : null;
      const ctorCanonAnyPBaseKey = canCanonThis
        ? ('cfpc=' + fn.id + '|a=' + canonArgsFp + ntTag + '|p=*' + epochKey + fkTag)
        : null;
      const ctorCanonSiteKey = canCanonThis ? (ctorCanonBaseKey + siteTag) : null;
      const ctorCanonAnyPSiteKey = canCanonThis ? (ctorCanonAnyPBaseKey + siteTag) : null;
      const ctorFpKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=' + pathKey + epochKey + siteTag + fkTag;
      const ctorFpAnyPKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=*' + epochKey + siteTag + fkTag;

      const curKeyParts = (ctx && ctx.profiler)
        ? {
            argsFp: (canCanonThis ? canonArgsFp : ctorArgsFp) + ntTag,
            pathKey,
            epochKey,
            siteId: instr._id,
            forInKey: activeForInKey || '',
          }
        : null;

      const matchSlotSnap = (snap) => {
        if (!snap || snap.length === 0) return true;
        for (let si = 0; si < snap.length; si += 2) {
          const cur = readLiveSlotFrame(mergedLiveSlots, snap[si]);
          const prev = snap[si + 1];
          if (cur === prev) continue;
          if (!cur || !prev || !D.equals(cur, prev)) return false;
        }
        return true;
      };
      let ctorCacheHit = null;
      let ctorHitIsCanon = false;
      let ctorHitKind = null;
      let ctorMissReason = null;
      let ctorMissDetail = null;
      const trackCtorMiss = !!(ctx && ctx.profiler);
      const needHeapDetail = trackCtorMiss && profilerNeedsMissDetail(ctx.profiler, fn, 'heapCellDiff');
      if (ctorCacheAllowed && fn._ctorSummaryCache) {
        if (trackCtorMiss && fn._ctorSummaryCache.size === 0) ctorMissReason = 'cold';
        let heapLookupCache = null;
        const readCellCached = (k) => {
          if (heapLookupCache) {
            const h = heapLookupCache.get(k);
            if (h !== undefined) return h === null ? undefined : h;
            const c = D.overlayGetRaw(rawPreCtorHeap, k);
            heapLookupCache.set(k, c === undefined ? null : c);
            return c;
          }
          return D.overlayGetRaw(rawPreCtorHeap, k);
        };
        const recordHeapMiss = (cid, curCell, cachedCell, fieldNames) => {
          ctorMissReason = 'heapCellDiff';
          if (needHeapDetail && !ctorMissDetail) {
            ctorMissDetail = describeCellDiffForProfile(cid, curCell, cachedCell, fieldNames);
          }
        };
        const matchEntry = (ce, isCanonBucket) => {
          if (ce.requiredMutCount != null && ce.requiredMutCount !== preEp.mutCount) {
            if (trackCtorMiss) ctorMissReason = 'mutCountDiff';
            return false;
          }
          if (isCanonBucket && (
              (ce.writtenPatch && ce.writtenPatch.has(workObjId)) ||
              (ce.writtenFieldPatch && ce.writtenFieldPatch.has(workObjId)) ||
              (ce.thrownPatch && ce.thrownPatch.has(workObjId)) ||
              (ce.thrownFieldPatch && ce.thrownFieldPatch.has(workObjId)))) {
            return false;
          }
          const resolveKey = (k) => (isCanonBucket && k === CTOR_THIS_CANON) ? workObjId : k;
          const snap = ce.readSnap;
          const snapMasks = ce.readSnapAuxMasks || null;
          if (snap && snap.length > 0) {
            const hotIdx = ce._hotIdx || 0;
            if (hotIdx < snap.length) {
              const hk = resolveKey(snap[hotIdx]);
              const hc = readCellCached(hk);
              const hCached = snap[hotIdx + 1];
              const hMask = snapMasks ? snapMasks[hotIdx >> 1] : D.AUX_META_ALL;
              if (hc !== hCached && !D.cellsEquivalentForCache(hc, hCached, hMask)) {
                if (trackCtorMiss) recordHeapMiss(hk, hc, hCached, null);
                return false;
              }
            }
            for (let si = 0; si < snap.length; si += 2) {
              if (si === hotIdx) continue;
              const sk = resolveKey(snap[si]);
              const curCell = readCellCached(sk);
              const cachedCell = snap[si + 1];
              const sMask = snapMasks ? snapMasks[si >> 1] : D.AUX_META_ALL;
              if (curCell !== cachedCell && !D.cellsEquivalentForCache(curCell, cachedCell, sMask)) {
                ce._hotIdx = si;
                if (trackCtorMiss) recordHeapMiss(sk, curCell, cachedCell, null);
                return false;
              }
            }
          }
          const fSnap = ce.fieldReadSnap;
          if (fSnap && fSnap.length > 0) {
            for (let fi = 0; fi < fSnap.length; fi += 4) {
              const fk = resolveKey(fSnap[fi]);
              const curCell = readCellCached(fk);
              const cachedCell = fSnap[fi + 1];
              const fNames = fSnap[fi + 2];
              const auxMask = fSnap[fi + 3];
              if (curCell !== cachedCell && !D.cellsFieldsEquivForCache(curCell, cachedCell, fNames, auxMask)) {
                if (trackCtorMiss) recordHeapMiss(fk, curCell, cachedCell, fNames);
                return false;
              }
            }
          }
          if (!matchSlotSnap(ce.slotReadSnap)) {
            if (trackCtorMiss) ctorMissReason = 'slotDiff';
            return false;
          }
          if (ce.unaliasedObjIds && ce.unaliasedObjIds.length > 0) {
            for (let ui = 0; ui < ce.unaliasedObjIds.length; ui++) {
              const uoid = ce.unaliasedObjIds[ui];
              if (D.overlayGetRaw(rawPreCtorHeap, uoid) !== undefined &&
                  findHeapCellMentioningObjId(ctx, rawPreCtorHeap, uoid) !== null) {
                if (trackCtorMiss) ctorMissReason = 'unaliasedDiff';
                return false;
              }
            }
          }
          return true;
        };
        const matchBucket = (bKey, isCanonBucket) => {
          if (!bKey) return null;
          const bucket = fn._ctorSummaryCache.get(bKey);
          if (!bucket) return null;
          if (!heapLookupCache) heapLookupCache = new Map();
          const resolveKey = (k) => (isCanonBucket && k === CTOR_THIS_CANON) ? workObjId : k;
          if (bucket.byFirst) {
            for (const [firstId, fpMap] of bucket.byFirst) {
              const rk = resolveKey(firstId);
              const curCell = readCellCached(rk);
              const list = fpMap.get(D.cellCacheFingerprint(curCell));
              if (!list) {
                if (trackCtorMiss && !ctorMissReason) {
                  const sampleList = fpMap.values().next().value;
                  const sampleEntry = Array.isArray(sampleList) && sampleList.length > 0 ? sampleList[sampleList.length - 1] : null;
                  const cachedFirst = sampleEntry && sampleEntry.readSnap ? sampleEntry.readSnap[1] : undefined;
                  recordHeapMiss(rk, curCell, cachedFirst, null);
                }
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchEntry(list[bi], isCanonBucket)) return list[bi];
              }
            }
          }
          if (bucket.byFirstAux) {
            for (const aSlot of bucket.byFirstAux.values()) {
              const rk = resolveKey(aSlot.firstId);
              const curCell = readCellCached(rk);
              const list = aSlot.fpMap.get(D.cellCacheFingerprint(curCell, aSlot.auxMetaMask));
              if (!list) {
                if (trackCtorMiss && !ctorMissReason) {
                  const sampleList = aSlot.fpMap.values().next().value;
                  const sampleEntry = Array.isArray(sampleList) && sampleList.length > 0 ? sampleList[sampleList.length - 1] : null;
                  const cachedFirst = sampleEntry && sampleEntry.readSnap ? sampleEntry.readSnap[1] : undefined;
                  recordHeapMiss(rk, curCell, cachedFirst, null);
                }
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchEntry(list[bi], isCanonBucket)) return list[bi];
              }
            }
          }
          if (bucket.byFirstField) {
            for (const fSlot of bucket.byFirstField.values()) {
              const rk = resolveKey(fSlot.firstId);
              const curCell = readCellCached(rk);
              const list = fSlot.fpMap.get(D.cellFieldsCacheFingerprint(curCell, fSlot.fieldNames, fSlot.auxMetaMask));
              if (!list) {
                if (trackCtorMiss && !ctorMissReason) {
                  const sampleList = fSlot.fpMap.values().next().value;
                  const sampleEntry = Array.isArray(sampleList) && sampleList.length > 0 ? sampleList[sampleList.length - 1] : null;
                  const cachedFirst = sampleEntry && sampleEntry.fieldReadSnap ? sampleEntry.fieldReadSnap[1] : undefined;
                  recordHeapMiss(rk, curCell, cachedFirst, fSlot.fieldNames);
                }
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchEntry(list[bi], isCanonBucket)) return list[bi];
              }
            }
          }
          if (bucket.empty) {
            for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
              if (matchEntry(bucket.empty[bi], isCanonBucket)) return bucket.empty[bi];
            }
          }
          return null;
        };
        if (canCanonThis) {
          ctorCacheHit = matchBucket(ctorCanonBaseKey, true);
          if (ctorCacheHit) { ctorHitIsCanon = true; ctorHitKind = 'ctorCanonBase'; }
          if (!ctorCacheHit) {
            ctorCacheHit = matchBucket(ctorCanonAnyPBaseKey, true);
            if (ctorCacheHit) { ctorHitIsCanon = true; ctorHitKind = 'ctorCanonBase'; }
          }
          if (!ctorCacheHit) {
            ctorCacheHit = matchBucket(ctorCanonSiteKey, true);
            if (ctorCacheHit) { ctorHitIsCanon = true; ctorHitKind = 'ctorCanonSite'; }
          }
          if (!ctorCacheHit) {
            ctorCacheHit = matchBucket(ctorCanonAnyPSiteKey, true);
            if (ctorCacheHit) { ctorHitIsCanon = true; ctorHitKind = 'ctorCanonSite'; }
          }
        }
        if (!ctorCacheHit) {
          ctorCacheHit = matchBucket(ctorFpKey, false) || matchBucket(ctorFpAnyPKey, false);
          if (ctorCacheHit) ctorHitKind = 'ctorFp';
        }
        if (!ctorCacheHit && trackCtorMiss && !ctorMissReason) ctorMissReason = 'argsOrPathMiss';
      } else if (trackCtorMiss) {
        ctorMissReason = ctorCacheAllowed ? 'cold' : 'ineligible';
      }

      let canonBackMap = null;
      if (entryCanonToVid && entryCanonToVid.length > 0) {
        canonBackMap = new Map();
        for (let vi = 0; vi < entryCanonToVid.length; vi++) {
          canonBackMap.set('$v' + vi, entryCanonToVid[vi]);
        }
      }

      if (ctx && ctx.profiler) {
        if (ctorCacheHit) profilerRecordSummaryHit(ctx.profiler, fn, ctorHitKind);
        else profilerRecordSummaryMiss(ctx.profiler, fn, ctorMissReason, curKeyParts, ctorMissDetail);
      }
      if (ctorCacheHit) {
        if (ctx && ctx.epochs) ctx.epochs.forInKeyUsed = (ctx.epochs.forInKeyUsed || 0) + 1;
        if (ctorCacheHit.mutatedRefinements && ctx.gens.hasRefinements) {
          if (ctorCacheHit.mutatedRefinements === 'obj') {
            GEN.markObjHeapMutated(ctx);
          } else {
            ctx.epochs.mutCount = (ctx.epochs.mutCount || 0) + 1;
          }
        }
        const resolveKeyHit = (k) => (ctorHitIsCanon && k === CTOR_THIS_CANON) ? workObjId : k;
        if (parentReadLog !== undefined) {
          if (ctorCacheHit.readSnap) {
            const snapMasks = ctorCacheHit.readSnapAuxMasks || null;
            for (let si = 0; si < ctorCacheHit.readSnap.length; si += 2) {
              const rk = resolveKeyHit(ctorCacheHit.readSnap[si]);
              parentReadLog.add(rk);
              if (parentReadLog._full) parentReadLog._full.add(rk);
              const am = snapMasks ? snapMasks[si >> 1] : D.AUX_META_ALL;
              if (am && parentReadLog._auxMeta) {
                const prev = parentReadLog._auxMeta.get(rk) || 0;
                if ((prev | am) !== prev) parentReadLog._auxMeta.set(rk, prev | am);
              }
            }
          }
          if (ctorCacheHit.fieldReadSnap) {
            for (let fi = 0; fi < ctorCacheHit.fieldReadSnap.length; fi += 4) {
              const fk = resolveKeyHit(ctorCacheHit.fieldReadSnap[fi]);
              const fNames = ctorCacheHit.fieldReadSnap[fi + 2];
              const am = ctorCacheHit.fieldReadSnap[fi + 3];
              parentReadLog.add(fk);
              if (parentReadLog._full && !parentReadLog._full.has(fk) && parentReadLog._fields) {
                let dst = parentReadLog._fields.get(fk);
                if (!dst) { dst = new Set(); parentReadLog._fields.set(fk, dst); }
                for (let ni = 0; ni < fNames.length; ni++) dst.add(fNames[ni]);
              }
              if (am && parentReadLog._auxMeta) {
                const prev = parentReadLog._auxMeta.get(fk) || 0;
                if ((prev | am) !== prev) parentReadLog._auxMeta.set(fk, prev | am);
              }
            }
          }
        }
        if (parentSlotReadLog && ctorCacheHit.slotReadSnap) {
          for (let si = 0; si < ctorCacheHit.slotReadSnap.length; si += 2) {
            parentSlotReadLog.add(ctorCacheHit.slotReadSnap[si]);
          }
        }
        if (ctorCacheHit.unaliasedObjIds && ctorCacheHit.unaliasedObjIds.length > 0) {
          if (!ctx.frame.unaliasedObjIds) ctx.frame.unaliasedObjIds = new Set();
          for (let ui = 0; ui < ctorCacheHit.unaliasedObjIds.length; ui++) {
            ctx.frame.unaliasedObjIds.add(ctorCacheHit.unaliasedObjIds[ui]);
          }
        }
        ctx.assumptions.raise(
          REASONS.SUMMARY_REUSED,
          'constructor call to `' + (fn.name || fn.id) + '` replayed from summary cache instead of walking fresh',
          loc
        );
        let hitWrittenKeys = ctorCacheHit.writtenHeapKeys;
        let hitWrittenPatch = ctorCacheHit.writtenPatch;
        let hitWrittenFieldPatch = ctorCacheHit.writtenFieldPatch;
        let hitDeletedKeys = ctorCacheHit.deletedKeys;
        let hitThrownPatch = ctorCacheHit.thrownPatch;
        let hitThrownFieldPatch = ctorCacheHit.thrownFieldPatch;
        let hitCtorReturn = ctorCacheHit.ctorReturn;
        let hitThrownValue = ctorCacheHit.thrownValue;
        let hitShapeSplitCells = ctorCacheHit.shapeSplitCells || null;

        if (ctorHitIsCanon) {
          hitWrittenKeys = remapObjIdInKeyList(hitWrittenKeys, CTOR_THIS_CANON, workObjId);
          hitDeletedKeys = remapObjIdInKeyList(hitDeletedKeys, CTOR_THIS_CANON, workObjId);
          hitWrittenPatch = remapObjIdInPatchMap(hitWrittenPatch, CTOR_THIS_CANON, workObjId);
          hitWrittenFieldPatch = remapObjIdInFieldPatchMap(hitWrittenFieldPatch, CTOR_THIS_CANON, workObjId);
          hitThrownPatch = remapObjIdInPatchMap(hitThrownPatch, CTOR_THIS_CANON, workObjId);
          hitThrownFieldPatch = remapObjIdInFieldPatchMap(hitThrownFieldPatch, CTOR_THIS_CANON, workObjId);
          if (hitCtorReturn && hitCtorReturn.nonPrimRet) {
            const nr = remapObjIdInVal(hitCtorReturn.nonPrimRet, CTOR_THIS_CANON, workObjId);
            if (nr !== hitCtorReturn.nonPrimRet) {
              hitCtorReturn = { nonPrimRet: nr, hasPrimRet: hitCtorReturn.hasPrimRet };
            }
          }
          if (hitThrownValue) {
            hitThrownValue = remapObjIdInVal(hitThrownValue, CTOR_THIS_CANON, workObjId);
          }
          if (hitShapeSplitCells) {
            const remapped = new Array(hitShapeSplitCells.length);
            let splitOk = true;
            for (let si = 0; si < hitShapeSplitCells.length; si++) {
              const mc = remapObjIdInCell(hitShapeSplitCells[si], CTOR_THIS_CANON, workObjId);
              if (mc === UNMAPPABLE) { splitOk = false; break; }
              remapped[si] = mc;
            }
            hitShapeSplitCells = splitOk ? remapped : null;
          }
        }
        if (canonBackMap) {
          hitWrittenPatch = remapVidPatchMap(hitWrittenPatch, canonBackMap);
          hitWrittenFieldPatch = remapVidFieldPatchMap(hitWrittenFieldPatch, canonBackMap);
          hitThrownPatch = remapVidPatchMap(hitThrownPatch, canonBackMap);
          hitThrownFieldPatch = remapVidFieldPatchMap(hitThrownFieldPatch, canonBackMap);
          if (hitCtorReturn && hitCtorReturn.nonPrimRet) {
            const nr = remapValIdInVal(hitCtorReturn.nonPrimRet, canonBackMap, null);
            if (nr !== hitCtorReturn.nonPrimRet) {
              hitCtorReturn = { nonPrimRet: nr, hasPrimRet: hitCtorReturn.hasPrimRet };
            }
          }
          if (hitThrownValue) {
            hitThrownValue = remapValIdInVal(hitThrownValue, canonBackMap, null);
          }
          if (hitShapeSplitCells) {
            const remapped = new Array(hitShapeSplitCells.length);
            for (let si = 0; si < hitShapeSplitCells.length; si++) {
              remapped[si] = remapValIdInCell(hitShapeSplitCells[si], canonBackMap, null);
            }
            hitShapeSplitCells = remapped;
          }
        }

        if (hitWrittenKeys && ctx.alloc.singletonObjIds.size > 0) {
          for (let wi = 0; wi < hitWrittenKeys.length; wi++) {
            const wk = hitWrittenKeys[wi];
            if ((existedBefore || wk !== workObjId) && D.overlayGetRaw(origRawPreCtorHeap, wk)) {
              ctx.alloc.singletonObjIds.delete(wk);
              ctx.alloc.multiAllocObjIds.add(wk);
            }
          }
        }
        if (ctx.alloc.singletonFnCells && ctx.alloc.singletonFnCells.size > 0) {
          const dropFnCells = (root) => {
            if (!root || root.kind === D.V.BOTTOM) return;
            const vs = D.disjunctVariants(root);
            for (let vi = 0; vi < vs.length; vi++) {
              const vv = vs[vi];
              if (vv && vv.kind === D.V.CLOSURE && vv.fnCell && ctx.alloc.singletonFnCells.has(vv.fnCell)) {
                ctx.alloc.singletonFnCells.delete(vv.fnCell);
                ctx.alloc.multiAllocFnCells.add(vv.fnCell);
              }
            }
          };
          if (hitCtorReturn && hitCtorReturn.nonPrimRet) dropFnCells(hitCtorReturn.nonPrimRet);
          if (hitThrownValue) dropFnCells(hitThrownValue);
          if (hitWrittenPatch) {
            for (const cell of hitWrittenPatch.values()) {
              if (cell && cell.fields) {
                for (const fk in cell.fields) dropFnCells(cell.fields[fk]);
              }
            }
          }
          if (hitWrittenFieldPatch) {
            for (const delta of hitWrittenFieldPatch.values()) {
              if (delta && delta.entries) {
                for (let ei = 0; ei < delta.entries.length; ei++) {
                  if (delta.entries[ei].hasVal) dropFnCells(delta.entries[ei].val);
                }
              }
            }
          }
          if (hitShapeSplitCells) {
            for (let si = 0; si < hitShapeSplitCells.length; si++) {
              const sc = hitShapeSplitCells[si];
              if (sc && sc.fields) {
                for (const fk in sc.fields) dropFnCells(sc.fields[fk]);
              }
            }
          }
        }

        let nextHeap = origRawPreCtorHeap;
        if (hitWrittenPatch && hitWrittenPatch.size > 0) {
          nextHeap = D.overlayMergeMap(nextHeap, hitWrittenPatch);
        }
        if (hitWrittenFieldPatch && hitWrittenFieldPatch.size > 0) {
          nextHeap = applyFieldDeltaMapToHeap(nextHeap, hitWrittenFieldPatch, ctx.typeDB);
        }
        if (hitDeletedKeys) {
          for (let di = 0; di < hitDeletedKeys.length; di++) {
            nextHeap = D.overlayDelete(nextHeap, hitDeletedKeys[di]);
          }
        }
        if (parentReadLog !== undefined) nextHeap = D.overlayWithReadLog(nextHeap, parentReadLog);
        newState = D.withHeap(newState, nextHeap);
        lastExitState = null;
        lastExitVariants = null;
        lastShapeSplitCells = hitShapeSplitCells;
        lastFn = fn;
        lastCachedReturn = hitCtorReturn;
        if (hitThrownValue && hitThrownValue.kind !== D.V.BOTTOM) {
          anyThrownVal = anyThrownVal ? D.join(anyThrownVal, hitThrownValue) : hitThrownValue;
          markEscapedArgsValue(ctx, hitThrownValue, true);
          if (ctorCacheHit.alwaysThrows) {
            if ((hitThrownPatch && hitThrownPatch.size > 0) ||
                (hitThrownFieldPatch && hitThrownFieldPatch.size > 0)) {
              let th = origRawPreCtorHeap;
              if (hitThrownPatch && hitThrownPatch.size > 0) th = D.overlayMergeMap(th, hitThrownPatch);
              if (hitThrownFieldPatch && hitThrownFieldPatch.size > 0) {
                th = applyFieldDeltaMapToHeap(th, hitThrownFieldPatch, ctx.typeDB);
              }
              if (parentReadLog !== undefined) th = D.overlayWithReadLog(th, parentReadLog);
              newState = D.withHeap(newState, th);
            }
            newState = finalizeFreshInitOnThrow(newState, hitThrownValue);
            newState = markDefiniteThrow(ctx, newState, hitThrownValue, loc);
            return { kind: 'throw', state: newState };
          }
          if (hitThrownPatch && hitThrownPatch.size > 0) {
            let heapUpdates = null;
            for (const [k, tc] of hitThrownPatch) {
              if (!tc) continue;
              const pc = D.overlayGet(origRawPreCtorHeap, k);
              if (tc === pc) continue;
              const sc = D.overlayGet(newState.heap, k);
              if (tc === sc) continue;
              if (!pc || !sc) {
                const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
                if (merged !== sc) {
                  if (!heapUpdates) heapUpdates = new Map();
                  heapUpdates.set(k, merged);
                }
                continue;
              }
              if (!tc.fields) continue;
              let nf = null;
              for (const f in tc.fields) {
                const tv = tc.fields[f];
                const sv = sc.fields ? sc.fields[f] : undefined;
                if (tv === sv) continue;
                const pv = pc.fields ? pc.fields[f] : undefined;
                if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
                const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
                if (jv !== sv) {
                  if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
                  nf[f] = jv;
                }
              }
              if (nf) {
                const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
                if (!heapUpdates) heapUpdates = new Map();
                heapUpdates.set(k, updated);
              }
            }
            if (heapUpdates) {
              newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
            }
          }
          if (hitThrownFieldPatch && hitThrownFieldPatch.size > 0) {
            let fUpdates = null;
            for (const [fk, delta] of hitThrownFieldPatch) {
              const sc = D.overlayGet(newState.heap, fk);
              const applied = D.applyThrownFieldDeltaPatch(sc, delta, ctx.typeDB);
              if (applied && applied.cell !== sc) {
                if (!fUpdates) fUpdates = new Map();
                fUpdates.set(fk, applied.cell);
              }
            }
            if (fUpdates) {
              newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, fUpdates));
            }
          }
          newState = D.addPendingThrown(newState, hitThrownValue);
        } else if (ctorCacheHit.mayThrow) {
          newState = markMayThrow(newState);
        }
        continue;
      }

      const ctorReadLog = (ctorCacheAllowed || parentReadLog !== undefined) ? D.createReadLog() : null;
      const ctorSlotReadLog = (ctorCacheAllowed || parentSlotReadLog) ? new Set() : null;
      if (ctorReadLog) {
        calleeInit = D.withHeap(calleeInit, D.overlayWithReadLog(rawPreCtorHeap, ctorReadLog));
      }
      const savedFrame = pushFrameEnv(ctx, {
        activeForInKey: null,
        thisValue: curThisRef,
        newTarget: curNewTarget || D.concrete(undefined, undefined, loc),
        liveSlots: mergedLiveSlots,
        slotReadLog: ctorSlotReadLog,
        effectiveArgs: curEffectiveArgs,
        argsIds: null,
        sameValRegPairs: null,
        unaliasedObjIds: null,
      });
      const flowsBefore = ctx.epochs.flowEmit || 0;
      const cbsBefore = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const pathObsBefore = ctx.epochs.pathObs || 0;
      const siteAllocBefore = ctx.epochs.siteAlloc || 0;
      const promiseBoxesBeforeWalk = ctx.events.promiseResolveBoxes ? ctx.events.promiseResolveBoxes.size : 0;
      const promiseEpBeforeWalk = (ctx.epochs && ctx.epochs.promise) || 0;
      let calleeResult;
      let ctorUnaliasedObjIds = null;
      try {
        const analyse = getAnalyseFunction(ctx);
        const rawCtorRes = analyse(ctx.module, fn, calleeInit, ctx, { allowSync: true });
        calleeResult = (rawCtorRes && typeof rawCtorRes.then === 'function')
          ? await rawCtorRes
          : rawCtorRes;
      } finally {
        const usedUnaliased = ctx.frame.unaliasedObjIds;
        ctorUnaliasedObjIds = (usedUnaliased && usedUnaliased.size > 0) ? Array.from(usedUnaliased) : null;
        popFrameEnv(ctx, savedFrame);
        if (ctorUnaliasedObjIds && ctorUnaliasedObjIds.length > 0) {
          if (!ctx.frame.unaliasedObjIds) ctx.frame.unaliasedObjIds = new Set();
          for (let ui = 0; ui < ctorUnaliasedObjIds.length; ui++) {
            ctx.frame.unaliasedObjIds.add(ctorUnaliasedObjIds[ui]);
          }
        }
      }
      if ((calleeResult && calleeResult.sliced) || ctx.step.instrSliced) {
        ctx.step.instrSliced = true;
        return { kind: 'sliced', state };
      }
      if (ctorReadLog && parentReadLog !== undefined) {
        if (ctorReadLog._fullScan) {
          parentReadLog._fullScan = true;
        } else {
          for (const rk of ctorReadLog) {
            parentReadLog.add(rk);
            if (!parentReadLog._full) continue;
            if (!ctorReadLog._full || ctorReadLog._full.has(rk)) {
              parentReadLog._full.add(rk);
            } else if (!parentReadLog._full.has(rk)) {
              const srcFields = ctorReadLog._fields ? ctorReadLog._fields.get(rk) : null;
              if (srcFields) {
                let dstFields = parentReadLog._fields.get(rk);
                if (!dstFields) {
                  dstFields = new Set();
                  parentReadLog._fields.set(rk, dstFields);
                }
                for (const fnm of srcFields) dstFields.add(fnm);
              } else {
                // Struct-only read in ctor: ensure parent tracks struct-only read (empty field set).
                if (!parentReadLog._fields.has(rk)) parentReadLog._fields.set(rk, new Set());
              }
            }
            const am = ctorReadLog._auxMeta ? ctorReadLog._auxMeta.get(rk) : 0;
            if (am && parentReadLog._auxMeta) {
              const prev = parentReadLog._auxMeta.get(rk) || 0;
              if ((prev | am) !== prev) parentReadLog._auxMeta.set(rk, prev | am);
            }
          }
        }
      }
      if (ctorSlotReadLog && parentSlotReadLog && ctorSlotReadLog.size > 0) {
        for (const sk of ctorSlotReadLog) parentSlotReadLog.add(sk);
      }
      let rawExitHeap = (calleeResult && calleeResult.exitState)
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      let rawThrownHeap = (calleeResult && calleeResult.thrownHeap)
        ? D.overlayWithoutReadLog(calleeResult.thrownHeap)
        : null;
      let ctorRet = (calleeResult && calleeResult.exitState)
        ? computeCtorReturn(fn, calleeResult.exitState)
        : null;
      const flowsAfter = ctx.epochs.flowEmit || 0;
      const cbsAfter = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const postEp = snapshotEpochs(ctx);
      const allocFreeWalk = (ctx.epochs.siteAlloc || 0) === siteAllocBefore;
      const promiseCleanWalk =
        (ctx.events.promiseResolveBoxes ? ctx.events.promiseResolveBoxes.size : 0) === promiseBoxesBeforeWalk &&
        ((ctx.epochs && ctx.epochs.promise) || 0) === promiseEpBeforeWalk;

      const writtenHeapKeysForStore = rawExitHeap ? Array.from(D.overlaysDelta(rawPreCtorHeap, rawExitHeap).keys) : [];
      const thrownHeapKeysForStore = (rawThrownHeap && rawThrownHeap !== rawPreCtorHeap)
        ? Array.from(D.overlaysDelta(rawPreCtorHeap, rawThrownHeap).keys)
        : [];

      const canStoreSummary = !!(
        ctorCacheAllowed && calleeResult && calleeResult.exitState &&
        !calleeResult.partial && !calleeResult.sliced && !(ctx.budget && ctx.budget.exceeded) &&
        flowsAfter === flowsBefore && cbsAfter === cbsBefore &&
        ctorReadLog && !ctorReadLog._fullScan &&
        epochCacheTag(postEp, inputsHaveRefProps, true) === epochKey
      );
      if (canStoreSummary) {
        let shapeSplitCells = null;
        if ((!ctorRet || (ctorRet.nonPrimRet && ctorRet.nonPrimRet.kind === D.V.OBJECT && ctorRet.nonPrimRet.objId === workObjId)) &&
            calleeResult.exitVariants && calleeResult.exitVariants.length > 1) {
          const shapeGroups = new Map();
          let allHaveCell = true;
          for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
            const vs = calleeResult.exitVariants[vi];
            const c = vs && vs.heap ? D.overlayGetRaw(vs.heap, workObjId) : null;
            if (!c || !c.fields) { allHaveCell = false; break; }
            const ownKeys = Object.keys(c.fields).sort().join('\0');
            const maKeys = c.maybeAbsentFields && c.maybeAbsentFields.size > 0
              ? Array.from(c.maybeAbsentFields).sort().join('\0')
              : '';
            const sig = ownKeys + '\x01' + maKeys;
            const prev = shapeGroups.get(sig);
            shapeGroups.set(sig, prev ? D.joinObject(prev, c, null, null, { typeDB: ctx.typeDB }) : c);
          }
          if (allHaveCell && shapeGroups.size > 1) {
            const sortedGroups = Array.from(shapeGroups.entries()).sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
            shapeSplitCells = sortedGroups.map(e => e[1]);
          }
        }
        let readCellHasRefProps = false;
        let slotReadSnap = null;
        if (ctorSlotReadLog && ctorSlotReadLog.size > 0) {
          slotReadSnap = new Array(ctorSlotReadLog.size * 2);
          let ssi = 0;
          for (const sk of ctorSlotReadLog) {
            const sv = readLiveSlotFrame(mergedLiveSlots, sk);
            if (!inputsHaveRefProps && ctx.gens.hasRefinements && sv && valHasRefinedPropsCtor(sv, preEp.mutCount)) {
              readCellHasRefProps = true;
            }
            slotReadSnap[ssi++] = sk;
            slotReadSnap[ssi++] = sv;
          }
        }
        const fpKeys = new Set(ctorReadLog);
        let writtenPatch = null;
        let writtenFieldPatch = null;
        let deletedKeys = null;
        if (writtenHeapKeysForStore.length > 0) {
          writtenPatch = new Map();
          for (let wi = 0; wi < writtenHeapKeysForStore.length; wi++) {
            const wk = writtenHeapKeysForStore[wi];
            fpKeys.add(wk);
            const nv = D.overlayGetRaw(rawExitHeap, wk);
            if (nv === undefined) {
              if (!deletedKeys) deletedKeys = [];
              deletedKeys.push(wk);
            } else {
              writtenPatch.set(wk, nv);
            }
          }
        }
        let thrownPatch = null;
        let thrownFieldPatch = null;
        if (thrownHeapKeysForStore.length > 0) {
          thrownPatch = new Map();
          for (let ti = 0; ti < thrownHeapKeysForStore.length; ti++) {
            const tk = thrownHeapKeysForStore[ti];
            fpKeys.add(tk);
            const tv = D.overlayGetRaw(rawThrownHeap, tk);
            if (tv !== undefined) thrownPatch.set(tk, tv);
          }
        }

        const rlFull = ctorReadLog._full;
        const rlFields = ctorReadLog._fields;
        const rlAux = ctorReadLog._auxMeta;
        const fullSnapArr = [];
        const fullSnapMasks = [];
        let anyNonAllFullMask = false;
        const fieldSnapArr = [];
        for (const rk of fpKeys) {
          const rc = D.overlayGetRaw(rawPreCtorHeap, rk);
          let useFieldGranular = false;
          let fieldNames = null;
          let wDelta = null;
          let tDelta = null;
          if (rlFull && rlFields && !rlFull.has(rk) && rc &&
              (rc.kind === 'Object' || rc.kind === 'object' || rc.kind === 'Array' ||
               rc.kind === 'Function' || rc.kind === 'Env' || rc.kind === 'Class' ||
               rc.kind === 'Arguments' || rc.kind === 'RegExp') &&
              !(deletedKeys && deletedKeys.indexOf(rk) !== -1)) {
            const rFields = rlFields.get(rk);
            const hasWrite = !!((writtenPatch && writtenPatch.has(rk)) || (thrownPatch && thrownPatch.has(rk)));
            let ok = !!(rFields || hasWrite);
            if (ok && writtenPatch && writtenPatch.has(rk)) {
              wDelta = D.buildCellFieldDeltaPatch(rc, writtenPatch.get(rk));
              if (!wDelta) ok = false;
            }
            if (ok && thrownPatch && thrownPatch.has(rk)) {
              tDelta = D.buildCellFieldDeltaPatch(rc, thrownPatch.get(rk));
              if (!tDelta) ok = false;
            }
            if (ok) {
              const fSet = rFields ? new Set(rFields) : new Set();
              if (wDelta) for (let di = 0; di < wDelta.keys.length; di++) fSet.add(wDelta.keys[di]);
              if (tDelta) for (let di = 0; di < tDelta.keys.length; di++) fSet.add(tDelta.keys[di]);
              fieldNames = Array.from(fSet);
              if (fieldNames.length > 1) fieldNames.sort();
              useFieldGranular = true;
            }
          }
          const auxMask = (rlAux && rlAux.get(rk)) || 0;
          if (useFieldGranular) {
            if (!inputsHaveRefProps && ctx.gens.hasRefinements && rc && rc.fields) {
              for (let fi = 0; fi < fieldNames.length; fi++) {
                const fv = rc.fields[fieldNames[fi]];
                if (fv && valHasRefinedPropsCtor(fv, preEp.mutCount)) {
                  readCellHasRefProps = true;
                  break;
                }
              }
            }
            fieldSnapArr.push(rk, rc, Object.freeze(fieldNames), auxMask);
            if (wDelta) {
              writtenPatch.delete(rk);
              if (wDelta.entries.length > 0) {
                if (!writtenFieldPatch) writtenFieldPatch = new Map();
                writtenFieldPatch.set(rk, wDelta);
              }
            }
            if (tDelta) {
              thrownPatch.delete(rk);
              if (tDelta.entries.length > 0) {
                if (!thrownFieldPatch) thrownFieldPatch = new Map();
                thrownFieldPatch.set(rk, tDelta);
              }
            }
          } else {
            if (!inputsHaveRefProps && ctx.gens.hasRefinements && rc && rc.fields) {
              for (const fk in rc.fields) {
                if (valHasRefinedPropsCtor(rc.fields[fk], preEp.mutCount)) {
                  readCellHasRefProps = true;
                  break;
                }
              }
            }
            fullSnapArr.push(rk, rc);
            fullSnapMasks.push(auxMask);
            if (auxMask !== D.AUX_META_ALL) anyNonAllFullMask = true;
          }
        }
        if (writtenPatch && writtenPatch.size === 0) writtenPatch = null;
        if (thrownPatch && thrownPatch.size === 0) thrownPatch = null;

        // Attempt fresh-`this` alpha canonicalization (`workObjId` -> `$CTOR_THIS$`).
        let storeAsCanon = !!(
          canCanonThis &&
          promiseCleanWalk &&
          !(ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(workObjId)) &&
          !(ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(workObjId)) &&
          !(ctorUnaliasedObjIds && ctorUnaliasedObjIds.indexOf(workObjId) !== -1)
        );
        let cWrittenKeys = writtenHeapKeysForStore.length > 0 ? writtenHeapKeysForStore : null;
        let cDeletedKeys = deletedKeys;
        let cWrittenPatch = writtenPatch;
        let cWrittenFieldPatch = writtenFieldPatch;
        let cThrownPatch = thrownPatch;
        let cThrownFieldPatch = thrownFieldPatch;
        let cReadSnap = fullSnapArr;
        let cFieldReadSnap = fieldSnapArr.length > 0 ? fieldSnapArr : null;
        let cCtorRet = ctorRet;
        let cThrownVal = calleeResult.thrownValue || null;
        let cShapeSplitCells = shapeSplitCells;

        if (storeAsCanon) {
          const mWP = remapObjIdInPatchMap(writtenPatch, workObjId, CTOR_THIS_CANON);
          const mWFP = remapObjIdInFieldPatchMap(writtenFieldPatch, workObjId, CTOR_THIS_CANON);
          const mTP = remapObjIdInPatchMap(thrownPatch, workObjId, CTOR_THIS_CANON);
          const mTFP = remapObjIdInFieldPatchMap(thrownFieldPatch, workObjId, CTOR_THIS_CANON);
          const mRet = (ctorRet && ctorRet.nonPrimRet)
            ? remapObjIdInVal(ctorRet.nonPrimRet, workObjId, CTOR_THIS_CANON)
            : null;
          const mThr = cThrownVal
            ? remapObjIdInVal(cThrownVal, workObjId, CTOR_THIS_CANON)
            : null;
          let snapOk = mWP !== UNMAPPABLE && mWFP !== UNMAPPABLE &&
            mTP !== UNMAPPABLE && mTFP !== UNMAPPABLE &&
            mRet !== UNMAPPABLE && mThr !== UNMAPPABLE;
          let mReadSnap = null;
          if (snapOk && fullSnapArr.length > 0) {
            mReadSnap = fullSnapArr.slice();
            for (let si = 0; si < mReadSnap.length; si += 2) {
              if (mReadSnap[si] === workObjId) mReadSnap[si] = CTOR_THIS_CANON;
              const mc = remapObjIdInCell(mReadSnap[si + 1], workObjId, CTOR_THIS_CANON);
              if (mc === UNMAPPABLE) { snapOk = false; break; }
              mReadSnap[si + 1] = mc;
            }
          }
          let mFieldSnap = null;
          if (snapOk && fieldSnapArr.length > 0) {
            mFieldSnap = fieldSnapArr.slice();
            for (let fi = 0; fi < mFieldSnap.length; fi += 4) {
              if (mFieldSnap[fi] === workObjId) mFieldSnap[fi] = CTOR_THIS_CANON;
              const mc = remapObjIdInCell(mFieldSnap[fi + 1], workObjId, CTOR_THIS_CANON);
              if (mc === UNMAPPABLE) { snapOk = false; break; }
              mFieldSnap[fi + 1] = mc;
            }
          }
          let mShapeSplitCells = null;
          if (snapOk && shapeSplitCells) {
            mShapeSplitCells = new Array(shapeSplitCells.length);
            for (let si = 0; si < shapeSplitCells.length; si++) {
              const mc = remapObjIdInCell(shapeSplitCells[si], workObjId, CTOR_THIS_CANON);
              if (mc === UNMAPPABLE) { snapOk = false; break; }
              mShapeSplitCells[si] = mc;
            }
          }
          if (snapOk) {
            cWrittenKeys = remapObjIdInKeyList(cWrittenKeys, workObjId, CTOR_THIS_CANON);
            cDeletedKeys = remapObjIdInKeyList(cDeletedKeys, workObjId, CTOR_THIS_CANON);
            cWrittenPatch = mWP;
            cWrittenFieldPatch = mWFP;
            cThrownPatch = mTP;
            cThrownFieldPatch = mTFP;
            cReadSnap = mReadSnap || fullSnapArr;
            cFieldReadSnap = mFieldSnap;
            cCtorRet = ctorRet ? { nonPrimRet: mRet, hasPrimRet: ctorRet.hasPrimRet } : null;
            cThrownVal = mThr;
            cShapeSplitCells = mShapeSplitCells;
          } else {
            storeAsCanon = false;
          }
        }

        const ctorHasThrown = !!(cThrownVal && cThrownVal.kind !== D.V.BOTTOM);
        const pathInvariant = (ctx.epochs.pathObs || 0) === pathObsBefore && !ctorHasThrown;
        const ce = {
          writtenHeapKeys: cWrittenKeys,
          writtenPatch: cWrittenPatch,
          writtenFieldPatch: cWrittenFieldPatch,
          deletedKeys: cDeletedKeys,
          thrownPatch: cThrownPatch,
          thrownFieldPatch: cThrownFieldPatch,
          readSnap: cReadSnap,
          readSnapAuxMasks: anyNonAllFullMask ? fullSnapMasks : null,
          fieldReadSnap: cFieldReadSnap,
          slotReadSnap,
          unaliasedObjIds: ctorUnaliasedObjIds,
          requiredMutCount: readCellHasRefProps ? preEp.mutCount : null,
          mutatedRefinements: (postEp.mutCount === preEp.mutCount)
            ? false
            : ((postEp.mutCount - preEp.mutCount) === (postEp.objMutBumps - preEp.objMutBumps) ? 'obj' : true),
          _hotIdx: 0,
          ctorReturn: cCtorRet,
          shapeSplitCells: cShapeSplitCells,
          thrownValue: cThrownVal,
          alwaysThrows: !!calleeResult.alwaysThrows,
          mayThrow: !!calleeResult.mayThrow,
        };
        if (!fn._ctorSummaryCache) fn._ctorSummaryCache = new Map();
        const storeKey = storeAsCanon
          ? (allocFreeWalk
              ? (pathInvariant ? ctorCanonAnyPBaseKey : ctorCanonBaseKey)
              : (pathInvariant ? ctorCanonAnyPSiteKey : ctorCanonSiteKey))
          : (pathInvariant ? ctorFpAnyPKey : ctorFpKey);
        let bucket = fn._ctorSummaryCache.get(storeKey);
        if (!bucket) {
          bucket = { byFirst: null, byFirstAux: null, byFirstField: null, empty: null };
          fn._ctorSummaryCache.set(storeKey, bucket);
        }
        if (cReadSnap.length >= 2) {
          const firstId = cReadSnap[0];
          const firstMask = ce.readSnapAuxMasks ? ce.readSnapAuxMasks[0] : D.AUX_META_ALL;
          const firstFp = D.cellCacheFingerprint(cReadSnap[1], firstMask);
          if (firstMask === D.AUX_META_ALL) {
            if (!bucket.byFirst) bucket.byFirst = new Map();
            let fpMap = bucket.byFirst.get(firstId);
            if (!fpMap) { fpMap = new Map(); bucket.byFirst.set(firstId, fpMap); }
            let list = fpMap.get(firstFp);
            if (!list) { list = []; fpMap.set(firstFp, list); }
            list.push(ce);
          } else {
            if (!bucket.byFirstAux) bucket.byFirstAux = new Map();
            const auxKey = firstId + '\0' + firstMask;
            let aSlot = bucket.byFirstAux.get(auxKey);
            if (!aSlot) {
              aSlot = { firstId, auxMetaMask: firstMask, fpMap: new Map() };
              bucket.byFirstAux.set(auxKey, aSlot);
            }
            let list = aSlot.fpMap.get(firstFp);
            if (!list) { list = []; aSlot.fpMap.set(firstFp, list); }
            list.push(ce);
          }
        } else if (cFieldReadSnap && cFieldReadSnap.length >= 4) {
          const firstId = cFieldReadSnap[0];
          const firstCell = cFieldReadSnap[1];
          const firstFields = cFieldReadSnap[2];
          const firstMask = cFieldReadSnap[3];
          const firstFp = D.cellFieldsCacheFingerprint(firstCell, firstFields, firstMask);
          if (!bucket.byFirstField) bucket.byFirstField = new Map();
          const fKey = firstId + '\0' + firstMask + '\0' + firstFields.join('\x01');
          let fSlot = bucket.byFirstField.get(fKey);
          if (!fSlot) {
            fSlot = { firstId, fieldNames: firstFields, auxMetaMask: firstMask, fpMap: new Map() };
            bucket.byFirstField.set(fKey, fSlot);
          }
          let list = fSlot.fpMap.get(firstFp);
          if (!list) { list = []; fSlot.fpMap.set(firstFp, list); }
          list.push(ce);
        } else {
          if (!bucket.empty) bucket.empty = [];
          bucket.empty.push(ce);
        }
        if (ctx && ctx.profiler && curKeyParts) {
          profilerRecordSummaryStore(ctx.profiler, fn, curKeyParts);
        }
      } else if (ctx && ctx.profiler) {
        const skipReason = !ctorCacheAllowed ? 'ineligible'
          : !(calleeResult && calleeResult.exitState) ? 'noExitState'
          : (calleeResult.partial || calleeResult.sliced) ? 'partial'
          : (ctx.budget && ctx.budget.exceeded) ? 'budgetExceeded'
          : flowsAfter !== flowsBefore ? 'flowsEmitted'
          : cbsAfter !== cbsBefore ? 'callbacks'
          : (ctorReadLog && ctorReadLog._fullScan) ? 'fullScan'
          : 'epochChanged';
        profilerRecordSummaryStoreSkip(ctx.profiler, fn, skipReason);
      }

      // Back-remap canonicalized `$v*` valIds to caller's original valIds on
      // cache miss before committing exit/thrown heaps and return values.
      let exitStateForCaller = calleeResult ? calleeResult.exitState : null;
      let exitVariantsForCaller = (calleeResult && calleeResult.exitVariants) || null;
      let thrownValForCaller = (calleeResult && calleeResult.thrownValue) || null;
      if (canonBackMap) {
        const remapMissHeap = (h, deltaKeys) => {
          if (!h) return h;
          let keysToRemap = entryValIdCellKeys && entryValIdCellKeys.length > 0
            ? new Set(entryValIdCellKeys)
            : null;
          if (deltaKeys && deltaKeys.length > 0) {
            if (!keysToRemap) keysToRemap = deltaKeys;
            else { for (let i = 0; i < deltaKeys.length; i++) keysToRemap.add(deltaKeys[i]); }
          }
          return keysToRemap ? remapValIdInHeapKeys(h, keysToRemap, canonBackMap, null) : h;
        };
        if (rawExitHeap) rawExitHeap = remapMissHeap(rawExitHeap, writtenHeapKeysForStore);
        if (rawThrownHeap) rawThrownHeap = remapMissHeap(rawThrownHeap, thrownHeapKeysForStore);
        if (ctorRet && ctorRet.nonPrimRet) {
          const nr = remapValIdInVal(ctorRet.nonPrimRet, canonBackMap, null);
          if (nr !== ctorRet.nonPrimRet) ctorRet = { nonPrimRet: nr, hasPrimRet: ctorRet.hasPrimRet };
        }
        if (thrownValForCaller) {
          thrownValForCaller = remapValIdInVal(thrownValForCaller, canonBackMap, null);
        }
        if (exitStateForCaller && rawExitHeap && exitStateForCaller.heap !== rawExitHeap) {
          exitStateForCaller = D.withHeap(exitStateForCaller, rawExitHeap);
        }
        if (Array.isArray(exitVariantsForCaller) && exitVariantsForCaller.length > 0) {
          let nextEvs = null;
          for (let vi = 0; vi < exitVariantsForCaller.length; vi++) {
            const ev = exitVariantsForCaller[vi];
            if (!ev || !ev.heap) continue;
            const evRaw = D.overlayWithoutReadLog(ev.heap);
            const evRemapped = remapValIdInHeapKeys(evRaw, [workObjId], canonBackMap, null);
            if (evRemapped !== evRaw) {
              if (!nextEvs) nextEvs = exitVariantsForCaller.slice();
              nextEvs[vi] = D.withHeap(ev, evRemapped);
            }
          }
          if (nextEvs) exitVariantsForCaller = nextEvs;
        }
      }

      const preCtorHeap = origRawPreCtorHeap;
      if (rawExitHeap) {
        const nextHeap = parentReadLog !== undefined
          ? D.overlayWithReadLog(rawExitHeap, parentReadLog)
          : rawExitHeap;
        newState = D.withHeap(newState, nextHeap);
        lastExitState = exitStateForCaller;
        lastExitVariants = exitVariantsForCaller;
        lastShapeSplitCells = null;
        lastFn = fn;
        lastCachedReturn = ctorRet;
      }
      if (thrownValForCaller && thrownValForCaller.kind !== D.V.BOTTOM) {
        anyThrownVal = anyThrownVal ? D.join(anyThrownVal, thrownValForCaller) : thrownValForCaller;
        markEscapedArgsValue(ctx, thrownValForCaller, true);
        if (calleeResult.alwaysThrows) {
          if (rawThrownHeap) {
            const nextTh = parentReadLog !== undefined
              ? D.overlayWithReadLog(rawThrownHeap, parentReadLog)
              : rawThrownHeap;
            newState = D.withHeap(newState, nextTh);
          }
          newState = finalizeFreshInitOnThrow(newState, thrownValForCaller);
          newState = markDefiniteThrow(ctx, newState, thrownValForCaller, loc);
          return { kind: 'throw', state: newState };
        }
        if (rawThrownHeap && rawThrownHeap !== newState.heap) {
          const tDelta = D.overlaysDelta(rawThrownHeap, preCtorHeap);
          let heapUpdates = null;
          for (const k of tDelta.keys) {
            const tc = D.overlayGet(rawThrownHeap, k);
            if (!tc) continue;
            const pc = D.overlayGet(preCtorHeap, k);
            if (tc === pc) continue;
            const sc = D.overlayGet(newState.heap, k);
            if (tc === sc) continue;
            if (!pc || !sc) {
              const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
              if (merged !== sc) {
                if (!heapUpdates) heapUpdates = new Map();
                heapUpdates.set(k, merged);
              }
              continue;
            }
            if (!tc.fields) continue;
            let nf = null;
            for (const f in tc.fields) {
              const tv = tc.fields[f];
              const sv = sc.fields ? sc.fields[f] : undefined;
              if (tv === sv) continue;
              const pv = pc.fields ? pc.fields[f] : undefined;
              if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
              const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
              if (jv !== sv) {
                if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
                nf[f] = jv;
              }
            }
            if (nf) {
              const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
              if (!heapUpdates) heapUpdates = new Map();
              heapUpdates.set(k, updated);
            }
          }
          if (heapUpdates) {
            newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
          }
        }
        newState = D.addPendingThrown(newState, thrownValForCaller);
      } else if (calleeResult && calleeResult.mayThrow) {
        newState = markMayThrow(newState);
      }
    }

    const effCtorReturn = lastCachedReturn || computeCtorReturn(lastFn, lastExitState);
    return {
      kind: 'ok',
      state: newState,
      lastExitState,
      lastExitVariants,
      lastShapeSplitCells,
      effCtorReturn,
      anyThrownVal,
    };
  }

  return { executeCtorChain };
}

module.exports = Object.freeze({ createCtorChain });
