// transfer/interproc/summary-store.js — builds and stores state-correlated
// k-CFA call summaries (exact, alpha-canonical, structural, pure, and
// fingerprint-keyed) after a cache-miss callee walk.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const GEN = require('../../generations.js');
const { snapshotEpochs, epochCacheTag } = require('../effects.js');
const { siteContextSuffix } = require('../primitives.js');
const { profilerRecordSummaryStore, profilerRecordSummaryStoreSkip } = require('../../pipeline/context.js');
const {
  stackAllocMask,
  buildAncFrameSigsMap,
  isValidParamNarrowing,
  paramSplitFp,
  paramCallabilityTag,
} = require('./recursion-helpers.js');

const {
  renameValFormulas,
  renamePatchFormulas,
  renameFieldPatchFormulas,
} = require('./alpha-canon.js');

function putMapSlot(map, k, entry, appendList) {
  const prev = map.get(k);
  if (!appendList && !Array.isArray(prev)) { map.set(k, entry); return; }
  const preferFront = !!(entry && entry.hoistedRecency && entry.hoistedRecency.length > 0);
  if (Array.isArray(prev)) {
    if (preferFront) prev.unshift(entry);
    else prev.push(entry);
  } else if (prev) {
    map.set(k, preferFront ? [entry, prev] : [prev, entry]);
  } else {
    map.set(k, [entry]);
  }
}

function putFpBucket(map, fpKey, entry, snap) {
  let bucket = map.get(fpKey);
  if (!bucket) {
    bucket = { byFirst: null, byFirstField: null, empty: null };
    map.set(fpKey, bucket);
  }
  const preferFront = !!(entry && entry.hoistedRecency && entry.hoistedRecency.length > 0);
  if (snap.length >= 2) {
    if (!bucket.byFirst) bucket.byFirst = new Map();
    const firstId = snap[0];
    let fpMap = bucket.byFirst.get(firstId);
    if (!fpMap) {
      fpMap = new Map();
      bucket.byFirst.set(firstId, fpMap);
    }
    const firstFp = D.cellCacheFingerprint(snap[1]);
    let list = fpMap.get(firstFp);
    if (!list) {
      list = [];
      fpMap.set(firstFp, list);
    }
    if (preferFront) list.unshift(entry);
    else list.push(entry);
  } else if (entry.fieldReadSnap && entry.fieldReadSnap.length >= 3) {
    if (!bucket.byFirstField) bucket.byFirstField = new Map();
    const firstId = entry.fieldReadSnap[0];
    const firstCell = entry.fieldReadSnap[1];
    const firstFields = entry.fieldReadSnap[2];
    const slotKey = firstId + '\0' + firstFields.join('\x1f');
    let fSlot = bucket.byFirstField.get(slotKey);
    if (!fSlot) {
      fSlot = { firstId, fieldNames: firstFields, fpMap: new Map() };
      bucket.byFirstField.set(slotKey, fSlot);
    }
    const firstFp = D.cellFieldsCacheFingerprint(firstCell, firstFields);
    let list = fSlot.fpMap.get(firstFp);
    if (!list) {
      list = [];
      fSlot.fpMap.set(firstFp, list);
    }
    if (preferFront) list.unshift(entry);
    else list.push(entry);
  } else {
    if (!bucket.empty) bucket.empty = [];
    if (preferFront) bucket.empty.unshift(entry);
    else bucket.empty.push(entry);
  }
}

function collectLabelsInValAndHeap(roots, heap, outSet) {
  const seenVals = new Set();
  const seenCells = new Set();
  const stack = [];
  const pushV = (v) => {
    if (v && typeof v === 'object' && v.kind !== D.V.BOTTOM && !seenVals.has(v)) {
      seenVals.add(v);
      stack.push(v);
    }
  };
  for (let i = 0; i < roots.length; i++) pushV(roots[i]);
  while (stack.length > 0) {
    const v = stack.pop();
    if (v.labels && v.labels.size > 0) {
      for (const l of v.labels) outSet.add(l);
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) pushV(v.variants[i]);
    } else if (v.kind === D.V.OBJECT && v.objId && heap && !seenCells.has(v.objId)) {
      seenCells.add(v.objId);
      const c = D.overlayGetRaw(heap, v.objId);
      if (c) D.forEachCellValue(c, pushV);
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let i = 0; i < v.captures.length; i++) {
        const cap = v.captures[i];
        if (cap && cap.value) pushV(cap.value);
      }
    }
    if (v.resolutionValue) pushV(v.resolutionValue);
    if (v.rejectionValue) pushV(v.rejectionValue);
  }
}

function collectLabelsInRecSummary(sum, outSet) {
  if (!sum) return;
  const roots = [];
  if (sum.ret) roots.push(sum.ret);
  if (sum.argWrites) {
    for (const [, v] of sum.argWrites) if (v) roots.push(v);
  }
  if (sum.cells) {
    for (const [, c] of sum.cells) {
      if (c) D.forEachCellValue(c, (v) => { if (v) roots.push(v); });
    }
  }
  collectLabelsInValAndHeap(roots, null, outSet);
}

// Promote converged `siteFreeEntry` passCache entries from a cleanly converged
// recursion fixpoint head `rf` into their callee's persistent `_summaryCache`.
// Soundness: every promoted entry depended exclusively on `rf` (zero cutoffs on
// outer ancestors), recorded its output observation into `rf.obs`/`rf.sccObs`
// during the converged final pass (so `jointConverged` proves its output is
// subsumed by `rf`'s post-fixpoint summary), and carries zero taint labels
// absent from its own entry inputs.
function promoteConvergedPassCache(rf) {
  if (!rf || !Array.isArray(rf.promotableEntries) || rf.promotableEntries.length === 0) return;
  const sumLabels = new Set();
  collectLabelsInRecSummary(rf.summary, sumLabels);
  if (rf.sccSummaries) {
    for (const [, s] of rf.sccSummaries) collectLabelsInRecSummary(s, sumLabels);
  }
  for (let i = 0; i < rf.promotableEntries.length; i++) {
    const p = rf.promotableEntries[i];
    if (!p || !p.calleeFn || !p.calleeFn._summaryCache || !Array.isArray(p.writes) || p.writes.length === 0) continue;
    if (sumLabels.size > 0) {
      const entryLabels = new Set();
      collectLabelsInValAndHeap(p.entryRoots, p.rawPreCallHeap, entryLabels);
      let labelInflated = false;
      for (const l of sumLabels) {
        if (!entryLabels.has(l)) { labelInflated = true; break; }
      }
      if (labelInflated) continue;
    }
    const clones = new Map();
    const getPromoted = (orig) => {
      let c = clones.get(orig);
      if (!c) {
        c = Object.assign({}, orig);
        delete c.passMeta;
        clones.set(orig, c);
      }
      return c;
    };
    const targetMap = p.calleeFn._summaryCache;
    for (let wi = 0; wi < p.writes.length; wi++) {
      const w = p.writes[wi];
      const promoted = getPromoted(w.entry);
      if (w.kind === 'map') {
        putMapSlot(targetMap, w.key, promoted, w.appendList);
      } else if (w.kind === 'fp') {
        putFpBucket(targetMap, w.key, promoted, w.snap);
      }
    }
  }
  rf.promotableEntries = null;
}

function storeCallSummary(args) {
  const {
    isEmptyOverlayOver, readLiveSlotFrame, activeForInKey, ancestorCutoffsClean, baseCacheKey, baseEpochKey, buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, cacheAllowed, cacheArgsFp, cachedExitDynIdx, calleeBranchSyms, calleeCalledFns, calleeDeadGcObjIds, calleeFn, calleeHitEntryDynIdx, calleeHoistedRecency, calleeInit, calleeReadLog, calleeResult, calleeRootHeapUsedFns, calleeShrunkArrLength, calleeSlotReadLog, calleeStackAllocObjIds, calleeThisDynKey, callerPath, callerThisArgReg, callerThisDynKey, canParamMask, cbsAfter, cbsBefore, closureCaptures, ctx, deferredOwnRecFixpoint, dynIdxBypassCache, eff, effectiveArgs, epochKey, exactNoOpFlowReplay, exitDynBlocksCache, extraArgsTag, flowsAfter, flowsBefore, fpAnyPBaseKey, fpAnyPSiteKey, fpBaseKey, fpSiteKey, freshEnvSnapshot, freshExitPath, freshHasThrown, freshParamAddedSan, freshParamTruth, freshThrownPath, getAlphaCanon, getDeltaKeys, getFlowInputKey, getStructCanon, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, loc, mergedLiveSlots, noThisSafe, paramToCallerDyn, passCacheHasCutoff, passCacheHitList, passCacheStoreRf, pathKey, pathObsBefore, pathPrunedBefore, preEp, projectPathKeyForSyms, pureAnyPathKey, pureCacheKey, rawExitHeap, rawPreCallHeap, rawThrownHeap, rebindDynIdx, recFpParts, recordedIntoHeadRf, sideEffBefore, sinkObsBefore, siteCacheKey, splitChangedParamIndices, splitDiscPropPairs, state, staticUsedParams, thisObjIdForDyn, thisValue, valHasRefinedProps, valueHasHeapHandle
  } = args;
  const deltaKeysFor = getDeltaKeys || ((h) => (h && h !== rawPreCallHeap ? D.overlaysDelta(rawPreCallHeap, h).keys : null));
  if (cacheAllowed && (ancestorCutoffsClean || passCacheStoreRf) && !dynIdxBypassCache && !calleeHitEntryDynIdx && !exitDynBlocksCache && calleeResult && calleeResult.exitState && !calleeResult.partial && !calleeResult.sliced && !(ctx.budget && ctx.budget.exceeded) && (flowsAfter === flowsBefore || exactNoOpFlowReplay)) {
    const exitDeltaKeySet = isEmptyOverlayOver(rawExitHeap, rawPreCallHeap) ? null : deltaKeysFor(rawExitHeap);
    const rawExitHeapClean = !exitDeltaKeySet || exitDeltaKeySet.size === 0;
    const thrownDeltaKeySet = (!rawThrownHeap || isEmptyOverlayOver(rawThrownHeap, rawPreCallHeap)) ? null : deltaKeysFor(rawThrownHeap);
    const thrownClean = !thrownDeltaKeySet || thrownDeltaKeySet.size === 0;
    // Cross-call-site caching is alias-safe whenever the callee does not
    // return an ObjectRef, Closure, DOM cell, or Promise resolution/rejection
    // payload referencing call-site-scoped state (factory functions still
    // cache per-call-site via siteCacheKey).
    const hasCallScopedRef = (root) => {
      if (!root) return false;
      const rvStack = [root];
      const rvSeen = new Set();
      while (rvStack.length > 0) {
        const v = rvStack.pop();
        if (!v || rvSeen.has(v)) continue;
        rvSeen.add(v);
        if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
            v.domCell || v.entityId || v.boundCall || v._promiseBox ||
            v.resolutionValue || v.rejectionValue) {
          return true;
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) {
            if (v.variants[vi]) rvStack.push(v.variants[vi]);
          }
        }
      }
      return false;
    };
    const thrownHasCallScopedRef = !!(calleeResult.thrownValue && hasCallScopedRef(calleeResult.thrownValue));
    const thrownHeapKeys = thrownClean
      ? null
      : Array.from(thrownDeltaKeySet);
    let thrownOnlyNewCells = thrownClean;
    let thrownAllLocalKinds = thrownClean;
    if (!thrownClean && thrownHeapKeys && thrownHeapKeys.length > 0) {
      thrownOnlyNewCells = true;
      thrownAllLocalKinds = true;
      for (let ti = 0; ti < thrownHeapKeys.length; ti++) {
        const tk = thrownHeapKeys[ti];
        if (tk.startsWith('builtin:') || tk.startsWith('dom:') || tk.startsWith('env:')) {
          thrownOnlyNewCells = false;
          thrownAllLocalKinds = false;
          break;
        }
        if (D.overlayGetRaw(rawPreCallHeap, tk) !== undefined) {
          thrownOnlyNewCells = false;
        }
      }
    }
    const thrownLocalAllocOnly = thrownOnlyNewCells && !thrownHasCallScopedRef;
    const effThrownClean = thrownClean || thrownLocalAllocOnly;
    const heapClean = rawExitHeapClean && effThrownClean;
    const freshStrengthenedPath = !!(
      !calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows && freshHasThrown &&
      freshExitPath !== null &&
      freshExitPath !== callerPath &&
      !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshExitPath)))
    );
    let returnsObjRef = hasCallScopedRef(calleeResult.returnValue);
    let splitSummaries = null;
    let splitAllCleanDelta = false;
    let splitHasHeapOrSiteRef = false;
    let skipSplitStore = false;
    let skipSplitStoreReason = null;
    const postEp = snapshotEpochs(ctx);
    const canFpCacheBase = cbsAfter === cbsBefore &&
      calleeReadLog && !calleeReadLog._fullScan &&
      epochCacheTag(postEp, false) === baseEpochKey;
    const splitExtraFpKeys = new Set();
    if (hasDiscriminatedExitSplits) {
      // Cache discriminated exit-split predicates/helpers:
      //   - Pure splits (`heapClean && !returnsObjRef`) cache site-independently.
      //   - Heap-mutating / site-allocating splits (including guards that may
      //     throw freshly allocated Error/site-local objects without mutating
      //     pre-existing caller-reachable heap cells) cache site-specifically
      //     via per-bucket `writtenPatch` + `thrownPatch` whenever `canFpCacheBase` holds.
      const evs = calleeResult.exitVariants;
      const ervs = calleeResult.exitVariantReturns;
      const pureSplitEligible = heapClean && !returnsObjRef && !freshStrengthenedPath && effThrownClean;
      const siteSplitEligible = !pureSplitEligible && canFpCacheBase;
      const throwBlocksSplit = (freshHasThrown || calleeResult.mayThrow) && (
        calleeResult.alwaysThrows ||
        (!effThrownClean && !siteSplitEligible)
      );
      if ((!pureSplitEligible && !siteSplitEligible) ||
          throwBlocksSplit ||
          cbsAfter !== cbsBefore || freshEnvSnapshot ||
          !Array.isArray(evs) || !Array.isArray(ervs) || evs.length !== ervs.length || evs.length < 2) {
        skipSplitStore = true;
        skipSplitStoreReason = (!pureSplitEligible && !siteSplitEligible) ? 'split:notFpEligible'
          : throwBlocksSplit ? 'split:throwDirty'
          : cbsAfter !== cbsBefore ? 'split:callbacks'
          : freshEnvSnapshot ? 'split:envSnapshot'
          : 'split:noVariants';
      } else {
        if (!effThrownClean && (freshHasThrown || calleeResult.mayThrow)) {
          splitHasHeapOrSiteRef = true;
        }
        const buckets = [];
        const bMap = new Map();
        let allEvOk = true;
        for (let vi = 0; vi < evs.length; vi++) {
          const ev = evs[vi];
          if (!ev) continue;
          const rawVh = ev.heap ? D.overlayWithoutReadLog(ev.heap) : null;
          const evHasHeap = !!(rawVh && !isEmptyOverlayOver(rawVh, rawPreCallHeap));
          if (evHasHeap && !siteSplitEligible) { allEvOk = false; break; }
          if (evHasHeap) splitHasHeapOrSiteRef = true;
          if (ev.dynIdx) {
            const evDyn = rebindDynIdx(ev.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn);
            if (evDyn && evDyn.length > 0) { allEvOk = false; break; }
          }
          const vv = ervs[vi] || D.concrete(undefined, undefined, loc);
          if (hasCallScopedRef(vv)) {
            if (!siteSplitEligible) { allEvOk = false; break; }
            splitHasHeapOrSiteRef = true;
          }
          let pNarrow = null;
          let pKey = '';
          if (calleeFn.params && calleeFn.params.length > 0 && effectiveArgs) {
            for (let pi = 0; pi < calleeFn.params.length; pi++) {
              if (pi === calleeFn.restParamIndex) continue;
              const origArg = effectiveArgs[pi];
              if (!origArg) continue;
              const evParam = D.getReg(ev, calleeFn.params[pi]);
              if (isValidParamNarrowing(evParam, origArg, ev.heap, ctx.typeDB)) {
                if (!pNarrow) pNarrow = new Map();
                pNarrow.set(pi, evParam);
              }
            }
          }
          let splitParam0 = null;
          if (calleeFn.params && calleeFn.params.length > 0 && calleeFn.restParamIndex !== 0 &&
              effectiveArgs && effectiveArgs[0]) {
            const p0 = D.getReg(ev, calleeFn.params[0]);
            const orig0 = effectiveArgs[0];
            const isClosureCellRef = !!(p0 && p0.kind === D.V.OBJECT && p0.objId && ev.heap &&
              D.overlayGetRaw(ev.heap, p0.objId) && D.overlayGetRaw(ev.heap, p0.objId).kind === 'ClosureCell');
            if (p0 && p0.kind !== D.V.BOTTOM && !isClosureCellRef &&
                (p0 === orig0 || isValidParamNarrowing(p0, orig0, ev.heap, ctx.typeDB))) {
              splitParam0 = p0;
            }
          }
          let retKey;
          if (!vv || vv.kind === D.V.BOTTOM) retKey = 'B';
          else if (vv.kind === D.V.CONCRETE) retKey = 'C:' + typeof vv.value + ':' + String(vv.value);
          else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) retKey = 'O:' + vv.values.map(x => typeof x + ':' + String(x)).sort().join(',');
          else if (vv.kind === D.V.OBJECT && vv.objId && ev.heap) {
            const rc = D.overlayGetRaw(ev.heap, vv.objId);
            if (rc && rc.kind === 'Array') {
              const lv = rc.fields && rc.fields.length;
              retKey = 'A:' + (lv && lv.kind === D.V.CONCRETE && lv.value === 0 ? '0' : 'nz');
            } else {
              retKey = 'R:' + vv.objId;
            }
          } else retKey = 'V:' + String(D.truthiness(vv)) + ':' + (vv.typeName || vv.kind);
          const retLbl = (vv && vv.labels && vv.labels.size > 0) ? Array.from(vv.labels).sort().join(',') : '';
          const retSan = (vv && vv.sanitizedFor && vv.sanitizedFor.size > 0) ? Array.from(vv.sanitizedFor).sort().join(',') : '';
          const retForm = (vv && vv.formula && vv.formula.expr) ? vv.formula.expr : '';
          pKey = '';
          if (calleeFn.params && calleeFn.params.length > 0) {
            for (let pi = 0; pi < calleeFn.params.length; pi++) {
              if (pi === calleeFn.restParamIndex) continue;
              const pv = D.getReg(ev, calleeFn.params[pi]);
              const pLbl = (pv && pv.labels && pv.labels.size > 0) ? Array.from(pv.labels).sort().join(',') : '';
              const pSan = (pv && pv.sanitizedFor && pv.sanitizedFor.size > 0) ? Array.from(pv.sanitizedFor).sort().join(',') : '';
              if (pLbl || pSan) pKey += '|s' + pi + '=' + pLbl + '/' + pSan;
            }
          }
          if (splitChangedParamIndices && calleeFn.params && splitChangedParamIndices.length > 1) {
            for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
              const pi = splitChangedParamIndices[ci];
              const pv = D.getReg(ev, calleeFn.params[pi]);
              pKey += '|' + pi + '=' + (pv ? paramSplitFp(pv) : '');
            }
          } else if (hasParamCallabilitySplit && splitChangedParamIndices && calleeFn.params) {
            for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
              const pi = splitChangedParamIndices[ci];
              const pv = D.getReg(ev, calleeFn.params[pi]);
              const ct = paramCallabilityTag(pv, ctx.typeDB);
              if (ct) pKey += '|pt' + pi + '=' + ct;
            }
          }
          let oKey = '';
          if (splitDiscPropPairs && ev.heap) {
            for (let oi = 0; oi < splitDiscPropPairs.length; oi++) {
              const { oid, k } = splitDiscPropPairs[oi];
              const oc = D.overlayGetRaw(ev.heap, oid);
              const hasK = !!(oc && oc.fields && Object.prototype.hasOwnProperty.call(oc.fields, k));
              const isMa = !!(oc && oc.maybeAbsentFields && oc.maybeAbsentFields.has(k));
              if (hasK && !isMa) {
                const fv = oc.fields[k];
                if (k === 'length' && oc.kind === 'Array') {
                  oKey += '|' + oid + '.length=' + (fv && fv.kind === D.V.CONCRETE && fv.value === 0 ? '0' : 'nz');
                } else {
                  oKey += '|' + oid + '.' + k + '=' + D.valueFingerprint(fv, true);
                }
              } else {
                oKey += '|' + oid + '.' + k + '=' + (hasK ? '?' : '-');
              }
            }
          }
          const bk = retKey + '\x01' + retLbl + '\x01' + retSan + '\x01' + retForm + '\x01' + pKey + '\x01' + oKey;
          const existingIdx = bMap.get(bk);
          if (existingIdx !== undefined) {
            const prev = buckets[existingIdx];
            const oldPrevPath = prev.path;
            prev.value = D.join(prev.value, vv, ctx.typeDB);
            prev.path = D.joinPaths(oldPrevPath, ev.path);
            if (evHasHeap || prev.heap) {
              const pa = prev.heap || rawPreCallHeap;
              const pb = rawVh || rawPreCallHeap;
              prev.heap = pa === pb ? pa : D.joinStates(
                D.withPath(D.withHeap(state, pa), oldPrevPath),
                D.withPath(D.withHeap(state, pb), ev.path || null),
                ctx.typeDB
              ).heap;
            }
            if (prev.param0 && splitParam0 && prev.param0 !== splitParam0) {
              prev.param0 = D.join(prev.param0, splitParam0, ctx.typeDB);
            } else if (!splitParam0) {
              prev.param0 = null;
            }
            if (prev.pNarrow) {
              for (const [pi, pv] of prev.pNarrow) {
                const nv = pNarrow ? pNarrow.get(pi) : null;
                if (!nv) prev.pNarrow.delete(pi);
                else if (nv !== pv) prev.pNarrow.set(pi, D.join(pv, nv, ctx.typeDB));
              }
              if (prev.pNarrow.size === 0) prev.pNarrow = null;
            }
          } else {
            bMap.set(bk, buckets.length);
            buckets.push({ value: vv, path: ev.path || null, param0: splitParam0, pNarrow, heap: evHasHeap ? rawVh : null });
          }
        }
        if (!allEvOk || buckets.length < 2) {
          skipSplitStore = true;
          skipSplitStoreReason = !allEvOk ? 'split:evNotOk' : 'split:singleBucket';
        } else {
          splitAllCleanDelta = true;
          splitSummaries = new Array(buckets.length);
          for (let bi = 0; bi < buckets.length; bi++) {
            const b = buckets[bi];
            const dRes = SMT.extractPathDelta(callerPath, b.path);
            if (!dRes.ok) splitAllCleanDelta = false;
            let paramNarrowings = null;
            if (b.pNarrow && b.pNarrow.size > 0) {
              paramNarrowings = [];
              for (const [pi, val] of b.pNarrow) paramNarrowings.push({ pi, val });
            }
            let bWrittenPatch = null;
            let bFreshWriteKeys = null;
            let bDeletedKeys = null;
            if (b.heap) {
              const bDeltaSet = deltaKeysFor(b.heap);
              const bDelta = bDeltaSet ? Array.from(bDeltaSet) : [];
              if (bDelta.length > 0) {
                bWrittenPatch = new Map();
                for (let di = 0; di < bDelta.length; di++) {
                  const dk = bDelta[di];
                  const dv = D.overlayGetRaw(b.heap, dk);
                  if (dv === undefined) {
                    splitExtraFpKeys.add(dk);
                    if (!bDeletedKeys) bDeletedKeys = [];
                    bDeletedKeys.push(dk);
                  } else {
                    bWrittenPatch.set(dk, dv);
                    if (D.overlayGetRaw(rawPreCallHeap, dk) === undefined &&
                        !(calleeReadLog && calleeReadLog.has(dk)) &&
                        !dk.startsWith('builtin:') && !dk.startsWith('dom:') && !dk.startsWith('env:')) {
                      if (!bFreshWriteKeys) bFreshWriteKeys = new Set();
                      bFreshWriteKeys.add(dk);
                    } else {
                      splitExtraFpKeys.add(dk);
                    }
                  }
                }
              }
            }
            splitSummaries[bi] = {
              value: b.value,
              param0: b.param0,
              hasCleanDelta: dRes.ok,
              pathDelta: dRes.ok ? dRes.delta : null,
              absPath: dRes.ok ? null : b.path,
              paramNarrowings,
              writtenPatch: bWrittenPatch,
              freshWriteKeys: bFreshWriteKeys,
              deletedKeys: bDeletedKeys,
            };
          }
        }
      }
    }
    if (!skipSplitStore) {
    let slotReadSnap = null;
    let readCellHasRefinedProps = false;
    if (calleeSlotReadLog && calleeSlotReadLog.size > 0) {
      slotReadSnap = new Array(calleeSlotReadLog.size * 2);
      let ssi = 0;
      for (const sk of calleeSlotReadLog) {
        const sv = readLiveSlotFrame(mergedLiveSlots, sk);
        if (!readCellHasRefinedProps && ctx.gens.hasRefinements && sv && valHasRefinedProps(sv, preEp.mutCount)) {
          readCellHasRefinedProps = true;
        }
        slotReadSnap[ssi++] = sk;
        slotReadSnap[ssi++] = sv;
      }
    }
    const writtenHeapKeys = rawExitHeapClean
      ? null
      : Array.from(exitDeltaKeySet);
    // Calls that allocate only dead local temporaries (e.g. `var t = [e]; ... return t.join('\n')`),
    // mutating zero pre-existing/global/DOM/builtin/env heap cells and escaping zero object refs,
    // are observationally heap-clean and eligible for site-free & structural summary reuse.
    let localAllocOnly = false;
    if (!rawExitHeapClean && writtenHeapKeys && writtenHeapKeys.length > 0 &&
        !returnsObjRef && !freshEnvSnapshot && !splitHasHeapOrSiteRef &&
        !thrownHasCallScopedRef) {
      localAllocOnly = true;
      for (let wi = 0; wi < writtenHeapKeys.length; wi++) {
        const wk = writtenHeapKeys[wi];
        if (wk.startsWith('builtin:') || wk.startsWith('dom:') || wk.startsWith('env:') ||
            D.overlayGetRaw(rawPreCallHeap, wk) !== undefined) {
          localAllocOnly = false;
          break;
        }
      }
    }
    const effHeapClean = (rawExitHeapClean || localAllocOnly) && effThrownClean;
    const isPureStore = !exactNoOpFlowReplay && !cachedExitDynIdx && !!(pureCacheKey && effHeapClean && !returnsObjRef && !slotReadSnap && !splitHasHeapOrSiteRef);
    const storeKey = isPureStore
      ? pureCacheKey
      : ((!exactNoOpFlowReplay && !cachedExitDynIdx && effHeapClean && !returnsObjRef && !splitHasHeapOrSiteRef) ? baseCacheKey : siteCacheKey);
    let readSnap = null;
    let fieldReadSnap = null;
    let writtenPatch = null;
    let freshWriteKeys = null;
    let writtenFieldPatch = null;
    let deletedKeys = null;
    let thrownPatch = null;
    let freshThrownWriteKeys = null;
    let thrownFieldPatch = null;
    const mutatedRefinements = postEp.mutCount !== preEp.mutCount;
    const canFpCache = !isPureStore && canFpCacheBase;
    if (canFpCache) {
      const fpKeys = new Set(calleeReadLog);
      for (const sk of splitExtraFpKeys) fpKeys.add(sk);
      const isFreshWriteOnly = (k) =>
        D.overlayGetRaw(rawPreCallHeap, k) === undefined &&
        !(calleeReadLog && calleeReadLog.has(k)) &&
        !splitExtraFpKeys.has(k) &&
        !k.startsWith('builtin:') && !k.startsWith('dom:') && !k.startsWith('env:');
      if (writtenHeapKeys && !localAllocOnly) {
        writtenPatch = new Map();
        for (let wi = 0; wi < writtenHeapKeys.length; wi++) {
          const wk = writtenHeapKeys[wi];
          const nv = D.overlayGetRaw(rawExitHeap, wk);
          if (nv === undefined) {
            fpKeys.add(wk);
            if (!deletedKeys) deletedKeys = [];
            deletedKeys.push(wk);
          } else {
            writtenPatch.set(wk, nv);
            if (isFreshWriteOnly(wk)) {
              if (!freshWriteKeys) freshWriteKeys = new Set();
              freshWriteKeys.add(wk);
            } else {
              fpKeys.add(wk);
            }
          }
        }
      }
      if (!effThrownClean && rawThrownHeap && thrownHeapKeys && thrownHeapKeys.length > 0) {
        thrownPatch = new Map();
        for (let ti = 0; ti < thrownHeapKeys.length; ti++) {
          const tk = thrownHeapKeys[ti];
          const tv = D.overlayGetRaw(rawThrownHeap, tk);
          if (tv !== undefined) {
            thrownPatch.set(tk, tv);
            if (isFreshWriteOnly(tk)) {
              if (!freshThrownWriteKeys) freshThrownWriteKeys = new Set();
              freshThrownWriteKeys.add(tk);
            } else {
              fpKeys.add(tk);
            }
          } else {
            fpKeys.add(tk);
          }
        }
      }
      const snapKeys = [];
      for (const rk of fpKeys) {
        if ((localAllocOnly || thrownLocalAllocOnly) &&
            D.overlayGetRaw(rawPreCallHeap, rk) === undefined &&
            !rk.startsWith('builtin:') && !rk.startsWith('dom:') && !rk.startsWith('env:') &&
            !(writtenPatch && writtenPatch.has(rk)) &&
            !(thrownPatch && thrownPatch.has(rk))) {
          continue;
        }
        snapKeys.push(rk);
      }
      const fullSnapArr = [];
      const fieldSnapArr = [];
      const rlFull = calleeReadLog && calleeReadLog._full;
      const rlFields = calleeReadLog && calleeReadLog._fields;
      for (let ki = 0; ki < snapKeys.length; ki++) {
        const rk = snapKeys[ki];
        const rc = D.overlayGetRaw(rawPreCallHeap, rk);
        let useFieldGranular = false;
        let fieldNames = null;
        let wDelta = null;
        let tDelta = null;
        let sbDeltas = null;
        if (rlFull && rlFields && !rlFull.has(rk) && rc && !rc.isDomCell &&
            (rc.kind === 'Object' || rc.kind === 'object' || rc.kind === 'Array' || rc.kind === 'Function') &&
            !(deletedKeys && deletedKeys.indexOf(rk) !== -1)) {
          const rFields = rlFields.get(rk);
          let ok = !!rFields;
          if (ok && writtenPatch && writtenPatch.has(rk)) {
            wDelta = D.buildCellFieldDeltaPatch(rc, writtenPatch.get(rk));
            if (!wDelta) ok = false;
          }
          if (ok && thrownPatch && thrownPatch.has(rk)) {
            tDelta = D.buildCellFieldDeltaPatch(rc, thrownPatch.get(rk));
            if (!tDelta) ok = false;
          }
          if (ok && splitSummaries) {
            for (let bi = 0; bi < splitSummaries.length; bi++) {
              const sb = splitSummaries[bi];
              if (sb.deletedKeys && sb.deletedKeys.indexOf(rk) !== -1) { ok = false; break; }
              if (sb.writtenPatch && sb.writtenPatch.has(rk)) {
                const sd = D.buildCellFieldDeltaPatch(rc, sb.writtenPatch.get(rk));
                if (!sd) { ok = false; break; }
                if (!sbDeltas) sbDeltas = [];
                sbDeltas.push({ sb, delta: sd });
              }
            }
          }
          if (ok) {
            const fSet = new Set(rFields);
            if (wDelta) for (let di = 0; di < wDelta.keys.length; di++) fSet.add(wDelta.keys[di]);
            if (tDelta) for (let di = 0; di < tDelta.keys.length; di++) fSet.add(tDelta.keys[di]);
            if (sbDeltas) {
              for (let si2 = 0; si2 < sbDeltas.length; si2++) {
                const sks = sbDeltas[si2].delta.keys;
                for (let di = 0; di < sks.length; di++) fSet.add(sks[di]);
              }
            }
            fieldNames = Object.freeze(Array.from(fSet).sort());
            useFieldGranular = true;
          }
        }
        if (useFieldGranular) {
          if (rc && rc.fields) {
            for (let fi = 0; fi < fieldNames.length; fi++) {
              const fk = fieldNames[fi];
              if (!Object.prototype.hasOwnProperty.call(rc.fields, fk)) continue;
              const fv = rc.fields[fk];
              if (!readCellHasRefinedProps && ctx.gens.hasRefinements && valHasRefinedProps(fv, preEp.mutCount)) {
                readCellHasRefinedProps = true;
                break;
              }
            }
          }
          fieldSnapArr.push(rk, rc, fieldNames);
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
          if (sbDeltas) {
            for (let si2 = 0; si2 < sbDeltas.length; si2++) {
              const { sb, delta } = sbDeltas[si2];
              sb.writtenPatch.delete(rk);
              if (delta.entries.length > 0) {
                if (!sb.writtenFieldPatch) sb.writtenFieldPatch = new Map();
                sb.writtenFieldPatch.set(rk, delta);
              }
            }
          }
        } else {
          if (rc && !readCellHasRefinedProps && ctx.gens.hasRefinements) {
            if (rc.fields) {
              for (const fk in rc.fields) {
                const fv = rc.fields[fk];
                if (valHasRefinedProps(fv, preEp.mutCount)) {
                  readCellHasRefinedProps = true;
                  break;
                }
              }
            }
            if (!readCellHasRefinedProps && rc.meta) {
              if (valHasRefinedProps(rc.meta.any, preEp.mutCount) ||
                  valHasRefinedProps(rc.meta.computedWrite, preEp.mutCount) ||
                  valHasRefinedProps(rc.meta.opaqueSource, preEp.mutCount)) {
                readCellHasRefinedProps = true;
              }
            }
          }
          fullSnapArr.push(rk, rc);
        }
      }
      readSnap = fullSnapArr;
      if (fieldSnapArr.length > 0) fieldReadSnap = fieldSnapArr;
    }
    let thrownPathClean = true;
    let thrownPathDelta = null;
    if (freshHasThrown && freshThrownPath) {
      if (freshThrownPath !== callerPath &&
          !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshThrownPath)))) {
        const td = SMT.extractPathDelta(callerPath, freshThrownPath);
        if (td.ok) {
          thrownPathDelta = td.delta;
        } else {
          thrownPathClean = false;
        }
      }
    }
    const strictPathInvariant = splitSummaries
      ? (splitAllCleanDelta && thrownPathClean && (ctx.epochs.pathPruned || 0) === pathPrunedBefore &&
          (ctx.epochs.sinkObs || 0) === sinkObsBefore &&
          cbsAfter === cbsBefore && !freshStrengthenedPath)
      : (thrownPathClean && (ctx.epochs.pathObs || 0) === pathObsBefore &&
          (ctx.epochs.sinkObs || 0) === sinkObsBefore &&
          cbsAfter === cbsBefore && !freshStrengthenedPath);
    // Projected-path summary invariance: when the callee emitted no
    // sinks/DOM mutations/callbacks/non-projectable prunes, preserved the
    // exit path (and any thrown path is a clean delta over `callerPath`),
    // and did not embed unrelated caller-path symbols into any output
    // formula (e.g. via `guardedFieldFormula`), the summary depends ONLY on
    // the projection of `callerPath` onto the symbols actually tested inside
    // the callee (`calleeBranchSyms`). By disjoint-support satisfiability,
    // even caller-path branch prunes over symbols in `calleeBranchSyms` are
    // identically preserved whenever `projectPathKeyForSyms(callerPath, calleeBranchSyms)`
    // matches.
    let projPathInvariant = false;
    let testedSymsForEntry = null;
    let projPathKeyForEntry = '';
    if (!strictPathInvariant && thrownPathClean &&
        (ctx.epochs.sinkObs || 0) === sinkObsBefore &&
        cbsAfter === cbsBefore && !freshStrengthenedPath &&
        (!splitSummaries || splitAllCleanDelta)) {
      const sameExitP = splitSummaries || calleeResult.alwaysThrows ||
        freshExitPath === callerPath ||
        (callerPath && freshExitPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshExitPath)));
      if (sameExitP) {
        const pKey = projectPathKeyForSyms(callerPath, calleeBranchSyms);
        if (pKey !== null) {
          let leaksForeign = false;
          if (callerPath && callerPath.sorts) {
            let foreignSyms = null;
            for (const sn in callerPath.sorts) {
              if (!calleeBranchSyms.has(sn)) {
                if (!foreignSyms) foreignSyms = new Set();
                foreignSyms.add(sn);
              }
            }
            if (foreignSyms) {
              const dropInputValSyms = (v) => {
                if (!v || v.kind === D.V.BOTTOM || foreignSyms.size === 0) return;
                if (v.formula && v.formula.sorts) {
                  for (const sn in v.formula.sorts) foreignSyms.delete(sn);
                }
                if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                  for (let i = 0; i < v.variants.length; i++) dropInputValSyms(v.variants[i]);
                }
              };
              if (thisValue) dropInputValSyms(thisValue);
              if (effectiveArgs) {
                for (let ai = 0; ai < effectiveArgs.length; ai++) dropInputValSyms(effectiveArgs[ai]);
              }
              if (slotReadSnap) {
                for (let si = 1; si < slotReadSnap.length; si += 2) dropInputValSyms(slotReadSnap[si]);
              }
              if (readSnap && foreignSyms.size > 0) {
                for (let si = 1; si < readSnap.length; si += 2) {
                  const rc = readSnap[si];
                  if (!rc) continue;
                  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                    const m = rc[D.CELL_VALUE_MAPS[mi]];
                    if (!m) continue;
                    for (const fk in m) dropInputValSyms(m[fk]);
                  }
                  if (foreignSyms.size === 0) break;
                }
              }
              if (fieldReadSnap && foreignSyms.size > 0) {
                for (let fi = 0; fi < fieldReadSnap.length; fi += 3) {
                  const rc = fieldReadSnap[fi + 1];
                  const fns = fieldReadSnap[fi + 2];
                  if (!rc) continue;
                  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                    const mName = D.CELL_VALUE_MAPS[mi];
                    const m = rc[mName];
                    if (!m) continue;
                    if (mName === 'fields') {
                      for (let k = 0; k < fns.length; k++) dropInputValSyms(m[fns[k]]);
                    } else {
                      for (const fk in m) dropInputValSyms(m[fk]);
                    }
                  }
                  if (foreignSyms.size === 0) break;
                }
              }
            }
            if (foreignSyms && foreignSyms.size > 0) {
              const hasForeignSym = (sorts) => {
                if (!sorts) return false;
                for (const sn of foreignSyms) {
                  if (Object.prototype.hasOwnProperty.call(sorts, sn)) return true;
                }
                return false;
              };
              const formHasForeignIte = (f) => {
                if (!f || !hasForeignSym(f.sorts)) return false;
                const ast = SMT.astOf(f);
                if (!ast) return true;
                const st = [ast];
                while (st.length > 0) {
                  const n = st.pop();
                  if (!n) continue;
                  if (n.op === 'ite') return true;
                  if (Array.isArray(n.args)) {
                    for (let ai = 0; ai < n.args.length; ai++) st.push(n.args[ai]);
                  }
                }
                return false;
              };
              const valLeaks = (v) => {
                if (!v || v.kind === D.V.BOTTOM) return false;
                if (v.formula && formHasForeignIte(v.formula)) return true;
                if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                  for (let i = 0; i < v.variants.length; i++) if (valLeaks(v.variants[i])) return true;
                }
                return false;
              };
              const patchLeaks = (patch) => {
                if (!patch) return false;
                for (const cell of patch.values()) {
                  if (!cell) continue;
                  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                    const m = cell[D.CELL_VALUE_MAPS[mi]];
                    if (!m) continue;
                    for (const fk in m) if (valLeaks(m[fk])) return true;
                  }
                }
                return false;
              };
              const fieldPatchLeaks = (fPatch) => {
                if (!fPatch) return false;
                for (const delta of fPatch.values()) {
                  if (!delta || !delta.entries) continue;
                  for (let ei = 0; ei < delta.entries.length; ei++) {
                    if (delta.entries[ei].hasVal && valLeaks(delta.entries[ei].val)) return true;
                  }
                }
                return false;
              };
              if (valLeaks(calleeResult.returnValue) ||
                  valLeaks(calleeResult.thrownValue) ||
                  patchLeaks(writtenPatch) ||
                  fieldPatchLeaks(writtenFieldPatch) ||
                  patchLeaks(thrownPatch) ||
                  fieldPatchLeaks(thrownFieldPatch) ||
                  (thrownPathDelta && hasForeignSym(thrownPathDelta.sorts))) {
                leaksForeign = true;
              }
              if (!leaksForeign && splitSummaries) {
                for (let bi = 0; bi < splitSummaries.length; bi++) {
                  const sb = splitSummaries[bi];
                  if (valLeaks(sb.value) || patchLeaks(sb.writtenPatch) ||
                      fieldPatchLeaks(sb.writtenFieldPatch) ||
                      (sb.pathDelta && hasForeignSym(sb.pathDelta.sorts))) {
                    leaksForeign = true; break;
                  }
                }
              }
              if (!leaksForeign && cachedExitDynIdx) {
                for (const dk in cachedExitDynIdx) {
                  const de = cachedExitDynIdx[dk];
                  if (de && de.val && valLeaks(de.val)) { leaksForeign = true; break; }
                }
              }
            }
          }
          if (!leaksForeign) {
            projPathInvariant = true;
            testedSymsForEntry = calleeBranchSyms.size > 0 ? calleeBranchSyms : null;
            projPathKeyForEntry = pKey;
          }
        }
      }
    }
    const anyPathAllowed = !exactNoOpFlowReplay && (strictPathInvariant || projPathInvariant);
    const siteFreeEntry = !exactNoOpFlowReplay && !cachedExitDynIdx && effHeapClean && !returnsObjRef && !splitHasHeapOrSiteRef;
    let ctxSideEffects = null;
    if (sideEffBefore) {
      const bpFlipped = !sideEffBefore.bpTouched && !!ctx.tamper.builtinProtoTouched;
      const omFlipped = !sideEffBefore.opaqueMeta && !!ctx.opaque.metaMutated;
      const oiFlipped = !sideEffBefore.opaqueIntegrity && !!ctx.opaque.integrityMutated;
      const oneFlipped = !sideEffBefore.opaqueNonEnum && !!ctx.opaque.nonEnumMutated;
      const otsFlipped = !sideEffBefore.opaqueToStringTag && !!ctx.opaque.toStringTagMutated;
      const oanFlipped = !sideEffBefore.opaqueArrayNonIdx && !!ctx.opaque.arrayNonIdxMutated;
      const oasFlipped = !sideEffBefore.opaqueArraySparse && !!ctx.opaque.arraySparseMutated;
      const ojpdFlipped = ((ctx.opaque.jsonPropDeletedEpoch || 0) > (sideEffBefore.opaqueJsonPropDeletedEpoch || 0)) ||
        (!sideEffBefore.opaqueJsonPropDeleted && !!ctx.opaque.jsonPropDeleted);
      const ojpFlipped = !sideEffBefore.opaqueJsonProp && !!ctx.opaque.jsonPropMutated;
      const ojtFlipped = !sideEffBefore.opaqueJsonTree && !!ctx.opaque.jsonTreeMutated;
      const ojopFlipped = !sideEffBefore.opaqueJsonOrProto && !!ctx.opaque.jsonOrProtoMutated;
      let pwDelta = null;
      if (ctx.tamper.protoWrites && ctx.tamper.protoWrites.size > 0) {
        for (const [pk, arr] of ctx.tamper.protoWrites) {
          if (!arr || arr.length === 0) continue;
          const prevLen = sideEffBefore.pwLens ? (sideEffBefore.pwLens.get(pk) || 0) : 0;
          if (arr.length > prevLen) {
            if (!pwDelta) pwDelta = [];
            pwDelta.push([pk, arr.slice(prevLen)]);
          }
        }
      }
      let jsonEscDelta = null;
      if (ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.size > (sideEffBefore.jsonEscSize || 0)) {
        const prevSz = sideEffBefore.jsonEscSize || 0;
        let idx = 0;
        for (const oid of ctx.opaque.jsonEscapedObjIds) {
          if (idx++ >= prevSz) {
            if (!jsonEscDelta) jsonEscDelta = [];
            jsonEscDelta.push(oid);
          }
        }
      }
      let jsonProtoEscDelta = null;
      if (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.size > (sideEffBefore.jsonProtoEscSize || 0)) {
        const prevSz = sideEffBefore.jsonProtoEscSize || 0;
        let idx = 0;
        for (const oid of ctx.opaque.jsonOrProtoEscapedObjIds) {
          if (idx++ >= prevSz) {
            if (!jsonProtoEscDelta) jsonProtoEscDelta = [];
            jsonProtoEscDelta.push(oid);
          }
        }
      }
      if (bpFlipped || omFlipped || oiFlipped || oneFlipped || otsFlipped || oanFlipped || oasFlipped || ojpdFlipped || ojpFlipped || ojtFlipped || ojopFlipped ||
          pwDelta || jsonEscDelta || jsonProtoEscDelta) {
        ctxSideEffects = {
          bpTouched: bpFlipped,
          opaqueMeta: omFlipped,
          opaqueIntegrity: oiFlipped,
          opaqueNonEnum: oneFlipped,
          opaqueToStringTag: otsFlipped,
          opaqueArrayNonIdx: oanFlipped,
          opaqueArraySparse: oasFlipped,
          opaqueJsonPropDeleted: ojpdFlipped,
          opaqueJsonProp: ojpFlipped,
          opaqueJsonTree: ojtFlipped,
          opaqueJsonOrProto: ojopFlipped,
          pwDelta,
          jsonEscDelta,
          jsonProtoEscDelta,
        };
      }
    }
    const readLogFullScan = !!(calleeReadLog && calleeReadLog._fullScan);
    let readKeysSet = null;
    if (!readLogFullScan && !isPureStore) {
      readKeysSet = new Set(calleeReadLog);
      for (const sk of splitExtraFpKeys) readKeysSet.add(sk);
      if (writtenHeapKeys) {
        for (let wi = 0; wi < writtenHeapKeys.length; wi++) readKeysSet.add(writtenHeapKeys[wi]);
      }
      if (thrownHeapKeys) {
        for (let ti = 0; ti < thrownHeapKeys.length; ti++) readKeysSet.add(thrownHeapKeys[ti]);
      }
    }
    const cacheEntry = {
      exitHeap: effHeapClean ? null : rawExitHeap,
      writtenHeapKeys: effHeapClean ? null : writtenHeapKeys,
      writtenPatch,
      freshWriteKeys,
      writtenFieldPatch,
      deletedKeys,
      thrownPatch,
      freshThrownWriteKeys,
      thrownFieldPatch,
      readSnap,
      fieldReadSnap,
      readKeysSet,
      readLogFullScan,
      slotReadSnap,
      requiredMutCount: readCellHasRefinedProps ? preEp.mutCount : null,
      _hotIdx: 0,
      mutatedRefinements,
      isPureHit: isPureStore,
      envSnapshot: freshEnvSnapshot,
      returnValue: calleeResult.returnValue,
      thrownValue: calleeResult.thrownValue || null,
      thrownHeap: effThrownClean ? null : rawThrownHeap,
      exitPath: (anyPathAllowed && !freshStrengthenedPath) ? null : freshExitPath,
      thrownPath: anyPathAllowed ? null : freshThrownPath,
      thrownPathDelta: anyPathAllowed ? thrownPathDelta : null,
      paramAddedSan: freshParamAddedSan,
      paramTruth: freshParamTruth,
      splitSummaries,
      testedSyms: testedSymsForEntry,
      projPathKey: projPathKeyForEntry,
      calledFns: calleeCalledFns.size > 0 ? new Set(calleeCalledFns) : null,
      rootHeapUsedFns: calleeRootHeapUsedFns.size > 0 ? new Set(calleeRootHeapUsedFns) : null,
      alwaysThrows: !!calleeResult.alwaysThrows,
      mayThrow: !!calleeResult.mayThrow,
      heapClean: effHeapClean,
      hasCanonKeyOwners: !!(calleeResult && calleeResult.hasCanonKeyOwners),
      deadGcObjIds: calleeDeadGcObjIds,
      stackAllocChecks: (calleeStackAllocObjIds && calleeStackAllocObjIds.length > 0)
        ? (() => {
            const checks = [];
            for (let si = 0; si < calleeStackAllocObjIds.length; si++) {
              const bid = calleeStackAllocObjIds[si];
              checks.push(bid, stackAllocMask(state.callStack, bid, rawPreCallHeap));
            }
            return checks;
          })()
        : null,
      hoistedRecency: (calleeHoistedRecency && calleeHoistedRecency.length > 0) ? calleeHoistedRecency : null,
      shrunkArrLength: !!calleeShrunkArrLength,
      exitDynIdx: cachedExitDynIdx,
      ctxSideEffects,
    };
    if (exactNoOpFlowReplay) {
      cacheEntry.exactFlowOnly = true;
      cacheEntry.exactFlowRollbackEpoch = ctx.epochs.recRollback || 0;
      cacheEntry.exactFlowTaintArr = ctx.taintFlows;
      cacheEntry.exactFlowTaintEnabled = ctx.taintEnabled !== false;
      cacheEntry.exactFlowInputKey = getFlowInputKey();
    }
    const canPromoteObsOnly = !ancestorCutoffsClean && !passCacheHasCutoff &&
      !deferredOwnRecFixpoint && siteFreeEntry &&
      Array.isArray(passCacheHitList) && passCacheHitList.length > 0;
    const isPassCacheStore = !ancestorCutoffsClean && !canPromoteObsOnly && !!passCacheStoreRf;
    if (canPromoteObsOnly) {
      cacheEntry.obsReplayList = passCacheHitList;
    } else if (isPassCacheStore) {
      cacheEntry.passMeta = {
        hitList: passCacheHitList,
        ancFrameSigs: buildAncFrameSigsMap(ctx, state.callStack, calleeCalledFns, calleeRootHeapUsedFns),
        calledFns: cacheEntry.calledFns,
        siteCtxSuffix: siteFreeEntry ? null : siteContextSuffix(state, true),
        forInKey: activeForInKey,
        topInLoop: !!(state.callStack && state.callStack.length > 0 &&
          state.callStack[state.callStack.length - 1] &&
          state.callStack[state.callStack.length - 1].inLoop),
        ancPass1Cutoff: deferredOwnRecFixpoint,
      };
    }
    let storeTargetMap = calleeFn._summaryCache;
    let promotableWrites = null;
    if (isPassCacheStore) {
      let pcMap = passCacheStoreRf.passCache.get(calleeFn.id);
      if (!pcMap) {
        pcMap = new Map();
        passCacheStoreRf.passCache.set(calleeFn.id, pcMap);
      }
      storeTargetMap = pcMap;
      const promotableOk = siteFreeEntry ||
        ((!freshWriteKeys || freshWriteKeys.length === 0) &&
         !returnsObjRef && !splitHasHeapOrSiteRef && !exactNoOpFlowReplay && !cachedExitDynIdx);
      if (promotableOk && !deferredOwnRecFixpoint &&
          recordedIntoHeadRf === passCacheStoreRf &&
          Array.isArray(passCacheHitList) && passCacheHitList.length > 0 &&
          passCacheHitList.every(h => h && h.rf === passCacheStoreRf)) {
        promotableWrites = [];
        const entryRoots = [];
        if (thisValue) entryRoots.push(thisValue);
        if (Array.isArray(effectiveArgs)) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) {
            if (effectiveArgs[ai]) entryRoots.push(effectiveArgs[ai]);
          }
        }
        if (Array.isArray(closureCaptures)) {
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            const c = closureCaptures[ci];
            if (!c) continue;
            const cv = c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : c.value;
            if (cv) entryRoots.push(cv);
          }
        }
        if (!passCacheStoreRf.promotableEntries) passCacheStoreRf.promotableEntries = [];
        passCacheStoreRf.promotableEntries.push({
          calleeFn,
          writes: promotableWrites,
          entryRoots,
          rawPreCallHeap,
        });
      }
    }
    const storeMapSlot = (map, k, entry, appendList) => {
      putMapSlot(map, k, entry, appendList);
      if (promotableWrites && map === storeTargetMap) {
        promotableWrites.push({ kind: 'map', key: k, entry, appendList: !!appendList });
      }
    };
    const storeFpBucket = (map, fpKey, entry, snap) => {
      putFpBucket(map, fpKey, entry, snap);
      if (promotableWrites && map === storeTargetMap) {
        promotableWrites.push({ kind: 'fp', key: fpKey, entry, snap });
      }
    };
    if (ctx.profiler) {
      profilerRecordSummaryStore(ctx.profiler, calleeFn, { argsFp: cacheArgsFp, epochKey, pathKey, siteId: instr._id });
    }
    const hasStackAllocChecks = !!(cacheEntry.stackAllocChecks && cacheEntry.stackAllocChecks.length > 0);
    const hasHoistedRecency = !!(cacheEntry.hoistedRecency && cacheEntry.hoistedRecency.length > 0);
    const needListSlot = !!(isPassCacheStore || hasStackAllocChecks || hasHoistedRecency);
    if (isPureStore && anyPathAllowed && pureAnyPathKey) {
      storeMapSlot(storeTargetMap, pureAnyPathKey, cacheEntry, !!(testedSymsForEntry || needListSlot));
    } else {
      storeMapSlot(storeTargetMap, storeKey, cacheEntry, needListSlot);
    }
    if (canFpCache && readSnap) {
      const siteFree = siteFreeEntry;
      const fpStoreKey = anyPathAllowed
        ? (siteFree ? fpAnyPBaseKey : fpAnyPSiteKey)
        : (siteFree ? fpBaseKey : fpSiteKey);
      storeFpBucket(storeTargetMap, fpStoreKey, cacheEntry, readSnap);
      // Store structural object-arg summary for read-only calls taking freshly
      // allocated plain Object/Array literals so subsequent calls at different
      // literal sites share the cached summary.
      if (!isPassCacheStore && siteFree && effThrownClean && !splitSummaries && !freshEnvSnapshot &&
          !thrownHasCallScopedRef) {
        const sc = getStructCanon();
        if (sc) {
          const otherReadSnap = [];
          for (let si = 0; si < readSnap.length; si += 2) {
            if (!sc.oidToCanon.has(readSnap[si])) {
              otherReadSnap.push(readSnap[si], readSnap[si + 1]);
            }
          }
          let otherFieldReadSnap = null;
          if (fieldReadSnap && fieldReadSnap.length > 0) {
            for (let fi = 0; fi < fieldReadSnap.length; fi += 3) {
              if (!sc.oidToCanon.has(fieldReadSnap[fi])) {
                if (!otherFieldReadSnap) otherFieldReadSnap = [];
                otherFieldReadSnap.push(fieldReadSnap[fi], fieldReadSnap[fi + 1], fieldReadSnap[fi + 2]);
              }
            }
          }
          const stKey = anyPathAllowed ? sc.structAnyPKey : sc.structKey;
          let stList = calleeFn._summaryCache.get(stKey);
          if (!stList) {
            stList = [];
            calleeFn._summaryCache.set(stKey, stList);
          }
          stList.push(Object.assign({}, cacheEntry, {
            canonCells: sc.canonCells,
            otherReadSnap,
            otherFieldReadSnap,
          }));
          calleeFn._hasStructCache = true;
        }
      }
    }
    const tryStoreAlpha = (ac, allowPure, allowFp) => {
      if (!ac || cachedExitDynIdx) return;
      const symTable = (ctx && ctx.symbols && ctx.symbols.table) || null;
      const depCache = new Map();
      const symDepAlpha = (sn) => {
        if (ac.symSet.has(sn)) return true;
        const hit = depCache.get(sn);
        if (hit !== undefined) return hit;
        let cur = sn;
        const guard = new Set();
        let dep = false;
        while (symTable && symTable[cur] && symTable[cur].parent && !guard.has(cur)) {
          guard.add(cur);
          cur = symTable[cur].parent;
          if (ac.symSet.has(cur)) { dep = true; break; }
        }
        depCache.set(sn, dep);
        return dep;
      };
      const formLeaksAlpha = (f) => {
        if (!f || !f.sorts) return false;
        for (const sn in f.sorts) {
          if (symDepAlpha(sn)) return true;
        }
        if (f._indexOfZero && (formLeaksAlpha(f._indexOfZero.haystack) || formLeaksAlpha(f._indexOfZero.needle))) return true;
        if (f._lastIndexOfZero && (formLeaksAlpha(f._lastIndexOfZero.haystack) || formLeaksAlpha(f._lastIndexOfZero.needle))) return true;
        return false;
      };
      const derivedBySym = new Map();
      const derivedSpecs = [];
      const resolveDerivedAlpha = (sn) => {
        if (!symTable || ac.symSet.has(sn)) return null;
        if (derivedBySym.has(sn)) return derivedBySym.get(sn);
        const revSteps = [];
        const guard = new Set();
        let cur = sn;
        while (cur && !ac.symSet.has(cur)) {
          if (guard.has(cur) || GEN.isInstance(ctx, cur) || GEN.isMutatedSym(ctx, cur)) {
            derivedBySym.set(sn, null);
            return null;
          }
          guard.add(cur);
          const meta = symTable[cur];
          if (!meta || typeof meta.parent !== 'string' || meta.prop === undefined || meta.prop === null ||
              meta.reGroupIndex !== undefined || meta.splitIndex !== undefined ||
              meta.splitRoot || meta.jsonRoot || meta.reRoot || meta.decodeKind ||
              meta.splitSourceExpr || meta.matchSourceExpr || meta.execSourceExpr ||
              meta.replaceSourceExpr || meta.jsonSourceExpr) {
            derivedBySym.set(sn, null);
            return null;
          }
          revSteps.push({ prop: meta.prop, jsonEncoded: !!meta.jsonEncoded });
          cur = meta.parent;
        }
        if (!cur || !ac.symToIdx.has(cur) || GEN.isInstance(ctx, cur) || GEN.isMutatedSym(ctx, cur)) {
          derivedBySym.set(sn, null);
          return null;
        }
        const spec = {
          placeholder: '$ALPHA_D_' + derivedSpecs.length + '$',
          rootIdx: ac.symToIdx.get(cur),
          steps: revSteps.reverse(),
        };
        derivedSpecs.push(spec);
        derivedBySym.set(sn, spec);
        return spec;
      };
      // Classify a Formula for alpha output substitution:
      //  0 = mentions no alpha-dependent symbol (no rename needed)
      //  1 = mentions alpha symbols (direct or pure field-derived children),
      //      with no foreign symbols mixed into the same formula
      // -1 = mentions non-field derived or mixed symbols that cannot be closed-renamed
      const classifyFormAlpha = (f) => {
        if (!f || !f.sorts) return 0;
        let hasDirect = false;
        let hasForeign = false;
        for (const sn in f.sorts) {
          if (ac.symSet.has(sn)) hasDirect = true;
          else if (symDepAlpha(sn)) {
            if (resolveDerivedAlpha(sn)) hasDirect = true;
            else return -1;
          } else hasForeign = true;
        }
        const sub = (pair) => {
          if (!pair) return 0;
          const rh = classifyFormAlpha(pair.haystack);
          if (rh === -1) return -1;
          const rn = classifyFormAlpha(pair.needle);
          if (rn === -1) return -1;
          return (rh === 1 || rn === 1) ? 1 : 0;
        };
        const s1 = sub(f._indexOfZero);
        if (s1 === -1) return -1;
        const s2 = sub(f._lastIndexOfZero);
        if (s2 === -1) return -1;
        if (hasDirect || s1 === 1 || s2 === 1) {
          return hasForeign ? -1 : 1;
        }
        return 0;
      };
      const seenVal = new Set();
      const valLeaksAlpha = (root) => {
        if (!root || root.kind === D.V.BOTTOM) return false;
        const st = [root];
        while (st.length > 0) {
          const v = st.pop();
          if (!v || v.kind === D.V.BOTTOM || seenVal.has(v)) continue;
          seenVal.add(v);
          if (v.formula && formLeaksAlpha(v.formula)) return true;
          if (v._keySourceSym && symDepAlpha(v._keySourceSym)) return true;
          if (v.refinedProps) {
            for (const rk in v.refinedProps) if (valLeaksAlpha(v.refinedProps[rk])) return true;
          }
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
            for (let i = 0; i < v.variants.length; i++) if (v.variants[i]) st.push(v.variants[i]);
          } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
            for (let i = 0; i < v.captures.length; i++) {
              const cv = v.captures[i] && v.captures[i].value;
              if (cv) st.push(cv);
            }
          } else if (v.kind === D.V.OPAQUE) {
            if (v.resolutionValue) st.push(v.resolutionValue);
            if (v.rejectionValue) st.push(v.rejectionValue);
          }
        }
        return false;
      };
      const classifyValAlpha = (root) => {
        if (!root || root.kind === D.V.BOTTOM) return 0;
        let status = 0;
        const seen = new Set();
        const st = [root];
        while (st.length > 0) {
          const v = st.pop();
          if (!v || v.kind === D.V.BOTTOM || seen.has(v)) continue;
          seen.add(v);
          if (v._keySourceSym && symDepAlpha(v._keySourceSym)) return -1;
          if (v.refinedProps) {
            for (const rk in v.refinedProps) {
              if (valLeaksAlpha(v.refinedProps[rk])) return -1;
            }
          }
          if (v.formula) {
            const fc = classifyFormAlpha(v.formula);
            if (fc === -1) return -1;
            if (fc === 1) status = 1;
          }
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
            for (let i = 0; i < v.variants.length; i++) if (v.variants[i]) st.push(v.variants[i]);
          } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
            for (let i = 0; i < v.captures.length; i++) {
              const cv = v.captures[i] && v.captures[i].value;
              if (cv && valLeaksAlpha(cv)) return -1;
            }
          } else if (v.kind === D.V.OPAQUE) {
            if (v.resolutionValue && valLeaksAlpha(v.resolutionValue)) return -1;
            if (v.rejectionValue && valLeaksAlpha(v.rejectionValue)) return -1;
          }
        }
        return status;
      };
      const classifyPatchAlpha = (patch) => {
        if (!patch) return 0;
        let status = 0;
        for (const cell of patch.values()) {
          if (!cell) continue;
          for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
            const m = cell[D.CELL_VALUE_MAPS[mi]];
            if (!m) continue;
            for (const fk in m) {
              const cs = classifyValAlpha(m[fk]);
              if (cs === -1) return -1;
              if (cs === 1) status = 1;
            }
          }
        }
        return status;
      };
      const classifyFieldPatchAlpha = (fPatch) => {
        if (!fPatch) return 0;
        let status = 0;
        for (const delta of fPatch.values()) {
          if (!delta || !delta.entries) continue;
          for (let ei = 0; ei < delta.entries.length; ei++) {
            if (delta.entries[ei].hasVal) {
              const cs = classifyValAlpha(delta.entries[ei].val);
              if (cs === -1) return -1;
              if (cs === 1) status = 1;
            }
          }
        }
        return status;
      };
      let blocked = formLeaksAlpha(cacheEntry.exitPath) ||
        formLeaksAlpha(cacheEntry.thrownPath) ||
        formLeaksAlpha(cacheEntry.thrownPathDelta);
      if (!blocked && freshEnvSnapshot) {
        for (const sk in freshEnvSnapshot) {
          if (valLeaksAlpha(freshEnvSnapshot[sk])) { blocked = true; break; }
        }
      }
      if (blocked) return;
      const tvStatus = classifyValAlpha(cacheEntry.thrownValue);
      if (tvStatus === -1) return;
      const tpStatus = classifyPatchAlpha(thrownPatch);
      if (tpStatus === -1) return;
      const tfpStatus = classifyFieldPatchAlpha(thrownFieldPatch);
      if (tfpStatus === -1) return;
      const thrownNeedRename = (tvStatus === 1 || tpStatus === 1 || tfpStatus === 1);
      const wpStatus = classifyPatchAlpha(writtenPatch);
      if (wpStatus === -1) return;
      const wfpStatus = classifyFieldPatchAlpha(writtenFieldPatch);
      if (wfpStatus === -1) return;
      let patchNeedRename = (wpStatus === 1 || wfpStatus === 1);
      const retStatus = classifyValAlpha(cacheEntry.returnValue);
      if (retStatus === -1) return;
      let splitNeedRename = false;
      if (splitSummaries) {
        for (let bi = 0; bi < splitSummaries.length; bi++) {
          const sb = splitSummaries[bi];
          const sbp = classifyPatchAlpha(sb.writtenPatch);
          if (sbp === -1) return;
          const sbfp = classifyFieldPatchAlpha(sb.writtenFieldPatch);
          if (sbfp === -1) return;
          if (sbp === 1 || sbfp === 1) patchNeedRename = true;
          if (!sb.hasCleanDelta && formLeaksAlpha(sb.absPath)) return;
          const sv = classifyValAlpha(sb.value);
          if (sv === -1) return;
          const sp0 = sb.param0 ? classifyValAlpha(sb.param0) : 0;
          if (sp0 === -1) return;
          const spd = sb.pathDelta ? classifyFormAlpha(sb.pathDelta) : 0;
          if (spd === -1) return;
          if (sv === 1 || sp0 === 1 || spd === 1) splitNeedRename = true;
          if (Array.isArray(sb.paramNarrowings)) {
            for (let pi = 0; pi < sb.paramNarrowings.length; pi++) {
              const spn = classifyValAlpha(sb.paramNarrowings[pi].val);
              if (spn === -1) return;
              if (spn === 1) splitNeedRename = true;
            }
          }
        }
      }
      let alphaTestedSyms = testedSymsForEntry;
      let testedAlphaIndices = null;
      if (testedSymsForEntry && testedSymsForEntry.size > 0) {
        let anyAlphaTested = false;
        for (const sn of testedSymsForEntry) {
          if (ac.symToIdx.has(sn)) { anyAlphaTested = true; break; }
        }
        if (anyAlphaTested) {
          const nonAlpha = new Set();
          testedAlphaIndices = [];
          for (const sn of testedSymsForEntry) {
            const aIdx = ac.symToIdx.get(sn);
            if (aIdx !== undefined) testedAlphaIndices.push(aIdx);
            else nonAlpha.add(sn);
          }
          alphaTestedSyms = nonAlpha.size > 0 ? nonAlpha : null;
        }
      }
      let nextRet = cacheEntry.returnValue;
      let nextWP = cacheEntry.writtenPatch;
      let nextWFP = cacheEntry.writtenFieldPatch;
      let nextTV = cacheEntry.thrownValue;
      let nextTP = cacheEntry.thrownPatch;
      let nextTFP = cacheEntry.thrownFieldPatch;
      let nextSplits = cacheEntry.splitSummaries;
      if (retStatus === 1 || splitNeedRename || patchNeedRename || thrownNeedRename) {
        const fwdMap = new Map();
        for (let ai = 0; ai < ac.idxToSym.length; ai++) {
          fwdMap.set(ac.idxToSym[ai], '$ALPHA_' + ai + '$');
        }
        for (const [sn, spec] of derivedBySym) {
          if (spec) fwdMap.set(sn, spec.placeholder);
        }
        if (retStatus === 1) nextRet = renameValFormulas(cacheEntry.returnValue, fwdMap, false, ctx.typeDB);
        if (patchNeedRename) {
          nextWP = renamePatchFormulas(cacheEntry.writtenPatch, fwdMap, ctx.typeDB);
          nextWFP = renameFieldPatchFormulas(cacheEntry.writtenFieldPatch, fwdMap, ctx.typeDB);
        }
        if (thrownNeedRename) {
          if (tvStatus === 1) nextTV = renameValFormulas(cacheEntry.thrownValue, fwdMap, false, ctx.typeDB);
          if (tpStatus === 1) nextTP = renamePatchFormulas(cacheEntry.thrownPatch, fwdMap, ctx.typeDB);
          if (tfpStatus === 1) nextTFP = renameFieldPatchFormulas(cacheEntry.thrownFieldPatch, fwdMap, ctx.typeDB);
        }
        if ((splitNeedRename || patchNeedRename) && Array.isArray(cacheEntry.splitSummaries)) {
          nextSplits = cacheEntry.splitSummaries.map((sb) => {
            let nextPn = sb.paramNarrowings;
            if (splitNeedRename && Array.isArray(sb.paramNarrowings)) {
              nextPn = sb.paramNarrowings.map(pn => ({ pi: pn.pi, val: renameValFormulas(pn.val, fwdMap, false, ctx.typeDB) }));
            }
            return Object.assign({}, sb, {
              value: splitNeedRename ? renameValFormulas(sb.value, fwdMap, false, ctx.typeDB) : sb.value,
              param0: (splitNeedRename && sb.param0) ? renameValFormulas(sb.param0, fwdMap, false, ctx.typeDB) : sb.param0,
              pathDelta: (splitNeedRename && sb.pathDelta) ? SMT.renameSymbols(sb.pathDelta, fwdMap) : sb.pathDelta,
              paramNarrowings: nextPn,
              writtenPatch: patchNeedRename ? renamePatchFormulas(sb.writtenPatch, fwdMap, ctx.typeDB) : sb.writtenPatch,
              writtenFieldPatch: patchNeedRename ? renameFieldPatchFormulas(sb.writtenFieldPatch, fwdMap, ctx.typeDB) : sb.writtenFieldPatch,
            });
          });
        }
      }
      const needClone = alphaTestedSyms !== testedSymsForEntry || !!testedAlphaIndices ||
        retStatus === 1 || splitNeedRename || patchNeedRename || thrownNeedRename;
      const alphaEntry = needClone
        ? Object.assign({}, cacheEntry, {
            returnValue: nextRet,
            writtenPatch: nextWP,
            writtenFieldPatch: nextWFP,
            thrownValue: nextTV,
            thrownPatch: nextTP,
            thrownFieldPatch: nextTFP,
            splitSummaries: nextSplits,
            alphaRetRenamed: retStatus === 1,
            alphaSplitRenamed: splitNeedRename,
            alphaPatchRenamed: patchNeedRename,
            alphaThrownRenamed: thrownNeedRename,
            alphaDerivedSpecs: derivedSpecs.length > 0 ? derivedSpecs : null,
            testedSyms: alphaTestedSyms,
            testedAlphaIndices,
          })
        : cacheEntry;
      if (allowPure && ac.pureKey) {
        const apk = (anyPathAllowed && ac.pureAnyPKey) ? ac.pureAnyPKey : ac.pureKey;
        storeMapSlot(storeTargetMap, apk, alphaEntry, !!(alphaTestedSyms || needListSlot));
      }
      if (allowFp && readSnap) {
        const afpKey = anyPathAllowed
          ? (siteFreeEntry ? ac.fpAnyPBaseKey : ac.fpAnyPSiteKey)
          : (siteFreeEntry ? ac.fpBaseKey : ac.fpSiteKey);
        storeFpBucket(storeTargetMap, afpKey, alphaEntry, readSnap);
      }
      calleeFn._hasAlphaCache = true;
    };
    if (!exactNoOpFlowReplay && (isPureStore || (canFpCache && readSnap))) {
      tryStoreAlpha(getAlphaCanon(), isPureStore, !!(canFpCache && readSnap));
      // Dead / unread parameter masking: when reached blocks of this walk
      // never read one or more formal parameters (or extra trailing args)
      // and `arguments` / direct `eval` / rest params are absent, record
      // the exact used-parameter mask so subsequent calls differing only
      // in unread arguments hit this summary directly.
      if (canParamMask && calleeResult && !calleeResult.partial &&
          calleeResult.blockVariants && calleeFn._blockBodyUse) {
        const params = calleeFn.params;
        const nParams = params.length;
        const usedBits = new Uint8Array(nParams);
        const paramRegToIdx = new Map();
        for (let pi = 0; pi < nParams; pi++) {
          const pr = params[pi];
          if (typeof pr === 'string') paramRegToIdx.set(pr, pi);
          if ((freshParamTruth && freshParamTruth[pi] != null) ||
              (freshParamAddedSan && freshParamAddedSan[pi])) {
            usedBits[pi] = 1;
          }
        }
        if (Array.isArray(splitSummaries)) {
          for (let si = 0; si < splitSummaries.length; si++) {
            const sb = splitSummaries[si];
            if (!sb) continue;
            if (sb.param0 && nParams > 0) usedBits[0] = 1;
            if (Array.isArray(sb.paramNarrowings)) {
              for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
                const pn = sb.paramNarrowings[ni];
                if (pn && typeof pn.pi === 'number' && pn.pi >= 0 && pn.pi < nParams) {
                  usedBits[pn.pi] = 1;
                }
              }
            }
          }
        }
        if (freshEnvSnapshot && calleeFn._finalSlotRegs) {
          for (const sk in freshEnvSnapshot) {
            const pi = paramRegToIdx.get(calleeFn._finalSlotRegs[sk]);
            if (pi !== undefined) usedBits[pi] = 1;
          }
        }
        if (Array.isArray(calleeFn.returns)) {
          for (let ri = 0; ri < calleeFn.returns.length; ri++) {
            const pi = paramRegToIdx.get(calleeFn.returns[ri]);
            if (pi !== undefined) usedBits[pi] = 1;
          }
        }
        const bvMap = calleeResult.blockVariants;
        const takenEdges = calleeResult.takenEdges || null;
        const bodyUseMap = calleeFn._blockBodyUse;
        const blockPhisMap = calleeFn._blockPhis;
        for (const [bid, vars] of bvMap) {
          if (!vars || vars.length === 0) continue;
          const bu = bodyUseMap.get(bid);
          if (bu && bu.size > 0) {
            for (let pi = 0; pi < nParams; pi++) {
              if (!usedBits[pi] && bu.has(params[pi])) usedBits[pi] = 1;
            }
          }
          const phis = blockPhisMap && blockPhisMap.get(bid);
          if (phis && phis.length > 0) {
            for (let fi = 0; fi < phis.length; fi++) {
              const incList = phis[fi].incoming;
              if (!incList) continue;
              for (let ii = 0; ii < incList.length; ii++) {
                const inc = incList[ii];
                const edgeTaken = takenEdges ? takenEdges.has(inc.pred + '\0' + bid) : bvMap.has(inc.pred);
                if (inc && typeof inc.value === 'string' && edgeTaken) {
                  const pi = paramRegToIdx.get(inc.value);
                  if (pi !== undefined) usedBits[pi] = 1;
                }
              }
            }
          }
        }
        let maskStr = '';
        let hasNewZero = false;
        for (let pi = 0; pi < nParams; pi++) {
          if (usedBits[pi]) maskStr += '1';
          else {
            maskStr += '0';
            if (!(staticUsedParams && pi < staticUsedParams.length && !staticUsedParams[pi])) {
              hasNewZero = true;
            }
          }
        }
        if (hasNewZero || recFpParts.extraArgsPart.length > 0) {
          if (!calleeFn._usedParamMasks) calleeFn._usedParamMasks = new Set();
          calleeFn._usedParamMasks.add(maskStr);
          const mArgsFp = buildMaskedArgsFp(maskStr);
          const mEp = buildMaskedEpochKey(maskStr);
          let maskedPureOk = effHeapClean && !cachedExitDynIdx && !extraArgsTag && !returnsObjRef && !slotReadSnap && !splitHasHeapOrSiteRef &&
            !eff.readsGlobalHeap && !ctx.tamper.builtinProtoTouched &&
            (noThisSafe || !valueHasHeapHandle(thisValue));
          if (maskedPureOk) {
            for (let pi = 0; pi < nParams; pi++) {
              if (usedBits[pi] && valueHasHeapHandle(D.getReg(calleeInit, params[pi]))) {
                maskedPureOk = false;
                break;
              }
            }
          }
          if (maskedPureOk && closureCaptures) {
            for (let ci = 0; ci < closureCaptures.length; ci++) {
              const c = closureCaptures[ci];
              if (c && c.innerReg != null && valueHasHeapHandle(D.getReg(calleeInit, c.innerReg))) {
                maskedPureOk = false;
                break;
              }
            }
          }
          if (maskedPureOk) {
            const mpKey = anyPathAllowed
              ? ('mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp)
              : ('mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp);
            storeMapSlot(storeTargetMap, mpKey, cacheEntry, !!(testedSymsForEntry || needListSlot));
          } else if (canFpCache && readSnap) {
            const siteSfx = '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
            const mFpBase = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp;
            const mFpAnyP = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp;
            const mFpKey = anyPathAllowed
              ? (siteFreeEntry ? mFpAnyP : (mFpAnyP + siteSfx))
              : (siteFreeEntry ? mFpBase : (mFpBase + siteSfx));
            storeFpBucket(storeTargetMap, mFpKey, cacheEntry, readSnap);
          }
          tryStoreAlpha(
            buildAlphaCanonFor(maskStr, maskedPureOk, mEp),
            maskedPureOk,
            !maskedPureOk && !!(canFpCache && readSnap)
          );
        }
      }
    }
    } else if (ctx.profiler) {
      profilerRecordSummaryStoreSkip(ctx.profiler, calleeFn, skipSplitStoreReason || 'skipSplitStore');
    }
  } else if (ctx.profiler) {
    const reason = !cacheAllowed ? 'ineligible'
      : (!ancestorCutoffsClean && !passCacheStoreRf) ? 'multiAncestorCutoff'
      : (dynIdxBypassCache || calleeHitEntryDynIdx) ? 'dynIdxBypass'
      : exitDynBlocksCache ? 'exitDynIdx'
      : !(calleeResult && calleeResult.exitState) ? 'noExitState'
      : flowsAfter !== flowsBefore ? 'flowsEmitted'
      : 'other';
    profilerRecordSummaryStoreSkip(ctx.profiler, calleeFn, reason);
  }
}

module.exports = Object.freeze({
  storeCallSummary,
  promoteConvergedPassCache,
});
