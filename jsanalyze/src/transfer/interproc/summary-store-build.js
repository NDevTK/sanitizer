// transfer/interproc/summary-store-build.js — pure pre-store summary builders
// for discriminated exit splits, field-granular fingerprint snapshots & write
// patches, projected-path invariance checking, and ctx side-effect deltas.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const {
  isValidParamNarrowing,
  paramSplitFp,
  paramCallabilityTag,
} = require('./recursion-helpers.js');
const { filterRebindableExitDynIdx } = require('./alpha-canon.js');
const { stripCallerScopedKeyTags } = require('./param-remap.js');

// Cross-call-site caching is alias-safe whenever the callee does not
// return an ObjectRef, Closure, DOM cell, or Promise resolution/rejection
// payload referencing call-site-scoped state (factory functions still
// cache per-call-site via siteCacheKey).
function hasCallScopedRef(root) {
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
}

// Cache discriminated exit-split predicates/helpers:
//   - Pure splits (`heapClean && !returnsObjRef`) cache site-independently.
//   - Heap-mutating / site-allocating splits (including guards that may
//     throw freshly allocated Error/site-local objects without mutating
//     pre-existing caller-reachable heap cells) cache site-specifically
//     via per-bucket `writtenPatch` + `thrownPatch` whenever `canFpCacheBase` holds.
function buildExitSplitSummaries(args, opts) {
  const {
    isEmptyOverlayOver,
    calleeFn,
    calleeInit,
    calleeReadLog,
    calleeResult,
    calleeThisDynKey,
    callerPath,
    cbsAfter,
    cbsBefore,
    closureCaptures,
    ctx,
    effectiveArgs,
    entryDynEntryByKey,
    freshEnvSnapshot,
    freshHasThrown,
    hasParamCallabilitySplit,
    loc,
    rawPreCallHeap,
    splitChangedParamIndices,
    splitDiscPropPairs,
    state,
  } = args;
  const {
    deltaKeysFor,
    heapClean,
    effThrownClean,
    freshStrengthenedPath,
    returnsObjRef,
    canFpCacheBase,
  } = opts;

  let splitSummaries = null;
  let splitAllCleanDelta = false;
  let splitHasHeapOrSiteRef = false;
  let splitHasDynIdx = false;
  let skipSplitStore = false;
  let skipSplitStoreReason = null;
  const splitExtraFpKeys = new Set();

  const evs = calleeResult.exitVariants;
  const ervs = calleeResult.exitVariantReturns;
  const pureSplitEligible = heapClean && !returnsObjRef && !freshStrengthenedPath && effThrownClean && !freshEnvSnapshot;
  const siteSplitEligible = canFpCacheBase;
  const throwBlocksSplit = (freshHasThrown || calleeResult.mayThrow) && (
    calleeResult.alwaysThrows ||
    (!effThrownClean && !siteSplitEligible)
  );
  if ((!pureSplitEligible && !siteSplitEligible) ||
      throwBlocksSplit ||
      cbsAfter !== cbsBefore ||
      !Array.isArray(evs) || !Array.isArray(ervs) || evs.length !== ervs.length || evs.length < 2) {
    skipSplitStore = true;
    skipSplitStoreReason = (!pureSplitEligible && !siteSplitEligible) ? 'split:notFpEligible'
      : throwBlocksSplit ? 'split:throwDirty'
      : cbsAfter !== cbsBefore ? 'split:callbacks'
      : 'split:noVariants';
  } else {
    if (freshEnvSnapshot) splitHasHeapOrSiteRef = true;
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
      let evExitDynIdx = null;
      if (ev.dynIdx) {
        evExitDynIdx = filterRebindableExitDynIdx(ev.dynIdx, calleeFn, calleeThisDynKey, entryDynEntryByKey);
        if (evExitDynIdx) {
          if (!siteSplitEligible) { allEvOk = false; break; }
          splitHasHeapOrSiteRef = true;
        }
      }
      const vv = ervs[vi] || D.concrete(undefined, undefined, loc);
      if (hasCallScopedRef(vv)) {
        if (!siteSplitEligible) { allEvOk = false; break; }
        splitHasHeapOrSiteRef = true;
      }
      let vEnvSnap = null;
      if (freshEnvSnapshot && calleeFn._finalSlotRegs) {
        for (const sk in freshEnvSnapshot) {
          const reg = calleeFn._finalSlotRegs[sk];
          if (reg == null) continue;
          const sv = D.getReg(ev, reg);
          if (sv && sv.kind !== D.V.BOTTOM) {
            if (!vEnvSnap) vEnvSnap = Object.create(null);
            vEnvSnap[sk] = sv;
          }
        }
      }
      let pNarrow = null;
      let cNarrow = null;
      let pKey = '';
      if (calleeFn.params && calleeFn.params.length > 0 && effectiveArgs) {
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (pi === calleeFn.restParamIndex) continue;
          const origArg = effectiveArgs[pi];
          if (!origArg) continue;
          const evParam = D.getReg(ev, calleeFn.params[pi]);
          if (isValidParamNarrowing(evParam, origArg, ev.heap, ctx.typeDB)) {
            if (!pNarrow) pNarrow = new Map();
            pNarrow.set(pi, stripCallerScopedKeyTags(evParam));
          }
        }
      }
      if (Array.isArray(closureCaptures) && closureCaptures.length > 0 && calleeInit) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (!cap || cap.innerReg == null || !cap.slotKey) continue;
          const origCap = D.getReg(calleeInit, cap.innerReg);
          if (!origCap) continue;
          const evCap = D.getReg(ev, cap.innerReg);
          if (isValidParamNarrowing(evCap, origCap, ev.heap, ctx.typeDB)) {
            if (!cNarrow) cNarrow = new Map();
            cNarrow.set(cap.slotKey, stripCallerScopedKeyTags(evCap));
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
          splitParam0 = stripCallerScopedKeyTags(p0);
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
          let pSan = '';
          if (pv && pv.sanitizedFor && pv.sanitizedFor.size > 0) {
            pSan = Array.from(pv.sanitizedFor).sort().join(',');
          } else if (pv && pv.kind === D.V.DISJUNCT && Array.isArray(pv.variants)) {
            const vs = [];
            for (let vi2 = 0; vi2 < pv.variants.length; vi2++) {
              const u = pv.variants[vi2];
              if (u && u.sanitizedFor && u.sanitizedFor.size > 0) {
                vs.push((u.typeName || u.kind) + ':' + Array.from(u.sanitizedFor).sort().join(','));
              }
            }
            if (vs.length > 0) pSan = vs.sort().join(';');
          }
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
      if (cNarrow) {
        for (const [sk, cv] of cNarrow) {
          pKey += '|c:' + sk + '=' + paramSplitFp(cv);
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
      let dKey = '';
      if (evExitDynIdx) {
        const dp = [];
        for (const dk in evExitDynIdx) {
          const de = evExitDynIdx[dk];
          dp.push(dk + '=' + (de.specialOnly ? 'S' : D.valueFingerprint(de.val, true)));
        }
        if (dp.length > 1) dp.sort();
        dKey = dp.join(';');
      }
      const bk = retKey + '\x01' + retLbl + '\x01' + retSan + '\x01' + retForm + '\x01' + pKey + '\x01' + oKey + '\x01' + dKey;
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
        if (evExitDynIdx || prev.exitDynIdx) {
          prev.exitDynIdx = D.joinDynIdx(prev.exitDynIdx, evExitDynIdx, ctx.typeDB);
        }
        if (vEnvSnap) {
          if (!prev.envSnapshot) {
            prev.envSnapshot = Object.assign(Object.create(null), vEnvSnap);
          } else {
            for (const sk in vEnvSnap) {
              prev.envSnapshot[sk] = prev.envSnapshot[sk]
                ? D.join(prev.envSnapshot[sk], vEnvSnap[sk], ctx.typeDB)
                : vEnvSnap[sk];
            }
          }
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
        if (prev.cNarrow) {
          for (const [sk, cv] of prev.cNarrow) {
            const nv = cNarrow ? cNarrow.get(sk) : null;
            if (!nv) prev.cNarrow.delete(sk);
            else if (nv !== cv) prev.cNarrow.set(sk, D.join(cv, nv, ctx.typeDB));
          }
          if (prev.cNarrow.size === 0) prev.cNarrow = null;
        }
      } else {
        bMap.set(bk, buckets.length);
        buckets.push({
          value: vv,
          path: ev.path || null,
          param0: splitParam0,
          pNarrow,
          cNarrow,
          heap: evHasHeap ? rawVh : null,
          envSnapshot: vEnvSnap,
          exitDynIdx: evExitDynIdx,
        });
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
        let capNarrowings = null;
        if (b.cNarrow && b.cNarrow.size > 0) {
          capNarrowings = [];
          for (const [slotKey, val] of b.cNarrow) capNarrowings.push({ slotKey, val });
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
        const bExitDynIdx = b.exitDynIdx || null;
        if (bExitDynIdx) splitHasDynIdx = true;
        splitSummaries[bi] = {
          value: b.value,
          param0: b.param0,
          hasCleanDelta: dRes.ok,
          pathDelta: dRes.ok ? dRes.delta : null,
          absPath: dRes.ok ? null : b.path,
          paramNarrowings,
          capNarrowings,
          writtenPatch: bWrittenPatch,
          freshWriteKeys: bFreshWriteKeys,
          deletedKeys: bDeletedKeys,
          envSnapshot: b.envSnapshot || null,
          exitDynIdx: bExitDynIdx,
        };
      }
    }
  }

  return {
    splitSummaries,
    splitAllCleanDelta,
    splitHasHeapOrSiteRef,
    splitHasDynIdx,
    skipSplitStore,
    skipSplitStoreReason,
    splitExtraFpKeys,
  };
}

// Build fingerprint-keyed heap read snapshots (full-cell and field-granular)
// together with exit/thrown cell & field-delta write patches.
function buildFpSnapshotsAndPatches(opts) {
  const {
    ctx,
    rawPreCallHeap,
    rawExitHeap,
    rawThrownHeap,
    calleeReadLog,
    calleeDeadGcObjIds,
    splitExtraFpKeys,
    writtenHeapKeys,
    localAllocOnly,
    effThrownClean,
    thrownHeapKeys,
    thrownLocalAllocOnly,
    alwaysThrows,
    freshHasThrown,
    splitSummaries,
    preEp,
    valHasRefinedProps,
    readCellHasRefinedProps: initRefinedProps,
  } = opts;

  let readCellHasRefinedProps = initRefinedProps;
  let writtenPatch = null;
  let freshWriteKeys = null;
  let writtenFieldPatch = null;
  let deletedKeys = null;
  let thrownPatch = null;
  let freshThrownWriteKeys = null;
  let thrownFieldPatch = null;
  let freshDeadGcKeys = null;

  const rlFreshAllocs = calleeReadLog && calleeReadLog._freshAllocs;
  const calleeDeadGcSet = (calleeDeadGcObjIds && calleeDeadGcObjIds.length > 0)
    ? new Set(calleeDeadGcObjIds)
    : null;
  const fpKeys = new Set(calleeReadLog);
  if (splitExtraFpKeys) {
    for (const sk of splitExtraFpKeys) fpKeys.add(sk);
  }
  // Only promote keys out of `readSnap` when:
  //   1. `isCalleeDeadGcFresh(k)`: `k` was already proven dead-garbage during
  //      this call (so `calleeDeadGcObjIds` already carries `k` with zero new
  //      BFS checks added to the summary entry), OR
  //   2. strictly non-escaping local temporary (`preHeap[k] === undefined` and
  //      absent from both `writtenPatch` and `thrownPatch`, so subsequent calls
  //      hit the O(1) absent fast-path in `mutCountOk` without BFS scans).
  // Escaping first-time allocations (`writtenPatch.has(k)` when absent in
  // `rawPreCallHeap`) stay in `readSnap` so Call #2 weak-joins and caches an
  // O(1)-hit live-cell summary instead of burning full-heap BFS scans on
  // Call #1's entry.
  const isEligibleFreshKey = (k) =>
    !!(rlFreshAllocs && rlFreshAllocs.has(k)) &&
    !(splitExtraFpKeys && splitExtraFpKeys.has(k)) &&
    !k.startsWith('builtin:') && !k.startsWith('dom:') && !k.startsWith('env:') &&
    k.indexOf('#r') === -1 && k.indexOf('#init') === -1;
  const isCalleeDeadGcFresh = (k) =>
    isEligibleFreshKey(k) && !!(calleeDeadGcSet && calleeDeadGcSet.has(k));
  const isFreshWriteOnly = (k) =>
    D.overlayGetRaw(rawPreCallHeap, k) === undefined &&
    !(calleeReadLog && calleeReadLog.has(k)) &&
    !(splitExtraFpKeys && splitExtraFpKeys.has(k)) &&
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
        } else if (isCalleeDeadGcFresh(wk)) {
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
        } else if (isCalleeDeadGcFresh(tk)) {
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
  const rlUwWrites = calleeReadLog && calleeReadLog._uwWrites;
  const hasUwWrites = !!(rlUwWrites && rlUwWrites.size > 0);
  if (hasUwWrites) fpKeys.add('dom:__untracked_writes__');
  const snapKeys = [];
  for (const rk of fpKeys) {
    if (!(deletedKeys && deletedKeys.indexOf(rk) !== -1)) {
      if (isCalleeDeadGcFresh(rk)) {
        continue;
      }
      if (isEligibleFreshKey(rk) &&
          D.overlayGetRaw(rawPreCallHeap, rk) === undefined &&
          !(writtenPatch && writtenPatch.has(rk)) &&
          !(thrownPatch && thrownPatch.has(rk))) {
        if (!freshDeadGcKeys) freshDeadGcKeys = new Set();
        freshDeadGcKeys.add(rk);
        continue;
      }
    }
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
  const fullSnapMasks = [];
  let anyNonAllFullMask = false;
  const fieldSnapArr = [];
  let uwReadSnap = null;
  const rlFull = calleeReadLog && calleeReadLog._full;
  const rlFields = calleeReadLog && calleeReadLog._fields;
  const rlAux = calleeReadLog && calleeReadLog._auxMeta;
  const rlUwQueries = calleeReadLog && calleeReadLog._uwQueries;
  for (let ki = 0; ki < snapKeys.length; ki++) {
    const rk = snapKeys[ki];
    const rc = D.overlayGetRaw(rawPreCallHeap, rk);
    if (rk === 'dom:__untracked_writes__' && rlFull && !rlFull.has(rk) &&
        !(rlFields && rlFields.has(rk)) &&
        ((rlUwQueries && rlUwQueries.length > 0) || hasUwWrites) &&
        !(deletedKeys && deletedKeys.indexOf(rk) !== -1)) {
      let ok = true;
      let wDelta = null;
      let tDelta = null;
      let sbDeltas = null;
      const normalTouched = !!(writtenPatch && writtenPatch.has(rk));
      if (normalTouched || (hasUwWrites && !alwaysThrows)) {
        if (!hasUwWrites) {
          ok = false;
        } else {
          const exitPost = normalTouched ? writtenPatch.get(rk) : (rawExitHeap ? D.overlayGetRaw(rawExitHeap, rk) : rc);
          wDelta = D.buildUwWriteDelta(rc, exitPost, rlUwWrites);
          if (!wDelta) ok = false;
        }
      }
      const thrownTouched = !!(thrownPatch && thrownPatch.has(rk));
      if (ok && (thrownTouched || (hasUwWrites && freshHasThrown && rawThrownHeap))) {
        if (!hasUwWrites) {
          ok = false;
        } else {
          const thrownPost = thrownTouched ? thrownPatch.get(rk) : D.overlayGetRaw(rawThrownHeap, rk);
          tDelta = D.buildUwWriteDelta(rc, thrownPost, rlUwWrites);
          if (!tDelta) ok = false;
        }
      }
      if (ok && splitSummaries) {
        for (let bi = 0; bi < splitSummaries.length; bi++) {
          const sb = splitSummaries[bi];
          if (sb.deletedKeys && sb.deletedKeys.indexOf(rk) !== -1) { ok = false; break; }
          const sbTouched = !!(sb.writtenPatch && sb.writtenPatch.has(rk));
          if (sbTouched || hasUwWrites) {
            if (!hasUwWrites) { ok = false; break; }
            const sbPost = sbTouched ? sb.writtenPatch.get(rk) : rc;
            const sd = D.buildUwWriteDelta(rc, sbPost, rlUwWrites);
            if (!sd) { ok = false; break; }
            if (!sbDeltas) sbDeltas = [];
            sbDeltas.push({ sb, delta: sd, hadPatch: sbTouched });
          }
        }
      }
      if (ok) {
        if (rlUwQueries && rlUwQueries.length > 0) {
          if (rc && !readCellHasRefinedProps && ctx.gens.hasRefinements && rc.fields) {
            for (const fk in rc.fields) {
              if (valHasRefinedProps(rc.fields[fk], preEp.mutCount)) {
                readCellHasRefinedProps = true;
                break;
              }
            }
          }
          uwReadSnap = { cell: rc || null, queries: Object.freeze(rlUwQueries.slice()) };
        }
        if (wDelta) {
          if (writtenPatch) writtenPatch.delete(rk);
          if (wDelta.entries.length > 0) {
            if (!writtenFieldPatch) writtenFieldPatch = new Map();
            writtenFieldPatch.set(rk, wDelta);
          }
        }
        if (tDelta) {
          if (thrownPatch) thrownPatch.delete(rk);
          if (tDelta.entries.length > 0) {
            if (!thrownFieldPatch) thrownFieldPatch = new Map();
            thrownFieldPatch.set(rk, tDelta);
          }
        }
        if (sbDeltas) {
          for (let si2 = 0; si2 < sbDeltas.length; si2++) {
            const { sb, delta, hadPatch } = sbDeltas[si2];
            if (hadPatch && sb.writtenPatch) sb.writtenPatch.delete(rk);
            if (delta.entries.length > 0) {
              if (!sb.writtenFieldPatch) sb.writtenFieldPatch = new Map();
              sb.writtenFieldPatch.set(rk, delta);
            }
          }
        }
        continue;
      }
    }
    let useFieldGranular = false;
    let fieldNames = null;
    let wDelta = null;
    let tDelta = null;
    let sbDeltas = null;
    if (rlFull && rlFields && !rlFull.has(rk) && rc &&
        (rc.kind === 'Object' || rc.kind === 'object' || rc.kind === 'Array' ||
         rc.kind === 'Function' || rc.kind === 'Env' || rc.kind === 'Class' ||
         rc.kind === 'Arguments' || rc.kind === 'RegExp' ||
         rc.kind === 'ClosureCell' || rc.kind === 'Event') &&
        !(deletedKeys && deletedKeys.indexOf(rk) !== -1)) {
      const rFields = rlFields.get(rk);
      let hasWrite = !!((writtenPatch && writtenPatch.has(rk)) || (thrownPatch && thrownPatch.has(rk)));
      if (!hasWrite && splitSummaries) {
        for (let bi = 0; bi < splitSummaries.length; bi++) {
          const sb = splitSummaries[bi];
          if (sb.writtenPatch && sb.writtenPatch.has(rk)) { hasWrite = true; break; }
        }
      }
      let ok = !!(rFields || hasWrite);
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
        const fSet = rFields ? new Set(rFields) : new Set();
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
      let auxMask = rlAux ? (rlAux.get(rk) || 0) : D.AUX_META_ALL;
      if (wDelta || tDelta || sbDeltas) auxMask |= D.AUX_META_IS_SUMMARY;
      fieldSnapArr.push(rk, rc, fieldNames, auxMask);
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
      // Full-cell replay overwrites the entire cell, so any full-written or
      // deleted cell must pin AUX_META_ALL to avoid clobbering aux metadata
      // (domSubtreeHtml / hasNonWritable) on replay. Read-only full-read cells
      // only depend on the auxMeta bits actually read during the walk.
      let isFullWritten = !!(
        (writtenPatch && writtenPatch.has(rk)) ||
        (thrownPatch && thrownPatch.has(rk)) ||
        (deletedKeys && deletedKeys.indexOf(rk) !== -1)
      );
      if (!isFullWritten && splitSummaries) {
        for (let bi = 0; bi < splitSummaries.length; bi++) {
          const sb = splitSummaries[bi];
          if ((sb.writtenPatch && sb.writtenPatch.has(rk)) ||
              (sb.deletedKeys && sb.deletedKeys.indexOf(rk) !== -1)) {
            isFullWritten = true;
            break;
          }
        }
      }
      const fullAuxMask = isFullWritten ? D.AUX_META_ALL : (rlAux ? (rlAux.get(rk) || 0) : D.AUX_META_ALL);
      if (fullAuxMask !== D.AUX_META_ALL) anyNonAllFullMask = true;
      fullSnapArr.push(rk, rc);
      fullSnapMasks.push(fullAuxMask);
    }
  }

  return {
    readSnap: fullSnapArr,
    readSnapAuxMasks: anyNonAllFullMask ? Uint8Array.from(fullSnapMasks) : null,
    fieldReadSnap: fieldSnapArr.length > 0 ? fieldSnapArr : null,
    uwReadSnap,
    writtenPatch,
    freshWriteKeys,
    writtenFieldPatch,
    deletedKeys,
    thrownPatch,
    freshThrownWriteKeys,
    thrownFieldPatch,
    freshDeadGcKeys,
    readCellHasRefinedProps,
  };
}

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
function checkProjectedPathInvariance(opts) {
  const {
    callerPath,
    freshExitPath,
    calleeResult,
    calleeBranchSyms,
    projectPathKeyForSyms,
    thisValue,
    effectiveArgs,
    slotReadSnap,
    readSnap,
    readSnapAuxMasks,
    fieldReadSnap,
    uwReadSnap,
    writtenPatch,
    writtenFieldPatch,
    thrownPatch,
    thrownFieldPatch,
    thrownPathDelta,
    splitSummaries,
    cachedExitDynIdx,
    requiredEntryDynIdx,
  } = opts;

  let projPathInvariant = false;
  let testedSymsForEntry = null;
  let projPathKeyForEntry = '';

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
          if (requiredEntryDynIdx) {
            for (let ri = 0; ri < requiredEntryDynIdx.length; ri++) {
              const req = requiredEntryDynIdx[ri];
              if (req && req.entry && req.entry.val) dropInputValSyms(req.entry.val);
            }
          }
          if (slotReadSnap) {
            for (let si = 1; si < slotReadSnap.length; si += 2) dropInputValSyms(slotReadSnap[si]);
          }
          if (readSnap && foreignSyms.size > 0) {
            for (let si = 1; si < readSnap.length; si += 2) {
              const rc = readSnap[si];
              if (!rc) continue;
              const auxMask = readSnapAuxMasks ? readSnapAuxMasks[(si - 1) >> 1] : D.AUX_META_ALL;
              const skipDh = !(auxMask & D.AUX_META_DOM_SUBTREE);
              const skipNw = !(auxMask & D.AUX_META_HAS_NON_WRITABLE);
              for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                const mName = D.CELL_VALUE_MAPS[mi];
                const m = rc[mName];
                if (!m) continue;
                for (const fk in m) {
                  if (mName === 'meta' && ((skipDh && (fk === 'domSubtreeHtml' || fk === 'domChildCleared' || fk === 'domSubtreeChildren' || fk === 'domExactChildren' || fk === 'domExactTag')) || (skipNw && fk === 'hasNonWritable'))) {
                    continue;
                  }
                  dropInputValSyms(m[fk]);
                }
              }
              if (foreignSyms.size === 0) break;
            }
          }
          if (fieldReadSnap && foreignSyms.size > 0) {
            for (let fi = 0; fi < fieldReadSnap.length; fi += 4) {
              const rc = fieldReadSnap[fi + 1];
              const fns = fieldReadSnap[fi + 2];
              const auxMask = fieldReadSnap[fi + 3];
              const skipDh = !(auxMask & D.AUX_META_DOM_SUBTREE);
              const skipNw = !(auxMask & D.AUX_META_HAS_NON_WRITABLE);
              if (!rc) continue;
              for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                const mName = D.CELL_VALUE_MAPS[mi];
                const m = rc[mName];
                if (!m) continue;
                if (mName === 'fields') {
                  for (let k = 0; k < fns.length; k++) dropInputValSyms(m[fns[k]]);
                } else {
                  for (const fk in m) {
                    if (mName === 'meta' && ((skipDh && (fk === 'domSubtreeHtml' || fk === 'domChildCleared' || fk === 'domSubtreeChildren' || fk === 'domExactChildren' || fk === 'domExactTag')) || (skipNw && fk === 'hasNonWritable'))) {
                      continue;
                    }
                    dropInputValSyms(m[fk]);
                  }
                }
              }
              if (foreignSyms.size === 0) break;
            }
          }
          if (uwReadSnap && uwReadSnap.cell && foreignSyms.size > 0) {
            const rc = uwReadSnap.cell;
            if (rc.fields) {
              for (const fk in rc.fields) dropInputValSyms(rc.fields[fk]);
            }
            if (rc.meta) {
              for (const mk in rc.meta) dropInputValSyms(rc.meta[mk]);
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
                const ent = delta.entries[ei];
                if (ent.hasVal && valLeaks(ent.val)) return true;
                if (ent.keyMeta && valLeaks(ent.keyMeta)) return true;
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
              if (sb.envSnapshot) {
                for (const sk in sb.envSnapshot) {
                  if (valLeaks(sb.envSnapshot[sk])) { leaksForeign = true; break; }
                }
                if (leaksForeign) break;
              }
              if (sb.exitDynIdx) {
                for (const dk in sb.exitDynIdx) {
                  const de = sb.exitDynIdx[dk];
                  if (de && de.val && valLeaks(de.val)) { leaksForeign = true; break; }
                }
                if (leaksForeign) break;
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

  return {
    projPathInvariant,
    testedSymsForEntry,
    projPathKeyForEntry,
  };
}

// Compute the delta of monotonic ctx.tamper / ctx.opaque flags and append-only
// logs recorded during a callee walk so summary hits replay them identically.
function collectCtxSideEffects(ctx, sideEffBefore) {
  if (!sideEffBefore) return null;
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
  const ojpcFlipped = !sideEffBefore.opaqueJsonPropCallable && !!ctx.opaque.jsonPropCallableWritten;
  const ojpcKeysChanged = (ctx.opaque.jsonPropCallableKeysEpoch || 0) > (sideEffBefore.opaqueJsonPropCallableKeysEpoch || 0);
  const opaqueJsonPropCallableKeys = ojpcKeysChanged ? (ctx.opaque.jsonPropCallableKeys || null) : null;
  const ojtFlipped = !sideEffBefore.opaqueJsonTree && !!ctx.opaque.jsonTreeMutated;
  const ojopFlipped = !sideEffBefore.opaqueJsonOrProto && !!ctx.opaque.jsonOrProtoMutated;
  const ojopeFlipped = !sideEffBefore.opaqueJsonOrProtoExotic && !!ctx.opaque.jsonOrProtoExoticWritten;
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
  let skDelta = null;
  if (ctx.alloc.seenSingletonKeyIds && ctx.alloc.seenSingletonKeyIds.size > (sideEffBefore.skSize || 0)) {
    const prevSz = sideEffBefore.skSize || 0;
    let idx = 0;
    for (const skId of ctx.alloc.seenSingletonKeyIds) {
      if (idx++ >= prevSz) {
        if (!skDelta) skDelta = [];
        skDelta.push(skId);
      }
    }
  }
  const dsiFlipped = (ctx.epochs.domSubtreeInvalidated || 0) > (sideEffBefore.domSubtreeInvalidatedEpoch || 0);
  let invDelta = null;
  const curJi = ctx.gens && ctx.gens.jobInvalidated;
  const prevJi = sideEffBefore.jobInvSet;
  if (curJi && curJi.size > (prevJi ? prevJi.size : 0)) {
    for (const lbl of curJi) {
      if (!prevJi || !prevJi.has(lbl)) {
        if (!invDelta) invDelta = [];
        invDelta.push(lbl);
      }
    }
  }
  if (bpFlipped || omFlipped || oiFlipped || oneFlipped || otsFlipped || oanFlipped || oasFlipped || ojpdFlipped || ojpFlipped || ojpcFlipped || ojpcKeysChanged || ojtFlipped || ojopFlipped || ojopeFlipped || dsiFlipped ||
      pwDelta || jsonEscDelta || jsonProtoEscDelta || skDelta || invDelta) {
    return {
      bpTouched: bpFlipped,
      opaqueMeta: omFlipped,
      opaqueIntegrity: oiFlipped,
      opaqueNonEnum: oneFlipped,
      opaqueToStringTag: otsFlipped,
      opaqueArrayNonIdx: oanFlipped,
      opaqueArraySparse: oasFlipped,
      opaqueJsonPropDeleted: ojpdFlipped,
      opaqueJsonProp: ojpFlipped,
      opaqueJsonPropCallable: ojpcFlipped,
      opaqueJsonPropCallableKeys,
      opaqueJsonTree: ojtFlipped,
      opaqueJsonOrProto: ojopFlipped,
      opaqueJsonOrProtoExotic: ojopeFlipped,
      domSubtreeInvalidated: dsiFlipped,
      pwDelta,
      jsonEscDelta,
      jsonProtoEscDelta,
      skDelta,
      invDelta,
    };
  }
  return null;
}

module.exports = Object.freeze({
  hasCallScopedRef,
  buildExitSplitSummaries,
  buildFpSnapshotsAndPatches,
  checkProjectedPathInvariance,
  collectCtxSideEffects,
});
