// transfer/interproc/summary-store.js — builds and stores state-correlated
// k-CFA call summaries (exact, alpha-canonical, structural, pure, and
// fingerprint-keyed) after a cache-miss callee walk.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const { snapshotEpochs, epochCacheTag } = require('../effects.js');
const { calleeSiteContextKey, callStackAllowsDeepPeerSlots, recvAllocMask, collectReachableHeapTaintRaw, taintReachFingerprint, isCleanOwnWritableDataProp, frameMatchesAllocObjId } = require('../primitives.js');
const { profilerRecordSummaryStore, profilerRecordSummaryStoreSkip } = require('../../pipeline/context.js');
const {
  stackAllocMask,
  buildAncFrameSigsMap,
} = require('./recursion-helpers.js');
const {
  hasCallScopedRef,
  buildExitSplitSummaries,
  buildFpSnapshotsAndPatches,
  checkProjectedPathInvariance,
  collectCtxSideEffects,
} = require('./summary-store-build.js');
const { storeAlphaAndMaskedSummaries } = require('./summary-store-alpha.js');
const {
  UNMAPPABLE,
  remapObjIdsInVal,
  remapObjIdsInCell,
  remapObjIdsInCellFields,
  remapObjIdsInKeyList,
  remapObjIdsInPatchMap,
  remapObjIdsInFieldPatchMap,
} = require('../construct/ctor-canon.js');

const _cellObjIdsCache = new WeakMap();
const _NO_OBJ_IDS = Object.freeze({});

function hasExtraValIdFacets(v) {
  return !!(v.fnCell || v.domCell || v._promiseBox || v.boundCall ||
    v.resolutionValue || v.rejectionValue || v.refinedProps ||
    v.ownKeyOf || v.forInOf || v.inBoundsOf || v.inBoundsNextOf);
}

function collectValObjIds(root, outSet, seen, stk) {
  if (!root || typeof root !== 'object') return;
  const rk = root.kind;
  if (rk === D.V.BOTTOM) return;
  if (rk === D.V.OBJECT || rk === D.V.KEY_LIST) {
    if (root.objId) outSet.add(root.objId);
    if (!hasExtraValIdFacets(root)) return;
  } else if (rk !== D.V.DISJUNCT && rk !== D.V.CLOSURE) {
    if (!hasExtraValIdFacets(root)) return;
  } else if (rk === D.V.CLOSURE) {
    if ((!root.captures || root.captures.length === 0) && !hasExtraValIdFacets(root)) return;
  }
  const vSeen = seen || new Set();
  if (vSeen.has(root)) return;
  const stack = stk || [];
  const baseLen = stack.length;
  stack.push(root);
  while (stack.length > baseLen) {
    const cur = stack.pop();
    if (!cur || typeof cur !== 'object') continue;
    const ck = cur.kind;
    if (ck === D.V.BOTTOM) continue;
    if (ck === D.V.OBJECT || ck === D.V.KEY_LIST) {
      if (cur.objId) outSet.add(cur.objId);
      if (!hasExtraValIdFacets(cur)) continue;
    } else if (ck !== D.V.DISJUNCT && ck !== D.V.CLOSURE) {
      if (!hasExtraValIdFacets(cur)) continue;
    }
    if (vSeen.has(cur)) continue;
    vSeen.add(cur);
    if (cur.fnCell) outSet.add(cur.fnCell);
    if (cur.domCell) outSet.add(cur.domCell);
    if (cur._promiseBox && cur._promiseBox.objId) outSet.add(cur._promiseBox.objId);
    if (cur.ownKeyOf) for (const k of cur.ownKeyOf) outSet.add(k);
    if (cur.forInOf) for (const k of cur.forInOf) outSet.add(k);
    if (cur.inBoundsOf) for (const k of cur.inBoundsOf) outSet.add(k);
    if (cur.inBoundsNextOf) for (const k of cur.inBoundsNextOf) outSet.add(k);
    if (cur.refinedProps && typeof cur.refinedProps === 'object') {
      for (const pk in cur.refinedProps) {
        if (pk !== '_epoch' && cur.refinedProps[pk] && typeof cur.refinedProps[pk] === 'object') {
          stack.push(cur.refinedProps[pk]);
        }
      }
    }
    if (ck === D.V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    } else if (ck === D.V.CLOSURE && Array.isArray(cur.captures)) {
      for (let i = 0; i < cur.captures.length; i++) {
        const cap = cur.captures[i];
        if (!cap) continue;
        if (cap.envCellId) outSet.add(cap.envCellId);
        if (cap.envCellIds) for (const eid of cap.envCellIds) outSet.add(eid);
        if (cap.value) stack.push(cap.value);
      }
    }
    if (cur.resolutionValue) stack.push(cur.resolutionValue);
    if (cur.rejectionValue) stack.push(cur.rejectionValue);
    if (cur.boundCall) {
      if (cur.boundCall.target) stack.push(cur.boundCall.target);
      if (cur.boundCall.thisArg) stack.push(cur.boundCall.thisArg);
      if (cur.boundCall.boundThis) stack.push(cur.boundCall.boundThis);
      const bArgs = cur.boundCall.boundArgs || cur.boundCall.args;
      if (Array.isArray(bArgs)) {
        for (let i = 0; i < bArgs.length; i++) stack.push(bArgs[i]);
      }
    }
  }
}

// Collect all objIds reachable from a HeapCell `rc`. Large or compound cells
// (frozen cells with >= 8 visited slots or closure/disjunct children) are
// cached as a shared Set in `_cellObjIdsCache` so repeatedly-read shared cells
// (global env, namespace objects, prototypes) pay O(1) per summary store. Tiny
// primitive/object-only cells emit directly via `onId(oid)` with zero Set or
// WeakMap allocations so ephemeral heap cells never retain extra memory.
// Returns true if clean, false if `onSet`/`onId` requested early bailout.
function visitCellObjIds(rc, onSet, onId) {
  if (!rc) return true;
  const frozen = Object.isFrozen(rc);
  if (frozen) {
    const cached = _cellObjIdsCache.get(rc);
    if (cached !== undefined) {
      return cached === _NO_OBJ_IDS ? true : onSet(cached);
    }
  }
  const small = [];
  let out = null;
  let seen = null;
  let stk = null;
  let slots = 0;
  const pushId = (id) => {
    if (typeof id !== 'string') return;
    if (out) { out.add(id); return; }
    for (let i = 0; i < small.length; i++) if (small[i] === id) return;
    if (small.length < 6) {
      small.push(id);
    } else {
      out = new Set(small);
      out.add(id);
    }
  };
  const ps = D.cellProtos(rc);
  for (let pi = 0; pi < ps.length; pi++) {
    if (typeof ps[pi] === 'string') pushId(ps[pi]);
  }
  if (rc.copiedFrom && rc.copiedFrom.srcId) pushId(rc.copiedFrom.srcId);
  if (rc.cwCopiedFrom && rc.cwCopiedFrom.srcId) pushId(rc.cwCopiedFrom.srcId);
  if (Array.isArray(rc.classChain)) {
    for (let ci = 0; ci < rc.classChain.length; ci++) pushId(rc.classChain[ci]);
  }
  if (rc.kind === 'Map' || rc.kind === 'WeakMap' || rc.kind === 'WeakSet') {
    if (rc.entries) {
      for (const ek in rc.entries) {
        if (ek.startsWith('obj:')) pushId(ek.slice(4));
        else if (ek.startsWith('fn:')) pushId(ek.slice(3));
      }
    }
    if (rc.maybeAbsentEntries) {
      for (const ek of rc.maybeAbsentEntries) {
        if (ek.startsWith('obj:')) pushId(ek.slice(4));
        else if (ek.startsWith('fn:')) pushId(ek.slice(3));
      }
    }
  }
  const maps = D.CELL_VALUE_MAPS;
  for (let mi = 0; mi < maps.length; mi++) {
    const m = rc[maps[mi]];
    if (!m) continue;
    for (const k in m) {
      slots++;
      const v = m[k];
      if (!v || typeof v !== 'object') continue;
      const vk = v.kind;
      if (vk === D.V.BOTTOM) continue;
      if (vk === D.V.OBJECT || vk === D.V.KEY_LIST) {
        if (v.objId) pushId(v.objId);
        if (!hasExtraValIdFacets(v)) continue;
      } else if (vk !== D.V.DISJUNCT && vk !== D.V.CLOSURE) {
        if (!hasExtraValIdFacets(v)) continue;
      } else if (vk === D.V.CLOSURE && (!v.captures || v.captures.length === 0) && !hasExtraValIdFacets(v)) {
        continue;
      }
      if (!out) out = new Set(small);
      if (!seen) { seen = new Set(); stk = []; }
      collectValObjIds(v, out, seen, stk);
    }
  }
  const shouldCache = frozen && (out !== null || slots >= 8);
  if (shouldCache) {
    const finalSet = out || (small.length > 0 ? new Set(small) : null);
    _cellObjIdsCache.set(rc, finalSet || _NO_OBJ_IDS);
    return finalSet ? onSet(finalSet) : true;
  }
  if (out) return onSet(out);
  for (let i = 0; i < small.length; i++) {
    if (!onId(small[i])) return false;
  }
  return true;
}

function putMapSlot(map, k, entry, appendList) {
  const prev = map.get(k);
  const needList = appendList || (entry && entry.requiredJobKey !== undefined);
  if (!needList && !Array.isArray(prev)) { map.set(k, entry); return; }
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
    bucket = { byFirst: null, byFirstAux: null, byFirstField: null, empty: null };
    map.set(fpKey, bucket);
  }
  const preferFront = !!(entry && entry.hoistedRecency && entry.hoistedRecency.length > 0);
  if (snap.length >= 2) {
    const firstId = snap[0];
    const firstAuxMask = (entry && entry.readSnapAuxMasks) ? entry.readSnapAuxMasks[0] : D.AUX_META_ALL;
    if (firstAuxMask !== D.AUX_META_ALL) {
      if (!bucket.byFirstAux) bucket.byFirstAux = new Map();
      const slotKey = firstId + '\0' + firstAuxMask;
      let aSlot = bucket.byFirstAux.get(slotKey);
      if (!aSlot) {
        aSlot = { firstId, auxMetaMask: firstAuxMask, fpMap: new Map() };
        bucket.byFirstAux.set(slotKey, aSlot);
      }
      const firstFp = D.cellCacheFingerprint(snap[1], firstAuxMask);
      let list = aSlot.fpMap.get(firstFp);
      if (!list) {
        list = [];
        aSlot.fpMap.set(firstFp, list);
      }
      if (preferFront) list.unshift(entry);
      else list.push(entry);
    } else {
      if (!bucket.byFirst) bucket.byFirst = new Map();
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
    }
  } else if (entry.fieldReadSnap && entry.fieldReadSnap.length >= 4) {
    if (!bucket.byFirstField) bucket.byFirstField = new Map();
    const firstId = entry.fieldReadSnap[0];
    const firstCell = entry.fieldReadSnap[1];
    const firstFields = entry.fieldReadSnap[2];
    const firstAuxMask = entry.fieldReadSnap[3];
    const slotKey = firstId + '\0' + firstFields.join('\x1f') + (firstAuxMask !== D.AUX_META_ALL ? ('\x1e' + firstAuxMask) : '');
    let fSlot = bucket.byFirstField.get(slotKey);
    if (!fSlot) {
      fSlot = { firstId, fieldNames: firstFields, auxMetaMask: firstAuxMask, fpMap: new Map() };
      bucket.byFirstField.set(slotKey, fSlot);
    }
    const firstFp = D.cellFieldsCacheFingerprint(firstCell, firstFields, firstAuxMask);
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
  if (sum.argWriteKeys) {
    for (const [, kv] of sum.argWriteKeys) if (kv) roots.push(kv);
  }
  if (sum.argCallableWriteKeys) {
    for (const [, kv] of sum.argCallableWriteKeys) if (kv) roots.push(kv);
  }
  if (sum.argProtoMutated) {
    for (const [, pm] of sum.argProtoMutated) {
      if (pm && pm.protoOpaque) roots.push(pm.protoOpaque);
    }
  }
  if (sum.argSymMutated) {
    for (const [, sm] of sum.argSymMutated) {
      if (!sm) continue;
      if (sm.anySymbol) roots.push(sm.anySymbol);
      if (sm.syms) {
        for (const [, sv] of sm.syms) if (sv) roots.push(sv);
      }
    }
  }
  if (sum.cells) {
    for (const [, c] of sum.cells) {
      if (c) D.forEachCellValue(c, (v) => { if (v) roots.push(v); });
    }
  }
  collectLabelsInValAndHeap(roots, null, outSet);
}

function mergeCtxSideEffects(a, b) {
  if (!b) return a || null;
  if (!a) return b;
  const concatArr = (x, y) => {
    if (!y || y.length === 0) return x || null;
    if (!x || x.length === 0) return y;
    return x.concat(y);
  };
  return {
    bpTouched: !!(a.bpTouched || b.bpTouched),
    opaqueMeta: !!(a.opaqueMeta || b.opaqueMeta),
    opaqueIntegrity: !!(a.opaqueIntegrity || b.opaqueIntegrity),
    opaqueNonEnum: !!(a.opaqueNonEnum || b.opaqueNonEnum),
    opaqueToStringTag: !!(a.opaqueToStringTag || b.opaqueToStringTag),
    opaqueArrayNonIdx: !!(a.opaqueArrayNonIdx || b.opaqueArrayNonIdx),
    opaqueArraySparse: !!(a.opaqueArraySparse || b.opaqueArraySparse),
    opaqueJsonPropDeleted: !!(a.opaqueJsonPropDeleted || b.opaqueJsonPropDeleted),
    opaqueJsonProp: !!(a.opaqueJsonProp || b.opaqueJsonProp),
    opaqueJsonPropCallable: !!(a.opaqueJsonPropCallable || b.opaqueJsonPropCallable),
    opaqueJsonTree: !!(a.opaqueJsonTree || b.opaqueJsonTree),
    opaqueJsonOrProto: !!(a.opaqueJsonOrProto || b.opaqueJsonOrProto),
    opaqueJsonOrProtoExotic: !!(a.opaqueJsonOrProtoExotic || b.opaqueJsonOrProtoExotic),
    domSubtreeInvalidated: !!(a.domSubtreeInvalidated || b.domSubtreeInvalidated),
    pwDelta: concatArr(a.pwDelta, b.pwDelta),
    jsonEscDelta: concatArr(a.jsonEscDelta, b.jsonEscDelta),
    jsonProtoEscDelta: concatArr(a.jsonProtoEscDelta, b.jsonProtoEscDelta),
    skDelta: concatArr(a.skDelta, b.skDelta),
    invDelta: concatArr(a.invDelta, b.invDelta),
  };
}

function mergeHeadIntoPromotedEntry(entry, headEntry, pCallStack, calleeFnId) {
  const fullMap = new Map();
  if (entry.readSnap) {
    for (let i = 0; i < entry.readSnap.length; i += 2) {
      const auxMask = entry.readSnapAuxMasks ? entry.readSnapAuxMasks[i >> 1] : D.AUX_META_ALL;
      fullMap.set(entry.readSnap[i], { cell: entry.readSnap[i + 1], auxMask });
    }
  }
  if (headEntry.readSnap) {
    for (let i = 0; i < headEntry.readSnap.length; i += 2) {
      const k = headEntry.readSnap[i];
      const auxMask = headEntry.readSnapAuxMasks ? headEntry.readSnapAuxMasks[i >> 1] : D.AUX_META_ALL;
      const prev = fullMap.get(k);
      if (!prev) {
        fullMap.set(k, { cell: headEntry.readSnap[i + 1], auxMask });
      } else if ((prev.auxMask | auxMask) !== prev.auxMask) {
        prev.auxMask |= auxMask;
      }
    }
  }
  const fieldMap = new Map();
  const addField = (k, cell, fNames, auxMask) => {
    const fullPrev = fullMap.get(k);
    if (fullPrev) {
      if (auxMask) fullPrev.auxMask |= auxMask;
      return;
    }
    const prev = fieldMap.get(k);
    if (!prev) {
      fieldMap.set(k, { cell, fields: fNames, auxMask });
      return;
    }
    const fSet = new Set(prev.fields);
    let added = false;
    for (let i = 0; i < fNames.length; i++) {
      if (!fSet.has(fNames[i])) { fSet.add(fNames[i]); added = true; }
    }
    fieldMap.set(k, {
      cell: prev.cell,
      fields: added ? Object.freeze(Array.from(fSet).sort()) : prev.fields,
      auxMask: (prev.auxMask || 0) | (auxMask || 0),
    });
  };
  if (entry.fieldReadSnap) {
    for (let i = 0; i < entry.fieldReadSnap.length; i += 4) {
      addField(entry.fieldReadSnap[i], entry.fieldReadSnap[i + 1], entry.fieldReadSnap[i + 2], entry.fieldReadSnap[i + 3]);
    }
  }
  if (headEntry.fieldReadSnap) {
    for (let i = 0; i < headEntry.fieldReadSnap.length; i += 4) {
      addField(headEntry.fieldReadSnap[i], headEntry.fieldReadSnap[i + 1], headEntry.fieldReadSnap[i + 2], headEntry.fieldReadSnap[i + 3]);
    }
  }
  const nextReadSnap = [];
  const nextFullMasks = [];
  let anyNonAllFullMask = false;
  for (const [k, info] of fullMap) {
    nextReadSnap.push(k, info.cell);
    nextFullMasks.push(info.auxMask);
    if (info.auxMask !== D.AUX_META_ALL) anyNonAllFullMask = true;
  }
  let nextFieldReadSnap = null;
  if (fieldMap.size > 0) {
    nextFieldReadSnap = [];
    for (const [k, info] of fieldMap) {
      nextFieldReadSnap.push(k, info.cell, info.fields, info.auxMask);
    }
  }
  let nextUwReadSnap = entry.uwReadSnap || null;
  if (fullMap.has('dom:__untracked_writes__')) {
    nextUwReadSnap = null;
  } else if (headEntry.uwReadSnap) {
    if (!nextUwReadSnap) {
      nextUwReadSnap = headEntry.uwReadSnap;
    } else {
      const aC = nextUwReadSnap.cell || null;
      const bC = headEntry.uwReadSnap.cell || null;
      if (aC !== bC && !D.cellsEquivalentForCache(aC, bC)) return false;
      const seen = new Set();
      const mergedQ = [];
      const pushQ = (qs) => {
        for (let i = 0; i < qs.length; i++) {
          const q = qs[i];
          const dk = q && q.dedupKey;
          if (dk) {
            if (seen.has(dk)) continue;
            seen.add(dk);
          }
          mergedQ.push(q);
        }
      };
      pushQ(nextUwReadSnap.queries);
      pushQ(headEntry.uwReadSnap.queries);
      nextUwReadSnap = { cell: aC, queries: Object.freeze(mergedQ) };
    }
  }
  if (headEntry.requiredMutCount != null) {
    if (entry.requiredMutCount != null && entry.requiredMutCount !== headEntry.requiredMutCount) {
      return false;
    }
    entry.requiredMutCount = headEntry.requiredMutCount;
  }
  entry.readSnap = nextReadSnap;
  entry.readSnapAuxMasks = anyNonAllFullMask ? Uint8Array.from(nextFullMasks) : null;
  entry.fieldReadSnap = nextFieldReadSnap;
  entry.uwReadSnap = nextUwReadSnap;
  if (headEntry.readKeysSet && headEntry.readKeysSet.size > 0) {
    const rks = entry.readKeysSet ? new Set(entry.readKeysSet) : new Set();
    for (const k of headEntry.readKeysSet) rks.add(k);
    entry.readKeysSet = rks;
  }
  if (headEntry.calledFns && headEntry.calledFns.size > 0) {
    const cfs = entry.calledFns ? new Set(entry.calledFns) : new Set();
    for (const fid of headEntry.calledFns) cfs.add(fid);
    entry.calledFns = cfs;
  }
  if (headEntry.calledMemberKeys && headEntry.calledMemberKeys.size > 0) {
    const cmk = entry.calledMemberKeys ? new Set(entry.calledMemberKeys) : new Set();
    for (const mk of headEntry.calledMemberKeys) cmk.add(mk);
    entry.calledMemberKeys = cmk;
  }
  if (headEntry.calledUnknownMemberFns && headEntry.calledUnknownMemberFns.size > 0) {
    const cum = entry.calledUnknownMemberFns ? new Set(entry.calledUnknownMemberFns) : new Set();
    for (const fid of headEntry.calledUnknownMemberFns) cum.add(fid);
    entry.calledUnknownMemberFns = cum;
  }
  let siteCtxChanged = false;
  if (headEntry.siteCtxFlags) {
    const childFlags = (headEntry.siteCtxFlags & 14) | ((headEntry.siteCtxFlags & 16) >> 1);
    const prevFlags = entry.siteCtxFlags || 0;
    const nextFlags = prevFlags | childFlags;
    if (nextFlags !== prevFlags) {
      entry.siteCtxFlags = nextFlags;
      siteCtxChanged = true;
    }
  }
  if (headEntry.siteAllocDepthFns && headEntry.siteAllocDepthFns.size > 0) {
    const sdf = entry.siteAllocDepthFns ? new Set(entry.siteAllocDepthFns) : new Set();
    for (const fid of headEntry.siteAllocDepthFns) {
      if (!sdf.has(fid)) { sdf.add(fid); siteCtxChanged = true; }
    }
    entry.siteAllocDepthFns = sdf;
  }
  if (headEntry.usedEnvCellFns && headEntry.usedEnvCellFns.size > 0) {
    const uef = entry.usedEnvCellFns ? new Set(entry.usedEnvCellFns) : new Set();
    for (const fid of headEntry.usedEnvCellFns) uef.add(fid);
    entry.usedEnvCellFns = uef;
  }
  if (siteCtxChanged && entry.requiredSiteCtx != null) {
    if (!pCallStack || !calleeFnId) return false;
    entry.requiredSiteCtx = calleeSiteContextKey({ callStack: pCallStack }, calleeFnId, entry.siteAllocDepthFns, entry.siteCtxFlags);
  }
  if (headEntry.taintReachChecks && headEntry.taintReachChecks.length > 0) {
    entry.taintReachChecks = entry.taintReachChecks
      ? entry.taintReachChecks.concat(headEntry.taintReachChecks)
      : headEntry.taintReachChecks.slice();
  }
  if (headEntry.recencyJoinChecks && headEntry.recencyJoinChecks.length > 0) {
    const merged = entry.recencyJoinChecks ? entry.recencyJoinChecks.slice() : [];
    const seen = new Set();
    for (let i = 0; i < merged.length; i += 2) seen.add(merged[i] + '\x00' + (merged[i + 1] || ''));
    for (let i = 0; i < headEntry.recencyJoinChecks.length; i += 2) {
      const k = headEntry.recencyJoinChecks[i] + '\x00' + (headEntry.recencyJoinChecks[i + 1] || '');
      if (!seen.has(k)) {
        seen.add(k);
        merged.push(headEntry.recencyJoinChecks[i], headEntry.recencyJoinChecks[i + 1]);
      }
    }
    entry.recencyJoinChecks = merged;
  }
  if (headEntry.rootHeapUsedFns && headEntry.rootHeapUsedFns.size > 0) {
    const rfs = entry.rootHeapUsedFns ? new Set(entry.rootHeapUsedFns) : new Set();
    for (const fid of headEntry.rootHeapUsedFns) rfs.add(fid);
    entry.rootHeapUsedFns = rfs;
  }
  if (headEntry.recFpUsedFns && headEntry.recFpUsedFns.size > 0) {
    const ffs = entry.recFpUsedFns ? new Set(entry.recFpUsedFns) : new Set();
    for (const fid of headEntry.recFpUsedFns) ffs.add(fid);
    entry.recFpUsedFns = ffs;
  }
  if (headEntry.nonCutoffStructFps && headEntry.nonCutoffStructFps.size > 0) {
    const nMap = new Map();
    if (entry.nonCutoffStructFps) {
      for (const [fid, s] of entry.nonCutoffStructFps) nMap.set(fid, new Set(s));
    }
    for (const [fid, s] of headEntry.nonCutoffStructFps) {
      let dst = nMap.get(fid);
      if (!dst) { dst = new Set(); nMap.set(fid, dst); }
      for (const fp of s) dst.add(fp);
    }
    entry.nonCutoffStructFps = nMap;
  }
  if (headEntry.ctxSideEffects) {
    entry.ctxSideEffects = mergeCtxSideEffects(entry.ctxSideEffects, headEntry.ctxSideEffects);
  }
  if (headEntry.deadGcObjIds && headEntry.deadGcObjIds.length > 0) {
    const dSet = entry.deadGcObjIds ? new Set(entry.deadGcObjIds) : new Set();
    for (let i = 0; i < headEntry.deadGcObjIds.length; i++) dSet.add(headEntry.deadGcObjIds[i]);
    entry.deadGcObjIds = Array.from(dSet);
  }
  if (headEntry.saveOnlyFieldChecks && headEntry.saveOnlyFieldChecks.length > 0) {
    const merged = entry.saveOnlyFieldChecks ? entry.saveOnlyFieldChecks.slice() : [];
    const seen = new Set();
    for (let i = 0; i < merged.length; i += 2) seen.add(merged[i] + '\x00' + merged[i + 1]);
    for (let i = 0; i < headEntry.saveOnlyFieldChecks.length; i += 2) {
      const k = headEntry.saveOnlyFieldChecks[i] + '\x00' + headEntry.saveOnlyFieldChecks[i + 1];
      if (!seen.has(k)) {
        seen.add(k);
        merged.push(headEntry.saveOnlyFieldChecks[i], headEntry.saveOnlyFieldChecks[i + 1]);
      }
    }
    entry.saveOnlyFieldChecks = merged;
  }
  if (nextReadSnap.length > 0 || nextFieldReadSnap || nextUwReadSnap ||
      (entry.taintReachChecks && entry.taintReachChecks.length > 0) ||
      (entry.recencyJoinChecks && entry.recencyJoinChecks.length > 0) ||
      (entry.saveOnlyFieldChecks && entry.saveOnlyFieldChecks.length > 0) ||
      (entry.deadGcObjIds && entry.deadGcObjIds.length > 0)) {
    entry.isPureHit = false;
  }
  return true;
}

function preHeapMatchesHeadReads(preHeap, headEntry, ctx, pCallStack) {
  if (!headEntry) return false;
  if (headEntry.deadGcObjIds && headEntry.deadGcObjIds.length > 0 && preHeap) {
    for (let i = 0; i < headEntry.deadGcObjIds.length; i++) {
      if (D.overlayGetRaw(preHeap, headEntry.deadGcObjIds[i]) !== undefined) return false;
    }
  }
  if (headEntry.recencyJoinChecks && headEntry.recencyJoinChecks.length > 0) {
    const leaked = ctx && ctx.alloc && ctx.alloc.leakedRecencyIds;
    for (let i = 0; i < headEntry.recencyJoinChecks.length; i += 2) {
      const rawBid = headEntry.recencyJoinChecks[i];
      const isFreshOk = typeof rawBid === 'string' && rawBid.charCodeAt(0) === 2;
      const bid = isFreshOk ? rawBid.slice(1) : rawBid;
      const allocFnId = headEntry.recencyJoinChecks[i + 1];
      if (allocFnId && pCallStack && pCallStack.length > 0) {
        for (let ci = 0; ci < pCallStack.length; ci++) {
          if (pCallStack[ci] && pCallStack[ci].funcId === allocFnId &&
              frameMatchesAllocObjId(pCallStack[ci], bid)) {
            return false;
          }
        }
      }
      const rid = bid + '#r';
      if (!preHeap || (!isFreshOk && D.overlayGetRaw(preHeap, bid) === undefined) ||
          D.overlayGetRaw(preHeap, rid) !== undefined ||
          (leaked && leaked.has(rid))) {
        return false;
      }
    }
  }
  if (headEntry.saveOnlyFieldChecks && headEntry.saveOnlyFieldChecks.length > 0) {
    for (let i = 0; i < headEntry.saveOnlyFieldChecks.length; i += 2) {
      const mc = preHeap ? D.overlayGetRaw(preHeap, headEntry.saveOnlyFieldChecks[i]) : undefined;
      if (!isCleanOwnWritableDataProp(mc, headEntry.saveOnlyFieldChecks[i + 1])) return false;
    }
  }
  if (headEntry.taintReachChecks && headEntry.taintReachChecks.length > 0) {
    const exactChains = !!headEntry.exactFlowOnly;
    for (let i = 0; i < headEntry.taintReachChecks.length; i++) {
      const chk = headEntry.taintReachChecks[i];
      const curFp = taintReachFingerprint(
        collectReachableHeapTaintRaw(preHeap, chk.roots, chk.stopIds, chk.key, ctx),
        ctx, exactChains, chk.baseLabels, chk.baseChains
      );
      if (curFp !== chk.fp) return false;
    }
  }
  if (headEntry.readSnap) {
    const masks = headEntry.readSnapAuxMasks;
    for (let i = 0; i < headEntry.readSnap.length; i += 2) {
      const k = headEntry.readSnap[i];
      const hc = headEntry.readSnap[i + 1];
      const auxMask = masks ? masks[i >> 1] : D.AUX_META_ALL;
      const mc = preHeap ? D.overlayGetRaw(preHeap, k) : undefined;
      if (mc !== hc && !D.cellsEquivalentForCache(mc, hc, auxMask)) return false;
    }
  }
  if (headEntry.fieldReadSnap) {
    for (let i = 0; i < headEntry.fieldReadSnap.length; i += 4) {
      const k = headEntry.fieldReadSnap[i];
      const hc = headEntry.fieldReadSnap[i + 1];
      const fNames = headEntry.fieldReadSnap[i + 2];
      const auxMask = headEntry.fieldReadSnap[i + 3];
      const mc = preHeap ? D.overlayGetRaw(preHeap, k) : undefined;
      if (mc !== hc && !D.cellsFieldsEquivForCache(mc, hc, fNames, auxMask)) return false;
    }
  }
  if (headEntry.uwReadSnap) {
    const hc = headEntry.uwReadSnap.cell || null;
    const mc = (preHeap ? D.overlayGetRaw(preHeap, 'dom:__untracked_writes__') : undefined) || null;
    if (mc !== hc && !D.cellsEquivalentForCache(mc, hc)) return false;
  }
  return true;
}

// Promote converged `siteFreeEntry` passCache entries from a cleanly converged
// recursion fixpoint head `rf` into their callee's persistent `_summaryCache`.
// Soundness:
//   - Direct head/SCC entries (`!p.intermediate`) depended exclusively on `rf`,
//     recorded their output observation into `rf.obs`/`rf.sccObs` during the
//     converged final pass, and carry zero taint labels absent from entry inputs.
//   - Intermediate SCC entries (`p.intermediate`) additionally require:
//       (1) `rf.passCutoffSubsumeOk` (every cutoff hitting `rf` targeted `rf`'s
//           head frame with inputs subsumed by `rf.headFrame`),
//       (2) disjoint cutoff heap mutations (no mutated key intersects `rf`'s
//           final-pass read/write set),
//       (3) `p.rawPreCallHeap` agrees with `rf`'s head entry heap on all cells
//           read by `rf`, and
//       (4) transitive read-set & side-effect closure: `rf`'s converged final-
//           pass `readSnap`/`fieldReadSnap`/`uwReadSnap`/`ctxSideEffects` are
//           unioned onto every promoted clone before indexing into `_summaryCache`.
function promoteConvergedPassCache(rf, headCtx, headObsReplayList, ctx) {
  if (!rf || !Array.isArray(rf.promotableEntries) || rf.promotableEntries.length === 0) return;
  const hasHeadObs = !!(Array.isArray(headObsReplayList) && headObsReplayList.length > 0);
  const sumLabels = new Set();
  collectLabelsInRecSummary(rf.summary, sumLabels);
  if (rf.sccSummaries) {
    for (const [, s] of rf.sccSummaries) collectLabelsInRecSummary(s, sumLabels);
  }
  if (hasHeadObs) {
    for (let hi = 0; hi < headObsReplayList.length; hi++) {
      const h = headObsReplayList[hi];
      if (!h) continue;
      if (h.obsSnap) collectLabelsInRecSummary(h.obsSnap, sumLabels);
      if (h.sccObsSnap) {
        for (const [, s] of h.sccObsSnap) collectLabelsInRecSummary(s, sumLabels);
      }
    }
  }
  const canInterm = !!(headCtx && headCtx.canPromoteIntermediate && headCtx.headEntry);
  const headEntry = canInterm ? headCtx.headEntry : null;
  const headHasHeapReads = !!(headEntry && (
    (headEntry.readSnap && headEntry.readSnap.length > 0) ||
    (headEntry.fieldReadSnap && headEntry.fieldReadSnap.length > 0) ||
    headEntry.uwReadSnap ||
    (headEntry.taintReachChecks && headEntry.taintReachChecks.length > 0) ||
    (headEntry.recencyJoinChecks && headEntry.recencyJoinChecks.length > 0) ||
    (headEntry.saveOnlyFieldChecks && headEntry.saveOnlyFieldChecks.length > 0) ||
    (headEntry.deadGcObjIds && headEntry.deadGcObjIds.length > 0)
  ));
  for (let i = 0; i < rf.promotableEntries.length; i++) {
    const p = rf.promotableEntries[i];
    if (!p || !p.calleeFn || !p.calleeFn._summaryCache || !Array.isArray(p.writes) || p.writes.length === 0) continue;
    if (hasHeadObs && !p.siteFreeEntry) continue;
    if (p.intermediate) {
      if (!canInterm) continue;
      if (!preHeapMatchesHeadReads(p.rawPreCallHeap, headEntry, ctx, p.callStack)) continue;
    }
    if (sumLabels.size > 0) {
      const entryLabels = new Set();
      collectLabelsInValAndHeap(p.entryRoots, p.rawPreCallHeap, entryLabels);
      let labelInflated = false;
      for (const l of sumLabels) {
        if (!entryLabels.has(l)) { labelInflated = true; break; }
      }
      if (labelInflated) continue;
    }
    let mergedObs = null;
    if (p.obsReplayList && p.obsReplayList.length > 0) {
      mergedObs = hasHeadObs ? p.obsReplayList.concat(headObsReplayList) : p.obsReplayList;
    } else if (hasHeadObs) {
      mergedObs = headObsReplayList;
    }
    const clones = new Map();
    let mergeFailed = false;
    const getPromoted = (orig) => {
      let c = clones.get(orig);
      if (!c) {
        c = Object.assign({}, orig);
        const pm = orig.passMeta;
        delete c.passMeta;
        if (pm) {
          if (pm.siteCtxSuffix !== null && pm.siteCtxSuffix !== undefined) {
            c.requiredSiteCtx = pm.siteCtxSuffix;
          }
          if (pm.topInLoop !== null && pm.topInLoop !== undefined) {
            c.requiredTopInLoop = pm.topInLoop;
          }
        }
        if (p.intermediate && !headCtx.headAllocFree && c.requiredTopInLoop == null && p.topInLoop != null) {
          c.requiredTopInLoop = p.topInLoop;
        }
        if (mergedObs) c.obsReplayList = mergedObs;
        if (p.intermediate) {
          if (!mergeHeadIntoPromotedEntry(c, headEntry, p.callStack, p.calleeFn.id)) {
            mergeFailed = true;
            return null;
          }
        }
        clones.set(orig, c);
      }
      return c;
    };
    const prepared = [];
    for (let wi = 0; wi < p.writes.length; wi++) {
      const w = p.writes[wi];
      if (p.intermediate && headHasHeapReads && w.isPureSlot) continue;
      const promoted = getPromoted(w.entry);
      if (mergeFailed || !promoted) { mergeFailed = true; break; }
      prepared.push({ w, promoted });
    }
    if (mergeFailed || prepared.length === 0) continue;
    const targetMap = p.calleeFn._summaryCache;
    for (let wi = 0; wi < prepared.length; wi++) {
      const { w, promoted } = prepared[wi];
      if (w.kind === 'map') {
        const needList = !!(w.appendList ||
          promoted.requiredJobKey !== undefined ||
          promoted.requiredSiteCtx != null ||
          promoted.requiredTopInLoop != null ||
          (promoted.taintReachChecks && promoted.taintReachChecks.length > 0) ||
          (promoted.recencyJoinChecks && promoted.recencyJoinChecks.length > 0) ||
          (promoted.saveOnlyFieldChecks && promoted.saveOnlyFieldChecks.length > 0) ||
          (promoted.deadGcObjIds && promoted.deadGcObjIds.length > 0));
        putMapSlot(targetMap, w.key, promoted, needList);
      } else if (w.kind === 'fp') {
        putFpBucket(targetMap, w.key, promoted, p.intermediate ? promoted.readSnap : w.snap);
      }
    }
  }
  rf.promotableEntries = null;
}

function storeCallSummary(args) {
  const {
    isEmptyOverlayOver, readLiveSlotFrame, activeForInKey, allocFreeWalk,
    ancestorCutoffsClean,
    baseCacheKey, baseEpochKey, cacheAllowed, cacheArgsFp, cachedExitDynIdx,
    calleeBranchSyms, calleeCalledFns, calleeCalledMemberKeys, calleeCalledUnknownMemberFns, calleeDeadGcObjIds, calleeFn,
    calleeHitEntryDynKeys, calleeHoistedRecency, calleeInit, calleeExtraAncNeededFns, calleeNonCutoffStructFps, calleeReadLog,
    calleeRecFpUsedFns, calleeResult, calleeRootHeapUsedFns, calleeShrunkArrLength,
    calleeSlotReadLog, calleeStackAllocObjIds, calleeRecvAllocObjIds, calleeUsedRecvAllowDeepFalse, calleeSiteAllocDepthFns, calleeSiteCtxFlags, calleeUsedEnvCellFns, calleeTaintReachChecks, calleeUnaliasedObjIds, callerPath, cbsAfter, cbsBefore,
    closureCaptures, ctx, deferredOwnRecFixpoint, eff,
    effectiveArgs, entryDynEntryByKey, epochKey, exactNoOpFlowReplay, flowsAfter, flowsBefore,
    forInKeyFreeWalk, fpAnyPBaseKey, fpAnyPSiteKey, fpAnyPSiteKeyNoFk, fpBaseKey, fpSiteKey, fpSiteKeyNoFk, freshEnvSnapshot,
    freshExitPath, freshHasThrown, freshParamAddedSan, freshParamTruth,
    freshThrownPath, getDeltaKeys, getFlowInputKey, getStructCanon,
    hasDiscriminatedExitSplits, heapTag, instr, mergedLiveSlots, passCacheHasCutoff,
    passCacheHitList, passCacheStoreRf, pathKey, pathObsBefore,
    pathPrunedBefore, preEp, projectPathKeyForSyms, pureAnyPathKey,
    pureCacheKey, rawExitHeap, rawPreCallHeap, rawThrownHeap, recordedIntoHeadRf,
    sideEffBefore, sinkObsBefore, siteCacheKey, siteCacheKeyNoFk, state, thisValue,
    valHasRefinedProps, walkClosureEnvAllocs,
  } = args;
  let requiredEntryDynIdx = null;
  let unhitEntryDynIdx = null;
  let missingRequiredDynIdx = false;
  if (calleeHitEntryDynKeys && calleeHitEntryDynKeys.size > 0) {
    requiredEntryDynIdx = [];
    for (const dk of calleeHitEntryDynKeys) {
      const ent = entryDynEntryByKey && entryDynEntryByKey.get(dk);
      if (!ent) { missingRequiredDynIdx = true; break; }
      requiredEntryDynIdx.push({ key: dk, entry: ent });
    }
    if (missingRequiredDynIdx) requiredEntryDynIdx = null;
  }
  if (!missingRequiredDynIdx && entryDynEntryByKey && entryDynEntryByKey.size > 0) {
    for (const [dk, ent] of entryDynEntryByKey) {
      if (calleeHitEntryDynKeys && calleeHitEntryDynKeys.has(dk)) continue;
      if (!ent || ent.specialOnly || (ent.sameValRegs && ent.sameValRegs.length > 0)) continue;
      if (!unhitEntryDynIdx) unhitEntryDynIdx = [];
      unhitEntryDynIdx.push({ key: dk, entry: ent });
    }
  }
  const fluentReturnThis = !!(
    eff && eff.returnsOnlyThis && !eff.observesThis &&
    !calleeFn.hasDirectEval && !calleeFn.isArrow && !calleeFn.isAsync && !calleeFn.isGenerator &&
    calleeFn.thisReg == null && !calleeFn.hasExplicitSuper
  );
  const returnedRawThis = !!(
    fluentReturnThis && thisValue && calleeResult &&
    calleeResult.returnValue === thisValue
  );
  const fluentUnsafeReturn = !!(
    fluentReturnThis && !returnedRawThis && calleeResult &&
    calleeResult.returnValue && calleeResult.returnValue.kind !== D.V.BOTTOM
  );
  const deltaKeysFor = getDeltaKeys || ((h) => (h && h !== rawPreCallHeap ? D.overlaysDelta(rawPreCallHeap, h).keys : null));
  if (cacheAllowed && !fluentUnsafeReturn && (ancestorCutoffsClean || passCacheStoreRf) && !missingRequiredDynIdx && calleeResult && calleeResult.exitState && !calleeResult.partial && !calleeResult.sliced && !(ctx.budget && ctx.budget.exceeded) && (flowsAfter === flowsBefore || exactNoOpFlowReplay)) {
    const exitDeltaKeySet = isEmptyOverlayOver(rawExitHeap, rawPreCallHeap) ? null : deltaKeysFor(rawExitHeap);
    const rawExitHeapClean = !exitDeltaKeySet || exitDeltaKeySet.size === 0;
    const thrownDeltaKeySet = (!rawThrownHeap || isEmptyOverlayOver(rawThrownHeap, rawPreCallHeap)) ? null : deltaKeysFor(rawThrownHeap);
    const thrownClean = !thrownDeltaKeySet || thrownDeltaKeySet.size === 0;
    const thrownHasCallScopedRef = !!(calleeResult.thrownValue && hasCallScopedRef(calleeResult.thrownValue));
    const thrownHeapKeys = thrownClean
      ? null
      : Array.from(thrownDeltaKeySet);
    let thrownOnlyNewCells = thrownClean;
    if (!thrownClean && thrownHeapKeys && thrownHeapKeys.length > 0) {
      thrownOnlyNewCells = true;
      for (let ti = 0; ti < thrownHeapKeys.length; ti++) {
        const tk = thrownHeapKeys[ti];
        if (tk.startsWith('builtin:') || tk.startsWith('dom:') || tk.startsWith('env:')) {
          thrownOnlyNewCells = false;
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
    const returnsObjRef = returnedRawThis ? false : hasCallScopedRef(calleeResult.returnValue);
    let splitSummaries = null;
    let splitAllCleanDelta = false;
    let splitHasHeapOrSiteRef = false;
    let splitHasSiteRef = false;
    let splitHasDynIdx = false;
    let skipSplitStore = false;
    let skipSplitStoreReason = null;
    const postEp = snapshotEpochs(ctx);
    const canFpCacheBase = cbsAfter === cbsBefore &&
      calleeReadLog && !calleeReadLog._fullScan &&
      epochCacheTag(postEp, false) === baseEpochKey;
    let splitExtraFpKeys = null;
    if (hasDiscriminatedExitSplits) {
      const splitRes = buildExitSplitSummaries(args, {
        deltaKeysFor,
        heapClean,
        effThrownClean,
        freshStrengthenedPath,
        returnsObjRef,
        canFpCacheBase,
      });
      splitSummaries = splitRes.splitSummaries;
      splitAllCleanDelta = splitRes.splitAllCleanDelta;
      splitHasHeapOrSiteRef = splitRes.splitHasHeapOrSiteRef;
      splitHasSiteRef = !!splitRes.splitHasSiteRef;
      splitHasDynIdx = splitRes.splitHasDynIdx;
      skipSplitStore = splitRes.skipSplitStore;
      skipSplitStoreReason = splitRes.skipSplitStoreReason;
      splitExtraFpKeys = splitRes.splitExtraFpKeys;
      if (!skipSplitStore && returnedRawThis && Array.isArray(splitSummaries)) {
        let allRawOrBottom = true;
        for (let bi = 0; bi < splitSummaries.length; bi++) {
          const sb = splitSummaries[bi];
          if (!sb || (sb.value !== thisValue && (!sb.value || sb.value.kind !== D.V.BOTTOM))) {
            allRawOrBottom = false;
            break;
          }
        }
        if (allRawOrBottom) {
          splitSummaries = splitSummaries.map(sb =>
            sb.value === thisValue ? Object.assign({}, sb, { value: null }) : sb
          );
        } else {
          skipSplitStore = true;
          skipSplitStoreReason = 'fluentSplitThis';
        }
      }
    }
    if (!skipSplitStore) {
      let slotReadSnap = null;
      let readCellHasRefinedProps = false;
      if (requiredEntryDynIdx && ctx.gens.hasRefinements) {
        for (let ri = 0; ri < requiredEntryDynIdx.length; ri++) {
          const rv = requiredEntryDynIdx[ri].entry && requiredEntryDynIdx[ri].entry.val;
          if (rv && valHasRefinedProps(rv, preEp.mutCount)) {
            readCellHasRefinedProps = true;
            break;
          }
        }
      }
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
      const hasUwWrites = !!(calleeReadLog && calleeReadLog._uwWrites && calleeReadLog._uwWrites.size > 0);
      const hasArrPushWrites = !!(calleeReadLog && calleeReadLog._arrPushWrites && calleeReadLog._arrPushWrites.size > 0);
      const hasTaintReachChecks = !!(calleeTaintReachChecks && calleeTaintReachChecks.length > 0);
      const effHeapClean = (rawExitHeapClean || localAllocOnly) && effThrownClean && !hasUwWrites && !hasArrPushWrites;
      const calleeReadHeap = !!(calleeReadLog && (calleeReadLog.size > 0 || calleeReadLog._fullScan));
      const forceFpForPassCache = !!(!ancestorCutoffsClean && passCacheStoreRf && canFpCacheBase);
      const isPureStore = !forceFpForPassCache && !calleeReadHeap && !hasTaintReachChecks && !exactNoOpFlowReplay && !cachedExitDynIdx && !requiredEntryDynIdx && !!(pureCacheKey && effHeapClean && !returnsObjRef && !slotReadSnap && !splitHasHeapOrSiteRef);
      let readSnap = null;
      let readSnapAuxMasks = null;
      let fieldReadSnap = null;
      let uwReadSnap = null;
      let writtenPatch = null;
      let freshWriteKeys = null;
      let writtenFieldPatch = null;
      let deletedKeys = null;
      let thrownPatch = null;
      let freshThrownWriteKeys = null;
      let thrownFieldPatch = null;
      let freshDeadGcKeys = null;
      let recencyJoinChecks = null;
      let saveOnlyFieldChecks = null;
      const mutatedRefinements = postEp.mutCount !== preEp.mutCount;
      const canFpCache = !isPureStore && canFpCacheBase;
      if (canFpCache) {
        const fpRes = buildFpSnapshotsAndPatches({
          ctx,
          calleeFn,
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
          alwaysThrows: !!calleeResult.alwaysThrows,
          freshHasThrown: !!freshHasThrown,
          splitSummaries,
          preEp,
          valHasRefinedProps,
          readCellHasRefinedProps,
        });
        readSnap = fpRes.readSnap;
        readSnapAuxMasks = fpRes.readSnapAuxMasks;
        fieldReadSnap = fpRes.fieldReadSnap;
        uwReadSnap = fpRes.uwReadSnap;
        writtenPatch = fpRes.writtenPatch;
        freshWriteKeys = fpRes.freshWriteKeys;
        writtenFieldPatch = fpRes.writtenFieldPatch;
        deletedKeys = fpRes.deletedKeys;
        thrownPatch = fpRes.thrownPatch;
        freshThrownWriteKeys = fpRes.freshThrownWriteKeys;
        thrownFieldPatch = fpRes.thrownFieldPatch;
        freshDeadGcKeys = fpRes.freshDeadGcKeys;
        recencyJoinChecks = fpRes.recencyJoinChecks;
        saveOnlyFieldChecks = fpRes.saveOnlyFieldChecks;
        readCellHasRefinedProps = fpRes.readCellHasRefinedProps;
      }
      let entryDeadGcObjIds = calleeDeadGcObjIds;
      if (freshDeadGcKeys && freshDeadGcKeys.size > 0) {
        const dSet = calleeDeadGcObjIds ? new Set(calleeDeadGcObjIds) : new Set();
        for (const dk of freshDeadGcKeys) dSet.add(dk);
        entryDeadGcObjIds = Array.from(dSet);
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
      let projPathInvariant = false;
      let testedSymsForEntry = null;
      let projPathKeyForEntry = '';
      if (!strictPathInvariant && thrownPathClean &&
          (ctx.epochs.sinkObs || 0) === sinkObsBefore &&
          cbsAfter === cbsBefore && !freshStrengthenedPath &&
          (!splitSummaries || splitAllCleanDelta)) {
        const projRes = checkProjectedPathInvariance({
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
        });
        projPathInvariant = projRes.projPathInvariant;
        testedSymsForEntry = projRes.testedSymsForEntry;
        projPathKeyForEntry = projRes.projPathKeyForEntry;
      }
      const anyPathAllowed = !exactNoOpFlowReplay && (strictPathInvariant || projPathInvariant);
      const exitDynHasSiteRef = (() => {
        if (!cachedExitDynIdx) return false;
        for (const dk in cachedExitDynIdx) {
          const de = cachedExitDynIdx[dk];
          if (!de) continue;
          if (!de.specialOnly && hasCallScopedRef(de.val)) return true;
        }
        return false;
      })();
      const hasFreshSiteRef = (root) => {
        if (!root) return false;
        if (root.kind !== D.V.DISJUNCT) {
          if (root.kind === D.V.CLOSURE || root.domCell || root.entityId || root.boundCall ||
              root._promiseBox || root.resolutionValue || root.rejectionValue) {
            return true;
          }
          if (root.kind === D.V.OBJECT) {
            if (root.objIds && root.objIds.size > 0) {
              for (const oid of root.objIds) {
                if (D.overlayGetRaw(rawPreCallHeap, oid) === undefined) return true;
              }
              return false;
            }
            return !root.objId || D.overlayGetRaw(rawPreCallHeap, root.objId) === undefined;
          }
          return false;
        }
        const rvStack = [root];
        const rvSeen = new Set();
        while (rvStack.length > 0) {
          const v = rvStack.pop();
          if (!v || rvSeen.has(v)) continue;
          rvSeen.add(v);
          if (v.kind === D.V.CLOSURE || v.domCell || v.entityId || v.boundCall ||
              v._promiseBox || v.resolutionValue || v.rejectionValue) {
            return true;
          }
          if (v.kind === D.V.OBJECT) {
            if (v.objIds && v.objIds.size > 0) {
              for (const oid of v.objIds) {
                if (D.overlayGetRaw(rawPreCallHeap, oid) === undefined) return true;
              }
            } else if (!v.objId || D.overlayGetRaw(rawPreCallHeap, v.objId) === undefined) {
              return true;
            }
          } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
            for (let vi = 0; vi < v.variants.length; vi++) {
              if (v.variants[vi]) rvStack.push(v.variants[vi]);
            }
          }
        }
        return false;
      };
      const returnHasFreshSiteRef = returnedRawThis ? false : hasFreshSiteRef(calleeResult.returnValue);
      const cellHasSiteRef = (c) => {
        if (!c) return false;
        let found = false;
        visitCellObjIds(
          c,
          (idSet) => {
            for (const id of idSet) {
              if (D.overlayGetRaw(rawPreCallHeap, id) === undefined) {
                found = true;
                return false;
              }
            }
            return true;
          },
          (id) => {
            if (D.overlayGetRaw(rawPreCallHeap, id) === undefined) {
              found = true;
              return false;
            }
            return true;
          }
        );
        if (found) return true;
        D.forEachCellValue(c, (fv) => {
          if (!found && hasFreshSiteRef(fv)) found = true;
        });
        return found;
      };
      const patchHasSiteRef = (pm, fpm) => {
        if (pm && pm.size > 0) {
          for (const [pk, pc] of pm) {
            if (D.overlayGetRaw(rawPreCallHeap, pk) === undefined) return true;
            if (cellHasSiteRef(pc)) return true;
          }
        }
        if (fpm && fpm.size > 0) {
          for (const [fk, delta] of fpm) {
            if (D.overlayGetRaw(rawPreCallHeap, fk) === undefined) return true;
            if (!delta) continue;
            if (delta.isRecencyJoinDelta) return true;
            if (delta.entries) {
              for (let ei = 0; ei < delta.entries.length; ei++) {
                const ent = delta.entries[ei];
                if (!ent) continue;
                if (ent.hasVal && hasFreshSiteRef(ent.val)) return true;
                if (ent.keyMeta && hasFreshSiteRef(ent.keyMeta)) return true;
              }
            }
          }
        }
        return false;
      };
      const effHeapCleanPost = effHeapClean &&
        !(writtenFieldPatch && writtenFieldPatch.size > 0) &&
        !(thrownFieldPatch && thrownFieldPatch.size > 0);
      const siteFreeEntry = !exactNoOpFlowReplay && !exitDynHasSiteRef && effHeapCleanPost && !returnsObjRef && !splitHasHeapOrSiteRef;
      const allocFreeMutator = !!(
        allocFreeWalk && !exactNoOpFlowReplay && !exitDynHasSiteRef &&
        !freshEnvSnapshot && !splitHasHeapOrSiteRef &&
        (!freshWriteKeys || freshWriteKeys.size === 0) &&
        (!freshThrownWriteKeys || freshThrownWriteKeys.size === 0)
      );
      let localAllocMutator = !siteFreeEntry && !allocFreeMutator &&
        canFpCache && !exactNoOpFlowReplay && !exitDynHasSiteRef &&
        !returnHasFreshSiteRef && !thrownHasCallScopedRef && !freshEnvSnapshot && !splitHasSiteRef &&
        (!freshWriteKeys || freshWriteKeys.size === 0) &&
        (!freshThrownWriteKeys || freshThrownWriteKeys.size === 0) &&
        (!deletedKeys || deletedKeys.length === 0) &&
        (!calleeStackAllocObjIds || calleeStackAllocObjIds.length === 0) &&
        (!calleeRecvAllocObjIds || calleeRecvAllocObjIds.length === 0) &&
        (!recencyJoinChecks || recencyJoinChecks.length === 0) &&
        (!calleeHoistedRecency || calleeHoistedRecency.length === 0) &&
        (!calleeUnaliasedObjIds || calleeUnaliasedObjIds.length === 0) &&
        (!calleeDeadGcObjIds || calleeDeadGcObjIds.length === 0) &&
        !patchHasSiteRef(writtenPatch, writtenFieldPatch) &&
        !patchHasSiteRef(thrownPatch, thrownFieldPatch);
      if (localAllocMutator && splitSummaries) {
        for (let bi = 0; bi < splitSummaries.length; bi++) {
          const sb = splitSummaries[bi];
          if (!sb) continue;
          if ((sb.freshWriteKeys && sb.freshWriteKeys.size > 0) ||
              (sb.deletedKeys && sb.deletedKeys.length > 0) ||
              patchHasSiteRef(sb.writtenPatch, sb.writtenFieldPatch)) {
            localAllocMutator = false;
            break;
          }
        }
      }
      const siteFreeCtx = siteFreeEntry || allocFreeMutator || localAllocMutator;
      const forInKeyFree = !!(siteFreeCtx || forInKeyFreeWalk);
      const effSiteCacheKey = forInKeyFree ? siteCacheKeyNoFk : siteCacheKey;
      const effFpSiteKey = forInKeyFree ? fpSiteKeyNoFk : fpSiteKey;
      const effFpAnyPSiteKey = forInKeyFree ? fpAnyPSiteKeyNoFk : fpAnyPSiteKey;
      const storeKey = isPureStore
        ? pureCacheKey
        : (siteFreeCtx ? baseCacheKey : effSiteCacheKey);
      const ctxSideEffects = collectCtxSideEffects(ctx, sideEffBefore);
      const readLogFullScan = !!(calleeReadLog && calleeReadLog._fullScan);
      let readKeysSet = null;
      if (!readLogFullScan && !isPureStore) {
        readKeysSet = new Set(calleeReadLog);
        if (splitExtraFpKeys) {
          for (const sk of splitExtraFpKeys) readKeysSet.add(sk);
        }
        if (writtenHeapKeys) {
          for (let wi = 0; wi < writtenHeapKeys.length; wi++) readKeysSet.add(writtenHeapKeys[wi]);
        }
        if (thrownHeapKeys) {
          for (let ti = 0; ti < thrownHeapKeys.length; ti++) readKeysSet.add(thrownHeapKeys[ti]);
        }
        if (hasUwWrites) readKeysSet.add('dom:__untracked_writes__');
      }
      const cacheEntry = {
        exitHeap: effHeapCleanPost ? null : rawExitHeap,
        writtenHeapKeys: effHeapCleanPost ? null : writtenHeapKeys,
        writtenPatch,
        freshWriteKeys,
        writtenFieldPatch,
        deletedKeys,
        thrownPatch,
        freshThrownWriteKeys,
        thrownFieldPatch,
        readSnap,
        readSnapAuxMasks,
        fieldReadSnap,
        uwReadSnap,
        readKeysSet,
        readLogFullScan,
        slotReadSnap,
        requiredMutCount: readCellHasRefinedProps ? preEp.mutCount : null,
        requiredEntryDynIdx,
        unhitEntryDynIdx,
        _hotIdx: 0,
        mutatedRefinements,
        isPureHit: isPureStore,
        forInKeyFree,
        envSnapshot: freshEnvSnapshot,
        returnValue: returnedRawThis ? null : calleeResult.returnValue,
        returnedRawThis,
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
        calledMemberKeys: (calleeCalledMemberKeys && calleeCalledMemberKeys.size > 0) ? new Set(calleeCalledMemberKeys) : null,
        calledUnknownMemberFns: (calleeCalledUnknownMemberFns && calleeCalledUnknownMemberFns.size > 0) ? new Set(calleeCalledUnknownMemberFns) : null,
        rootHeapUsedFns: calleeRootHeapUsedFns.size > 0 ? new Set(calleeRootHeapUsedFns) : null,
        recFpUsedFns: calleeRecFpUsedFns.size > 0 ? new Set(calleeRecFpUsedFns) : null,
        extraAncNeededFns: (calleeExtraAncNeededFns && calleeExtraAncNeededFns.size > 0)
          ? new Set(calleeExtraAncNeededFns) : null,
        nonCutoffStructFps: calleeNonCutoffStructFps.size > 0
          ? (() => {
              const m = new Map();
              for (const [fid, s] of calleeNonCutoffStructFps) m.set(fid, new Set(s));
              return m;
            })()
          : null,
        alwaysThrows: !!calleeResult.alwaysThrows,
        mayThrow: !!calleeResult.mayThrow,
        heapClean: effHeapCleanPost,
        hasCanonKeyOwners: !!(calleeResult && calleeResult.hasCanonKeyOwners),
        deadGcObjIds: entryDeadGcObjIds,
        unaliasedObjIds: calleeUnaliasedObjIds,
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
        recvAllocChecks: (calleeRecvAllocObjIds && calleeRecvAllocObjIds.length > 0)
          ? (() => {
              const checks = [];
              for (let ri = 0; ri < calleeRecvAllocObjIds.length; ri++) {
                const entry = calleeRecvAllocObjIds[ri];
                const bid = entry[0];
                const tids = entry[1];
                const preTids = [];
                for (let ti = 0; ti < tids.length; ti++) {
                  if (D.overlayGetRaw(rawPreCallHeap, tids[ti]) !== undefined) preTids.push(tids[ti]);
                }
                if (preTids.length > 0) {
                  checks.push(bid, preTids, recvAllocMask(rawPreCallHeap, preTids, bid));
                }
              }
              return checks.length > 0 ? checks : null;
            })()
          : null,
        requiredAllowDeepFalse: !!(calleeUsedRecvAllowDeepFalse &&
          state && state.callStack && state.callStack.length > 0 &&
          !callStackAllowsDeepPeerSlots(state.callStack, !!(ctx && ctx.step && ctx.step.inLoopBlock))),
        siteAllocDepthFns: (calleeSiteAllocDepthFns && calleeSiteAllocDepthFns.size > 0)
          ? new Set(calleeSiteAllocDepthFns) : null,
        siteCtxFlags: calleeSiteCtxFlags || 0,
        usedEnvCellFns: (calleeUsedEnvCellFns && calleeUsedEnvCellFns.size > 0)
          ? new Set(calleeUsedEnvCellFns) : null,
        taintReachChecks: hasTaintReachChecks
          ? (() => {
              const checks = new Array(calleeTaintReachChecks.length);
              for (let ti = 0; ti < calleeTaintReachChecks.length; ti++) {
                const tc = calleeTaintReachChecks[ti];
                const key = tc.roots.join('\x01') + '\x02' + (tc.stopIds ? tc.stopIds.join('\x01') : '');
                const fp = taintReachFingerprint(
                  collectReachableHeapTaintRaw(rawPreCallHeap, tc.roots, tc.stopIds, key, ctx),
                  ctx, !!exactNoOpFlowReplay, tc.baseLabels, tc.baseChains
                );
                checks[ti] = {
                  key,
                  roots: tc.roots,
                  stopIds: tc.stopIds,
                  baseLabels: tc.baseLabels || null,
                  baseChains: tc.baseChains || null,
                  fp,
                };
              }
              return checks;
            })()
          : null,
        recencyJoinChecks,
        saveOnlyFieldChecks,
        hoistedRecency: (calleeHoistedRecency && calleeHoistedRecency.length > 0) ? calleeHoistedRecency : null,
        shrunkArrLength: !!calleeShrunkArrLength,
        exitDynIdx: cachedExitDynIdx,
        ctxSideEffects,
      };
      if (ctx && ctx.gens && ctx.gens.jobSensitiveFns && ctx.gens.jobSensitiveFns.has(calleeFn)) {
        cacheEntry.requiredJobKey = ctx.gens.jobKey || '';
      }
      if (exactNoOpFlowReplay) {
        cacheEntry.exactFlowOnly = true;
        cacheEntry.exactFlowRollbackEpoch = ctx.epochs.recRollback || 0;
        cacheEntry.exactFlowTaintArr = ctx.taintFlows;
        cacheEntry.exactFlowTaintEnabled = ctx.taintEnabled !== false;
        cacheEntry.exactFlowInputKey = getFlowInputKey();
      }
      const curTopInLoop = !!(ctx && ctx.step && ctx.step.inLoopBlock) ||
        !!(state.callStack && state.callStack.length > 0 &&
        state.callStack[state.callStack.length - 1] &&
        state.callStack[state.callStack.length - 1].inLoop);
      const canPromoteObsOnly = !ancestorCutoffsClean && !passCacheHasCutoff &&
        !deferredOwnRecFixpoint && !exactNoOpFlowReplay &&
        Array.isArray(passCacheHitList) && passCacheHitList.length > 0;
      const isPassCacheStore = !ancestorCutoffsClean && !canPromoteObsOnly && !!passCacheStoreRf;
      if (canPromoteObsOnly) {
        cacheEntry.obsReplayList = passCacheHitList;
        if (!siteFreeCtx) cacheEntry.requiredSiteCtx = calleeSiteContextKey(state, calleeFn.id, cacheEntry.siteAllocDepthFns, cacheEntry.siteCtxFlags);
        if (cacheEntry.siteCtxFlags & 8) cacheEntry.requiredTopInLoop = curTopInLoop;
      } else if (isPassCacheStore) {
        let firstAncOnlyFns = null;
        if (Array.isArray(passCacheHitList) && passCacheHitList.length > 0) {
          for (let hi = 0; hi < passCacheHitList.length; hi++) {
            const h = passCacheHitList[hi];
            if (!h || !h.funcId) continue;
            if (calleeExtraAncNeededFns && calleeExtraAncNeededFns.has(h.funcId)) continue;
            if (calleeNonCutoffStructFps && calleeNonCutoffStructFps.has(h.funcId)) continue;
            if (!firstAncOnlyFns) firstAncOnlyFns = new Set();
            firstAncOnlyFns.add(h.funcId);
          }
        }
        cacheEntry.passMeta = {
          hitList: passCacheHitList,
          ancFrameSigs: buildAncFrameSigsMap(ctx, state.callStack, calleeCalledFns, calleeRootHeapUsedFns, calleeRecFpUsedFns, firstAncOnlyFns),
          firstAncOnlyFns,
          calledFns: cacheEntry.calledFns,
          calledMemberKeys: cacheEntry.calledMemberKeys,
          calledUnknownMemberFns: cacheEntry.calledUnknownMemberFns,
          siteAllocDepthFns: cacheEntry.siteAllocDepthFns,
          siteCtxFlags: cacheEntry.siteCtxFlags,
          siteCtxSuffix: siteFreeCtx ? null : calleeSiteContextKey(state, calleeFn.id, cacheEntry.siteAllocDepthFns, cacheEntry.siteCtxFlags),
          forInKey: forInKeyFree ? undefined : activeForInKey,
          topInLoop: (cacheEntry.siteCtxFlags & 8) ? curTopInLoop : null,
          ancPass1Cutoff: deferredOwnRecFixpoint,
        };
      } else {
        if (!siteFreeCtx) cacheEntry.requiredSiteCtx = calleeSiteContextKey(state, calleeFn.id, cacheEntry.siteAllocDepthFns, cacheEntry.siteCtxFlags);
        if (cacheEntry.siteCtxFlags & 8) cacheEntry.requiredTopInLoop = curTopInLoop;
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
        const isDirectHeadEntry = recordedIntoHeadRf === passCacheStoreRf;
        const isIntermediateEntry = !isDirectHeadEntry &&
          !passCacheStoreRf.topFallback &&
          passCacheStoreRf.pass >= 2 &&
          !!passCacheStoreRf.passCutoffSubsumeOk &&
          !exactNoOpFlowReplay &&
          !readLogFullScan;
        let hasOwnRfHit = false;
        let hasOtherBlockingHit = false;
        let otherObsHits = null;
        if (Array.isArray(passCacheHitList) && passCacheHitList.length > 0) {
          for (let hi = 0; hi < passCacheHitList.length; hi++) {
            const h = passCacheHitList[hi];
            if (!h) { hasOtherBlockingHit = true; break; }
            if (h.rf === passCacheStoreRf) {
              hasOwnRfHit = true;
            } else if (!h.cutoffInc && h.obsInc && (h.obsSnap || h.sccObsSnap)) {
              if (!otherObsHits) otherObsHits = [];
              otherObsHits.push(h);
            } else {
              hasOtherBlockingHit = true;
              break;
            }
          }
        }
        if ((siteFreeCtx || isDirectHeadEntry || isIntermediateEntry) && !exactNoOpFlowReplay && !deferredOwnRecFixpoint &&
            (isDirectHeadEntry || isIntermediateEntry) &&
            hasOwnRfHit && !hasOtherBlockingHit &&
            (!otherObsHits || siteFreeCtx)) {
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
            callStack: state.callStack,
            topInLoop: curTopInLoop,
            intermediate: !isDirectHeadEntry,
            siteFreeEntry,
            obsReplayList: otherObsHits,
          });
        }
      }
      const storeMapSlot = (map, k, entry, appendList) => {
        putMapSlot(map, k, entry, appendList);
        if (promotableWrites && map === storeTargetMap) {
          promotableWrites.push({
            kind: 'map',
            key: k,
            entry,
            appendList: !!appendList,
            isPureSlot: k.indexOf('|h=') === -1,
          });
        }
      };
      const storeFpBucket = (map, fpKey, entry, snap) => {
        putFpBucket(map, fpKey, entry, snap);
        if (promotableWrites && map === storeTargetMap) {
          promotableWrites.push({ kind: 'fp', key: fpKey, entry, snap });
        }
      };
      if (ctx.profiler) {
        profilerRecordSummaryStore(ctx.profiler, calleeFn, {
          argsFp: cacheArgsFp,
          epochKey,
          pathKey,
          siteId: instr._id,
          forInKey: activeForInKey || null,
          heapTag,
          inPassCache: isPassCacheStore,
        });
      }
      const hasStackAllocChecks = !!(cacheEntry.stackAllocChecks && cacheEntry.stackAllocChecks.length > 0);
      const hasRecvAllocChecks = !!(cacheEntry.recvAllocChecks && cacheEntry.recvAllocChecks.length > 0);
      const hasRecencyJoinChecks = !!(cacheEntry.recencyJoinChecks && cacheEntry.recencyJoinChecks.length > 0);
      const hasSaveOnlyFieldChecks = !!(cacheEntry.saveOnlyFieldChecks && cacheEntry.saveOnlyFieldChecks.length > 0);
      const hasHoistedRecency = !!(cacheEntry.hoistedRecency && cacheEntry.hoistedRecency.length > 0);
      const hasUnaliasedObjIds = !!(cacheEntry.unaliasedObjIds && cacheEntry.unaliasedObjIds.length > 0);
      const hasRequiredEntryDynIdx = !!(cacheEntry.requiredEntryDynIdx && cacheEntry.requiredEntryDynIdx.length > 0);
      const hasUnhitEntryDynIdx = !!(cacheEntry.unhitEntryDynIdx && cacheEntry.unhitEntryDynIdx.length > 0);
      const hasSiteCtxGuard = cacheEntry.requiredSiteCtx != null || cacheEntry.requiredTopInLoop != null;
      const needListSlot = !!(isPassCacheStore || hasSiteCtxGuard || hasStackAllocChecks || hasRecvAllocChecks || cacheEntry.requiredAllowDeepFalse || hasTaintReachChecks || hasRecencyJoinChecks || hasSaveOnlyFieldChecks || hasHoistedRecency || hasUnaliasedObjIds || hasRequiredEntryDynIdx || hasUnhitEntryDynIdx);
      if (isPureStore && anyPathAllowed && pureAnyPathKey) {
        storeMapSlot(storeTargetMap, pureAnyPathKey, cacheEntry, !!(testedSymsForEntry || needListSlot));
      } else {
        storeMapSlot(storeTargetMap, storeKey, cacheEntry, needListSlot);
      }
      if (canFpCache && readSnap) {
        const fpStoreKey = anyPathAllowed
          ? (siteFreeCtx ? fpAnyPBaseKey : effFpAnyPSiteKey)
          : (siteFreeCtx ? fpBaseKey : effFpSiteKey);
        storeFpBucket(storeTargetMap, fpStoreKey, cacheEntry, readSnap);
        // Store unified structural summaries across V.OBJECT, V.DISJUNCT, V.CLOSURE,
        // ClosureCell, Event, and captured objects: unpinned read-only and
        // alloc-free mutated/returned canonicals share summaries across call sites
        // via simultaneous N-object remapping (`$A0..$Ak`) while pinned canonicals
        // preserve exact identity and non-aliasing against `otherObjIdSets`.
        const canStructBase = !!(
          effThrownClean && !splitSummaries && !freshEnvSnapshot &&
          !thrownHasCallScopedRef && !hasRequiredEntryDynIdx && !hasSaveOnlyFieldChecks &&
          !cachedExitDynIdx && !cacheEntry.exactFlowOnly && !exactNoOpFlowReplay &&
          !cacheEntry.hoistedRecency && !cacheEntry.paramAddedSan && !cacheEntry.paramTruth &&
          (cacheEntry.heapClean || cacheEntry.writtenPatch || cacheEntry.writtenFieldPatch || cacheEntry.deletedKeys)
        );
        if (canStructBase) {
          const sc = getStructCanon();
          if (sc) {
            const canonOids = sc.canonOids;
            const canonCells = sc.canonCells;
            const canonMeta = sc.canonMeta;
            const nCanon = canonOids.length;
            const idxOfCanon = (oid) => {
              if (typeof oid !== 'string') return -1;
              const idx = sc.oidToCanonIdx.get(oid);
              return idx === undefined ? -1 : idx;
            };
            const pinnedArr = new Uint8Array(nCanon);
            const canonReadSpecs = new Array(nCanon).fill(null);
            const otherReadSnap = [];
            let otherMasksArr = null;
            let anyNonAllOther = false;
            const otherObjIdSets = [];
            let otherObjIdSetsSeen = null;
            let extraObjIds = null;
            let extraSeen = null;
            let extraStk = null;
            const addOtherSet = (s) => {
              if (!s || s.size === 0) return true;
              for (let ci = 0; ci < nCanon; ci++) {
                if (s.has(canonOids[ci])) pinnedArr[ci] = 1;
              }
              if (otherObjIdSets.length === 1 && otherObjIdSets[0] === s) return true;
              if (otherObjIdSets.length >= 2) {
                if (!otherObjIdSetsSeen) otherObjIdSetsSeen = new Set(otherObjIdSets);
                if (otherObjIdSetsSeen.has(s)) return true;
                otherObjIdSetsSeen.add(s);
              }
              otherObjIdSets.push(s);
              return true;
            };
            const addExtraId = (oid) => {
              if (typeof oid !== 'string') return true;
              const cIdx = idxOfCanon(oid);
              if (cIdx >= 0) {
                pinnedArr[cIdx] = 1;
                return true;
              }
              if (!extraObjIds) extraObjIds = new Set();
              extraObjIds.add(oid);
              return true;
            };
            const addExtraVal = (v) => {
              if (!v || typeof v !== 'object') return;
              const vk = v.kind;
              if (vk === D.V.BOTTOM) return;
              if (vk === D.V.OBJECT || vk === D.V.KEY_LIST) {
                if (v.objId) addExtraId(v.objId);
                if (!hasExtraValIdFacets(v)) return;
              } else if (vk !== D.V.DISJUNCT && vk !== D.V.CLOSURE) {
                if (!hasExtraValIdFacets(v)) return;
              } else if (vk === D.V.CLOSURE && (!v.captures || v.captures.length === 0) && !hasExtraValIdFacets(v)) {
                return;
              }
              if (!extraObjIds) extraObjIds = new Set();
              if (!extraSeen) { extraSeen = new Set(); extraStk = []; }
              collectValObjIds(v, extraObjIds, extraSeen, extraStk);
            };
            const extractFieldCellRefs = (fc, fNames, onIdFn, onValFn) => {
              if (!fc) return;
              const ps = D.cellProtos(fc);
              for (let pi = 0; pi < ps.length; pi++) onIdFn(ps[pi]);
              if (fc.copiedFrom && fc.copiedFrom.srcId) onIdFn(fc.copiedFrom.srcId);
              if (fc.cwCopiedFrom && fc.cwCopiedFrom.srcId) onIdFn(fc.cwCopiedFrom.srcId);
              if (Array.isArray(fc.classChain)) {
                for (let ci = 0; ci < fc.classChain.length; ci++) onIdFn(fc.classChain[ci]);
              }
              if (fc.kind === 'Map' || fc.kind === 'WeakMap' || fc.kind === 'WeakSet') {
                if (fc.entries) {
                  for (const ek in fc.entries) {
                    if (ek.startsWith('obj:')) onIdFn(ek.slice(4));
                    else if (ek.startsWith('fn:')) onIdFn(ek.slice(3));
                  }
                }
                if (fc.maybeAbsentEntries) {
                  for (const ek of fc.maybeAbsentEntries) {
                    if (ek.startsWith('obj:')) onIdFn(ek.slice(4));
                    else if (ek.startsWith('fn:')) onIdFn(ek.slice(3));
                  }
                }
              }
              if (fc.fields) {
                for (let ni = 0; ni < fNames.length; ni++) {
                  onValFn(fc.fields[fNames[ni]]);
                }
              }
              const maps = D.CELL_VALUE_MAPS;
              for (let mi = 1; mi < maps.length; mi++) {
                const cm = fc[maps[mi]];
                if (!cm) continue;
                for (const ck in cm) onValFn(cm[ck]);
              }
            };
            for (let si = 0; si < readSnap.length; si += 2) {
              const rk = readSnap[si];
              const rc = readSnap[si + 1];
              const m = readSnapAuxMasks ? readSnapAuxMasks[si >> 1] : D.AUX_META_ALL;
              const cIdx = idxOfCanon(rk);
              if (cIdx >= 0) {
                canonReadSpecs[cIdx] = { kind: 'full', cell: rc, auxMask: m, canonRemapped: false };
              } else {
                addExtraId(rk);
                if (rc) visitCellObjIds(rc, addOtherSet, addExtraId);
                otherReadSnap.push(rk, rc);
                if (m !== D.AUX_META_ALL) anyNonAllOther = true;
                if (anyNonAllOther) {
                  if (!otherMasksArr) otherMasksArr = new Array((otherReadSnap.length >> 1) - 1).fill(D.AUX_META_ALL);
                  otherMasksArr.push(m);
                }
              }
            }
            const otherReadSnapAuxMasks = otherMasksArr ? Uint8Array.from(otherMasksArr) : null;
            let otherFieldReadSnap = null;
            if (fieldReadSnap && fieldReadSnap.length > 0) {
              for (let fi = 0; fi < fieldReadSnap.length; fi += 4) {
                const fk = fieldReadSnap[fi];
                const fc = fieldReadSnap[fi + 1];
                const fNames = fieldReadSnap[fi + 2];
                const fMask = fieldReadSnap[fi + 3];
                const cIdx = idxOfCanon(fk);
                if (cIdx >= 0) {
                  if (!canonReadSpecs[cIdx]) {
                    canonReadSpecs[cIdx] = { kind: 'field', cell: fc, fieldNames: fNames, auxMask: fMask, canonRemapped: false };
                  }
                } else {
                  addExtraId(fk);
                  extractFieldCellRefs(fc, fNames, addExtraId, addExtraVal);
                  if (!otherFieldReadSnap) otherFieldReadSnap = [];
                  otherFieldReadSnap.push(fk, fc, fNames, fMask);
                }
              }
            }
            // Extract every object/fn/env ID referenced INSIDE read canonical
            // cells. Non-canonical refs stay unaliased (`otherObjIdSets`);
            // inter-canonical refs (`$A0..$Ak`) are alpha-renamed inside
            // `spec.cell` using `sc.oidToCanon` so captured/nested canonical
            // objects (e.g. an Env/ClosureCell pointing to `$A3`) do not pin
            // `$A3` (falling back to pinning only when the cell is UNMAPPABLE).
            let specCanonRefs = null;
            let specTmpSet = null;
            let specTmpSeen = null;
            let specTmpStk = null;
            for (let ci = 0; ci < nCanon; ci++) {
              const spec = canonReadSpecs[ci];
              if (!spec || !spec.cell) continue;
              const recordCanonRef = (j) => {
                if (!specCanonRefs) specCanonRefs = new Array(nCanon).fill(null);
                if (!specCanonRefs[ci]) specCanonRefs[ci] = [];
                specCanonRefs[ci].push(j);
              };
              const onCanonSpecId = (oid) => {
                if (typeof oid !== 'string') return true;
                const j = idxOfCanon(oid);
                if (j >= 0) {
                  recordCanonRef(j);
                  return true;
                }
                if (!extraObjIds) extraObjIds = new Set();
                extraObjIds.add(oid);
                return true;
              };
              if (spec.kind === 'full') {
                visitCellObjIds(spec.cell, (s) => {
                  if (!s || s.size === 0) return true;
                  let anyC = false;
                  for (let j = 0; j < nCanon; j++) {
                    if (s.has(canonOids[j])) {
                      anyC = true;
                      recordCanonRef(j);
                    }
                  }
                  if (!anyC) {
                    addOtherSet(s);
                  } else {
                    for (const oid of s) {
                      if (idxOfCanon(oid) < 0) {
                        if (!extraObjIds) extraObjIds = new Set();
                        extraObjIds.add(oid);
                      }
                    }
                  }
                  return true;
                }, onCanonSpecId);
              } else {
                const onCanonSpecVal = (v) => {
                  if (!v || typeof v !== 'object') return;
                  const vk = v.kind;
                  if (vk === D.V.BOTTOM) return;
                  if (vk === D.V.OBJECT || vk === D.V.KEY_LIST) {
                    if (v.objId) onCanonSpecId(v.objId);
                    if (!hasExtraValIdFacets(v)) return;
                  } else if (vk !== D.V.DISJUNCT && vk !== D.V.CLOSURE) {
                    if (!hasExtraValIdFacets(v)) return;
                  } else if (vk === D.V.CLOSURE && (!v.captures || v.captures.length === 0) && !hasExtraValIdFacets(v)) {
                    return;
                  }
                  if (!specTmpSet) { specTmpSet = new Set(); specTmpSeen = new Set(); specTmpStk = []; }
                  else { specTmpSet.clear(); specTmpSeen.clear(); specTmpStk.length = 0; }
                  collectValObjIds(v, specTmpSet, specTmpSeen, specTmpStk);
                  for (const oid of specTmpSet) onCanonSpecId(oid);
                };
                extractFieldCellRefs(spec.cell, spec.fieldNames, onCanonSpecId, onCanonSpecVal);
              }
            }
            let readRemapMemo = null;
            if (specCanonRefs) {
              readRemapMemo = new Map();
              for (let ci = 0; ci < nCanon; ci++) {
                const refs = specCanonRefs[ci];
                if (!refs || refs.length === 0) continue;
                const spec = canonReadSpecs[ci];
                const remappedCell = spec.kind === 'full'
                  ? remapObjIdsInCell(spec.cell, sc.oidToCanon, readRemapMemo)
                  : remapObjIdsInCellFields(spec.cell, spec.fieldNames, sc.oidToCanon, readRemapMemo);
                if (remappedCell !== UNMAPPABLE) {
                  spec.cell = remappedCell;
                  spec.canonRemapped = true;
                } else {
                  for (let ri = 0; ri < refs.length; ri++) pinnedArr[refs[ri]] = 1;
                }
              }
            }
            let stSlotReadSnap = slotReadSnap;
            let slotReadSnapCanonRemapped = false;
            if (slotReadSnap && slotReadSnap.length > 0) {
              let slotCanonRefs = null;
              for (let si = 1; si < slotReadSnap.length; si += 2) {
                const sv = slotReadSnap[si];
                if (!sv || typeof sv !== 'object' || sv.kind === D.V.BOTTOM) continue;
                if (!specTmpSet) { specTmpSet = new Set(); specTmpSeen = new Set(); specTmpStk = []; }
                else { specTmpSet.clear(); specTmpSeen.clear(); specTmpStk.length = 0; }
                collectValObjIds(sv, specTmpSet, specTmpSeen, specTmpStk);
                for (const oid of specTmpSet) {
                  const j = idxOfCanon(oid);
                  if (j >= 0) {
                    if (!slotCanonRefs) slotCanonRefs = new Map();
                    let list = slotCanonRefs.get(si);
                    if (!list) { list = []; slotCanonRefs.set(si, list); }
                    list.push(j);
                  } else {
                    if (!extraObjIds) extraObjIds = new Set();
                    extraObjIds.add(oid);
                  }
                }
              }
              if (slotCanonRefs) {
                if (!readRemapMemo) readRemapMemo = new Map();
                const remappedSlots = slotReadSnap.slice();
                let allMapped = true;
                for (const [si, refs] of slotCanonRefs) {
                  const mv = remapObjIdsInVal(slotReadSnap[si], sc.oidToCanon, readRemapMemo);
                  if (mv !== UNMAPPABLE) {
                    remappedSlots[si] = mv;
                  } else {
                    allMapped = false;
                    for (let ri = 0; ri < refs.length; ri++) pinnedArr[refs[ri]] = 1;
                  }
                }
                if (allMapped) {
                  stSlotReadSnap = remappedSlots;
                  slotReadSnapCanonRemapped = true;
                } else {
                  for (const refs of slotCanonRefs.values()) {
                    for (let ri = 0; ri < refs.length; ri++) pinnedArr[refs[ri]] = 1;
                  }
                }
              }
            }
            // Add non-canonical IDs from callee's own closureCaptures + any
            // `envCellId` whose `declFnId` was actually read from `nextEnvCells`.
            if (closureCaptures && closureCaptures.length > 0) {
              const capNonCanonTmp = new Set();
              for (let ci = 0; ci < closureCaptures.length; ci++) {
                const cap = closureCaptures[ci];
                if (!cap) continue;
                const cIdx = typeof cap.slotKey === 'string' ? cap.slotKey.indexOf(':') : -1;
                const declFnId = cIdx > 0 ? cap.slotKey.slice(0, cIdx) : null;
                const envUsed = !declFnId || !!(calleeUsedEnvCellFns && calleeUsedEnvCellFns.has(declFnId));
                if (envUsed) {
                  if (cap.envCellId) addExtraId(cap.envCellId);
                  if (cap.envCellIds) for (const eid of cap.envCellIds) addExtraId(eid);
                }
                if (cap.innerReg != null) {
                  collectValObjIds(D.getReg(calleeInit, cap.innerReg), capNonCanonTmp);
                }
              }
              for (const oid of capNonCanonTmp) {
                if (!sc.oidToCanon.has(oid)) addExtraId(oid);
              }
            }
            if (sc.excludedOids) {
              for (const oid of sc.excludedOids) addExtraId(oid);
            }
            if (calleeUnaliasedObjIds) {
              for (let ui = 0; ui < calleeUnaliasedObjIds.length; ui++) addExtraId(calleeUnaliasedObjIds[ui]);
            }
            if (entryDeadGcObjIds) {
              for (let gi = 0; gi < entryDeadGcObjIds.length; gi++) addExtraId(entryDeadGcObjIds[gi]);
            }
            if (cacheEntry.stackAllocChecks) {
              for (let si = 0; si < cacheEntry.stackAllocChecks.length; si += 2) {
                const bid = cacheEntry.stackAllocChecks[si];
                addExtraId(typeof bid === 'string' && bid.charCodeAt(0) === 1 ? bid.slice(1) : bid);
              }
            }
            if (cacheEntry.recvAllocChecks) {
              for (let ri = 0; ri < cacheEntry.recvAllocChecks.length; ri += 3) {
                addExtraId(cacheEntry.recvAllocChecks[ri]);
                const tids = cacheEntry.recvAllocChecks[ri + 1];
                for (let ti = 0; ti < tids.length; ti++) addExtraId(tids[ti]);
              }
            }
            if (cacheEntry.taintReachChecks) {
              for (let ti = 0; ti < cacheEntry.taintReachChecks.length; ti++) {
                const chk = cacheEntry.taintReachChecks[ti];
                if (chk.roots) {
                  for (let ri = 0; ri < chk.roots.length; ri++) {
                    if (idxOfCanon(chk.roots[ri]) < 0) addExtraId(chk.roots[ri]);
                  }
                }
                if (chk.stopIds) {
                  for (let si = 0; si < chk.stopIds.length; si++) {
                    if (idxOfCanon(chk.stopIds[si]) < 0) addExtraId(chk.stopIds[si]);
                  }
                }
              }
            }
            if (cacheEntry.recencyJoinChecks) {
              for (let ri = 0; ri < cacheEntry.recencyJoinChecks.length; ri += 2) {
                const rawBid = cacheEntry.recencyJoinChecks[ri];
                addExtraId(typeof rawBid === 'string' && rawBid.charCodeAt(0) === 2 ? rawBid.slice(1) : rawBid);
              }
            }
            if (freshWriteKeys) {
              for (const fk of freshWriteKeys) {
                const cIdx = idxOfCanon(fk);
                if (cIdx >= 0) pinnedArr[cIdx] = 1;
              }
            }
            if (freshThrownWriteKeys) {
              for (const fk of freshThrownWriteKeys) {
                const cIdx = idxOfCanon(fk);
                if (cIdx >= 0) pinnedArr[cIdx] = 1;
              }
            }
            if (ctxSideEffects) {
              if (ctxSideEffects.jsonEscDelta) {
                for (let i = 0; i < ctxSideEffects.jsonEscDelta.length; i++) addExtraId(ctxSideEffects.jsonEscDelta[i]);
              }
              if (ctxSideEffects.jsonProtoEscDelta) {
                for (let i = 0; i < ctxSideEffects.jsonProtoEscDelta.length; i++) addExtraId(ctxSideEffects.jsonProtoEscDelta[i]);
              }
              if (ctxSideEffects.skDelta) {
                for (let i = 0; i < ctxSideEffects.skDelta.length; i++) addExtraId(ctxSideEffects.skDelta[i]);
              }
              if (ctxSideEffects.pwDelta) {
                for (let i = 0; i < ctxSideEffects.pwDelta.length; i++) {
                  const [pk, ents] = ctxSideEffects.pwDelta[i];
                  addExtraId(pk);
                  if (Array.isArray(ents)) {
                    for (let ei = 0; ei < ents.length; ei++) {
                      const ent = ents[ei];
                      if (!ent) continue;
                      if (ent.target) addExtraVal(ent.target);
                      if (ent.keyVal) addExtraVal(ent.keyVal);
                      if (ent.value) addExtraVal(ent.value);
                    }
                  }
                }
              }
            }

            let hasPassCutoff = false;
            const pinObsStructIds = (obs) => {
              if (!obs) return;
              if (obs.argWriteTargetOids) {
                for (const oidSet of obs.argWriteTargetOids.values()) {
                  if (!oidSet) continue;
                  for (const oid of oidSet) {
                    const ci = idxOfCanon(oid);
                    if (ci >= 0) pinnedArr[ci] = 1;
                  }
                }
              }
              if (obs.argProtoMutated) {
                for (const pm of obs.argProtoMutated.values()) {
                  if (!pm) continue;
                  if (pm.protoIds) {
                    for (const oid of pm.protoIds) {
                      const ci = idxOfCanon(oid);
                      if (ci >= 0) pinnedArr[ci] = 1;
                    }
                  }
                }
              }
              if (obs.cells) {
                for (const [oid, cell] of obs.cells) {
                  const ci = idxOfCanon(oid);
                  if (ci >= 0) pinnedArr[ci] = 1;
                  if (cell) visitCellObjIds(cell, (s) => { for (let j = 0; j < nCanon; j++) if (s.has(canonOids[j])) pinnedArr[j] = 1; return true; }, (id) => { const j = idxOfCanon(id); if (j >= 0) pinnedArr[j] = 1; return true; });
                }
              }
              const obsVals = new Set();
              if (obs.ret) collectValObjIds(obs.ret, obsVals);
              if (obs.argWrites) {
                for (const v of obs.argWrites.values()) {
                  if (v) collectValObjIds(v, obsVals);
                }
              }
              if (obs.argSymMutated) {
                for (const sm of obs.argSymMutated.values()) {
                  if (!sm) continue;
                  if (sm.syms) {
                    for (const v of sm.syms.values()) {
                      if (v) collectValObjIds(v, obsVals);
                    }
                  }
                  if (sm.anySymbol) collectValObjIds(sm.anySymbol, obsVals);
                }
              }
              for (const id of obsVals) {
                const ci = idxOfCanon(id);
                if (ci >= 0) pinnedArr[ci] = 1;
              }
            };
            if (isPassCacheStore && Array.isArray(passCacheHitList)) {
              for (let hi = 0; hi < passCacheHitList.length; hi++) {
                const h = passCacheHitList[hi];
                if (!h) continue;
                if (h.obsInc && (h.obsSnap || h.sccObsSnap)) {
                  if (h.obsSnap) pinObsStructIds(h.obsSnap);
                  if (h.sccObsSnap) {
                    for (const [, mSnap] of h.sccObsSnap) pinObsStructIds(mSnap);
                  }
                }
                if (h.cutoffInc) hasPassCutoff = true;
              }
            }
            if (Array.isArray(cacheEntry.obsReplayList)) {
              for (let oi = 0; oi < cacheEntry.obsReplayList.length; oi++) {
                const h = cacheEntry.obsReplayList[oi];
                if (!h || !h.obsInc) continue;
                if (h.obsSnap) pinObsStructIds(h.obsSnap);
                if (h.sccObsSnap) {
                  for (const [, mSnap] of h.sccObsSnap) pinObsStructIds(mSnap);
                }
              }
            }

            // Fold `extraObjIds` into `otherObjIdSets` (pins any canonical ID
            // present in `extraObjIds` so non-canonical reads never alias).
            if (extraObjIds) addOtherSet(extraObjIds);

            let anyUnpinnedEarly = false;
            for (let ci = 0; ci < nCanon; ci++) {
              if (!pinnedArr[ci]) { anyUnpinnedEarly = true; break; }
            }

            // Collect all IDs touched by outputs (mutated keys + values in
            // returnValue, thrownValue, writtenPatch, writtenFieldPatch).
            const outputIds = new Set();
            const mutatedKeysSet = new Set();
            if (anyUnpinnedEarly) {
              const outSeen = new Set();
              const outStk = [];
              const collectOutCell = (cell) => {
                if (!cell) return;
                visitCellObjIds(cell, (s) => { for (const id of s) outputIds.add(id); return true; }, (id) => { outputIds.add(id); return true; });
              };
              if (cacheEntry.writtenHeapKeys) {
                for (let wi = 0; wi < cacheEntry.writtenHeapKeys.length; wi++) {
                  const wk = cacheEntry.writtenHeapKeys[wi];
                  outputIds.add(wk);
                  mutatedKeysSet.add(wk);
                }
              }
              if (cacheEntry.deletedKeys) {
                for (let di = 0; di < cacheEntry.deletedKeys.length; di++) {
                  const dk = cacheEntry.deletedKeys[di];
                  outputIds.add(dk);
                  mutatedKeysSet.add(dk);
                }
              }
              if (cacheEntry.writtenPatch) {
                for (const [wk, wc] of cacheEntry.writtenPatch) {
                  outputIds.add(wk);
                  mutatedKeysSet.add(wk);
                  collectOutCell(wc);
                }
              }
              if (cacheEntry.writtenFieldPatch) {
                for (const [wk, delta] of cacheEntry.writtenFieldPatch) {
                  outputIds.add(wk);
                  mutatedKeysSet.add(wk);
                  if (delta && delta.isRecencyJoinDelta && delta.summaryCell) {
                    collectOutCell(delta.summaryCell);
                  } else if (delta && Array.isArray(delta.entries)) {
                    for (let ei = 0; ei < delta.entries.length; ei++) {
                      const ent = delta.entries[ei];
                      if (!ent) continue;
                      if (ent.hasVal && ent.val) collectValObjIds(ent.val, outputIds, outSeen, outStk);
                      if (ent.keyMeta) collectValObjIds(ent.keyMeta, outputIds, outSeen, outStk);
                    }
                  }
                }
              }
              if (cacheEntry.returnValue) collectValObjIds(cacheEntry.returnValue, outputIds, outSeen, outStk);
              if (cacheEntry.thrownValue) collectValObjIds(cacheEntry.thrownValue, outputIds, outSeen, outStk);
            }

            const canRemapOutputs = !!(
              anyUnpinnedEarly &&
              !cacheEntry.hasCanonKeyOwners &&
              (!ctxSideEffects || (!ctxSideEffects.pwDelta && !ctxSideEffects.jsonEscDelta &&
                !ctxSideEffects.jsonProtoEscDelta && !ctxSideEffects.skDelta && !ctxSideEffects.invDelta))
            );
            const thisOidsFor1Obj = (anyUnpinnedEarly && !allocFreeWalk && !siteFreeCtx && eff && eff.observesThis && thisValue)
              ? (() => { const s = new Set(); collectValObjIds(thisValue, s); return s; })()
              : null;
            let hasClosureEnvOutput = false;
            if (anyUnpinnedEarly && !allocFreeWalk && !siteFreeCtx && Array.isArray(closureCaptures) && closureCaptures.length > 0) {
              for (const oid of outputIds) {
                if (typeof oid !== 'string' || oid.indexOf('@e:') === -1) continue;
                if (walkClosureEnvAllocs === true ||
                    (walkClosureEnvAllocs && walkClosureEnvAllocs.has(oid)) ||
                    D.overlayGetRaw(rawPreCallHeap, oid) === undefined ||
                    (mutatedKeysSet.has(oid) && !sc.oidToCanon.has(oid))) {
                  hasClosureEnvOutput = true;
                  break;
                }
              }
            }
            const capOidsForClosureEnv = hasClosureEnvOutput
              ? (() => {
                  for (let ci = 0; ci < closureCaptures.length; ci++) {
                    const cap = closureCaptures[ci];
                    const cv = (cap && cap.innerReg != null) ? D.getReg(calleeInit, cap.innerReg) : null;
                    if (!cv || cv.kind === D.V.BOTTOM) continue;
                    const cVars = D.disjunctVariants(cv);
                    if (cVars.length === 0) continue;
                    let allCc = true;
                    const oids = new Set();
                    for (let vi = 0; vi < cVars.length; vi++) {
                      const v = cVars[vi];
                      if (!v || v.kind !== D.V.OBJECT || typeof v.objId !== 'string' ||
                          !v.objId.startsWith('O:cc:') ||
                          (v.objId.indexOf('@c') === -1 && v.objId.indexOf('@p') === -1)) {
                        allCc = false;
                        break;
                      }
                      oids.add(v.objId);
                    }
                    if (allCc && oids.size > 0) return oids;
                  }
                  return null;
                })()
              : null;
            for (let ci = 0; ci < nCanon; ci++) {
              if (pinnedArr[ci]) continue;
              const oid = canonOids[ci];
              const meta = canonMeta[ci];
              if (meta.isFnCell) {
                const protoId = oid + ':proto';
                if ((readKeysSet && readKeysSet.has(protoId)) ||
                    (extraObjIds && extraObjIds.has(protoId)) ||
                    outputIds.has(protoId)) {
                  pinnedArr[ci] = 1;
                  continue;
                }
              }
              if (thisOidsFor1Obj && (oid.startsWith('O:n:') || oid.startsWith('O:a:')) && thisOidsFor1Obj.has(oid)) {
                pinnedArr[ci] = 1;
                continue;
              }
              if (capOidsForClosureEnv && capOidsForClosureEnv.has(oid)) {
                pinnedArr[ci] = 1;
                continue;
              }
              if (outputIds.has(oid)) {
                if (!canRemapOutputs ||
                    (meta.isFnCell && mutatedKeysSet.has(oid)) ||
                    (meta.isEnv && !canonCells[ci] && mutatedKeysSet.has(oid)) ||
                    (((canonCells[ci] && canonCells[ci].kind === 'Arguments') || oid.startsWith('O:args:')) && mutatedKeysSet.has(oid))) {
                  pinnedArr[ci] = 1;
                  continue;
                }
                if (mutatedKeysSet.has(oid) &&
                    ((ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(oid)) ||
                     (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(oid)))) {
                  pinnedArr[ci] = 1;
                  continue;
                }
              }
            }

            let remapIndices = [];
            for (let ci = 0; ci < nCanon; ci++) {
              if (!pinnedArr[ci] && outputIds.has(canonOids[ci])) remapIndices.push(ci);
            }
            let stRet = cacheEntry.returnValue;
            let stThr = cacheEntry.thrownValue;
            let stWP = cacheEntry.writtenPatch;
            let stWFP = cacheEntry.writtenFieldPatch;
            let stWHK = cacheEntry.writtenHeapKeys;
            let stDK = cacheEntry.deletedKeys;
            if (remapIndices.length > 0) {
              const fwdMap = new Map();
              for (let ri = 0; ri < remapIndices.length; ri++) {
                const ci = remapIndices[ri];
                fwdMap.set(canonOids[ci], '$A' + ci);
              }
              const mRet = stRet ? remapObjIdsInVal(stRet, fwdMap) : null;
              const mThr = stThr ? remapObjIdsInVal(stThr, fwdMap) : null;
              const mWP = remapObjIdsInPatchMap(stWP, fwdMap);
              const mWFP = remapObjIdsInFieldPatchMap(stWFP, fwdMap);
              if (mRet !== UNMAPPABLE && mThr !== UNMAPPABLE && mWP !== UNMAPPABLE && mWFP !== UNMAPPABLE) {
                stRet = mRet;
                stThr = mThr;
                stWP = mWP;
                stWFP = mWFP;
                stWHK = remapObjIdsInKeyList(stWHK, fwdMap);
                stDK = remapObjIdsInKeyList(stDK, fwdMap);
              } else {
                // Fall back seamlessly to pinning the unmappable outputs.
                for (let ri = 0; ri < remapIndices.length; ri++) pinnedArr[remapIndices[ri]] = 1;
                remapIndices = [];
              }
            }

            let unpinnedCount = 0;
            let anyPinned = false;
            for (let ci = 0; ci < nCanon; ci++) {
              if (pinnedArr[ci]) anyPinned = true;
              else unpinnedCount++;
            }
            if (unpinnedCount > 0) {
              let fixedCanonOids = null;
              if (anyPinned) {
                fixedCanonOids = new Array(nCanon);
                for (let ci = 0; ci < nCanon; ci++) {
                  fixedCanonOids[ci] = pinnedArr[ci] ? canonOids[ci] : null;
                }
              }
              let mutatedCanonIndices = null;
              if (remapIndices.length > 0) {
                for (let ri = 0; ri < remapIndices.length; ri++) {
                  const ci = remapIndices[ri];
                  if (mutatedKeysSet.has(canonOids[ci])) {
                    if (!mutatedCanonIndices) mutatedCanonIndices = [];
                    mutatedCanonIndices.push(ci);
                  }
                }
              }
              let cutoffHeadSpecs = null;
              if (isPassCacheStore && hasPassCutoff && Array.isArray(passCacheHitList)) {
                const chRemapMemo = readRemapMemo || new Map();
                for (let hi = 0; hi < passCacheHitList.length; hi++) {
                  const h = passCacheHitList[hi];
                  if (!h || !h.cutoffInc || !h.rf || !h.rf.headFrame) continue;
                  const headHeapRaw = h.rf.headFrame.rootHeap
                    ? D.overlayWithoutReadLog(h.rf.headFrame.rootHeap) : null;
                  for (let ci = 0; ci < nCanon; ci++) {
                    if (pinnedArr[ci]) continue;
                    const rawHeadCell = headHeapRaw ? D.overlayGetRaw(headHeapRaw, canonOids[ci]) : undefined;
                    let headCell = rawHeadCell;
                    let headCanonRemapped = false;
                    if (rawHeadCell) {
                      const mHead = remapObjIdsInCell(rawHeadCell, sc.oidToCanon, chRemapMemo);
                      if (mHead !== UNMAPPABLE && mHead !== rawHeadCell) {
                        headCell = mHead;
                        headCanonRemapped = true;
                      }
                    }
                    if (!cutoffHeadSpecs) cutoffHeadSpecs = [];
                    cutoffHeadSpecs.push({
                      rfIdx: hi,
                      ci,
                      cell: headCell,
                      canonRemapped: headCanonRemapped,
                    });
                  }
                }
              }
              let stTaintReachChecks = cacheEntry.taintReachChecks;
              let taintReachCanonRemapped = false;
              if (cacheEntry.taintReachChecks && cacheEntry.taintReachChecks.length > 0) {
                const remapTrArr = (arr) => {
                  if (!arr) return null;
                  let out = null;
                  for (let i = 0; i < arr.length; i++) {
                    const cIdx = idxOfCanon(arr[i]);
                    if (cIdx >= 0 && !pinnedArr[cIdx]) {
                      if (!out) out = arr.slice();
                      out[i] = '$A' + cIdx;
                    }
                  }
                  return out || arr;
                };
                let nextChecks = null;
                for (let ti = 0; ti < cacheEntry.taintReachChecks.length; ti++) {
                  const chk = cacheEntry.taintReachChecks[ti];
                  const nr = remapTrArr(chk.roots);
                  const ns = remapTrArr(chk.stopIds);
                  if (nr !== chk.roots || ns !== chk.stopIds) {
                    if (!nextChecks) nextChecks = cacheEntry.taintReachChecks.slice();
                    nextChecks[ti] = Object.assign({}, chk, { roots: nr, stopIds: ns });
                    taintReachCanonRemapped = true;
                  }
                }
                if (nextChecks) stTaintReachChecks = nextChecks;
              }
              const effOtherSets = otherObjIdSets.length > 0 ? otherObjIdSets : null;
              const needSiteKey = !siteFreeCtx;
              const stPatch = {
                exitHeap: null,
                returnValue: stRet,
                thrownValue: stThr,
                writtenHeapKeys: stWHK,
                deletedKeys: stDK,
                writtenPatch: stWP,
                writtenFieldPatch: stWFP,
                slotReadSnap: stSlotReadSnap,
                slotReadSnapCanonRemapped,
                taintReachChecks: stTaintReachChecks,
                taintReachCanonRemapped,
                canonReadSpecs,
                fixedCanonOids,
                otherReadSnap,
                otherReadSnapAuxMasks,
                otherFieldReadSnap,
                otherObjIdSets: effOtherSets,
                structRemapIndices: remapIndices.length > 0 ? remapIndices : null,
                mutatedCanonIndices,
                cutoffHeadSpecs,
              };
              if (needSiteKey) {
                if (cacheEntry.requiredSiteCtx == null) stPatch.requiredSiteCtx = calleeSiteContextKey(state, calleeFn.id, cacheEntry.siteAllocDepthFns, cacheEntry.siteCtxFlags);
                if (cacheEntry.requiredTopInLoop == null && (cacheEntry.siteCtxFlags & 8)) stPatch.requiredTopInLoop = curTopInLoop;
              }
              const stEntry = Object.assign({}, cacheEntry, stPatch);
              const stKey = needSiteKey
                ? (anyPathAllowed
                    ? (forInKeyFree ? sc.structAnyPSiteKeyNoFk : sc.structAnyPSiteKey)
                    : (forInKeyFree ? sc.structSiteKeyNoFk : sc.structSiteKey))
                : (anyPathAllowed ? sc.structAnyPKey : sc.structKey);
              let stBucket = storeTargetMap.get(stKey);
              if (!stBucket) {
                stBucket = { byCanon0: null, empty: null };
                storeTargetMap.set(stKey, stBucket);
              }
              let idxCi = -1;
              for (let ci = 0; ci < canonReadSpecs.length; ci++) {
                if (!pinnedArr[ci] && canonReadSpecs[ci] !== null && canonReadSpecs[ci].cell !== undefined) {
                  idxCi = ci;
                  break;
                }
              }
              if (idxCi < 0) {
                for (let ci = 0; ci < canonReadSpecs.length; ci++) {
                  if (!pinnedArr[ci] && canonReadSpecs[ci] !== null) { idxCi = ci; break; }
                }
              }
              if (idxCi < 0) {
                for (let ci = 0; ci < canonReadSpecs.length; ci++) {
                  if (canonReadSpecs[ci] !== null) { idxCi = ci; break; }
                }
              }
              if (idxCi >= 0) {
                const spec = canonReadSpecs[idxCi];
                const remapTag = spec.canonRemapped ? '\0r\0' : '\0n\0';
                const slotKey = spec.kind === 'field'
                  ? (idxCi + '\0f' + remapTag + spec.auxMask + '\0' + spec.fieldNames.join('\x01'))
                  : (idxCi + '\0a' + remapTag + spec.auxMask);
                const firstFp = spec.kind === 'field'
                  ? D.cellFieldsCacheFingerprint(spec.cell, spec.fieldNames, spec.auxMask)
                  : D.cellCacheFingerprint(spec.cell, spec.auxMask);
                if (!stBucket.byCanon0) stBucket.byCanon0 = new Map();
                let cSlot = stBucket.byCanon0.get(slotKey);
                if (!cSlot) {
                  cSlot = {
                    ci: idxCi,
                    kind: spec.kind,
                    fieldNames: spec.kind === 'field' ? spec.fieldNames : null,
                    auxMask: spec.auxMask,
                    canonRemapped: !!spec.canonRemapped,
                    fpMap: new Map(),
                  };
                  stBucket.byCanon0.set(slotKey, cSlot);
                }
                let list = cSlot.fpMap.get(firstFp);
                if (!list) { list = []; cSlot.fpMap.set(firstFp, list); }
                list.push(stEntry);
              } else {
                if (!stBucket.empty) stBucket.empty = [];
                stBucket.empty.push(stEntry);
              }
              if (isPassCacheStore) {
                calleeFn._hasPassStructCache = true;
                if (needSiteKey) calleeFn._hasPassSiteStructCache = true;
              } else {
                calleeFn._hasStructCache = true;
                if (needSiteKey) calleeFn._hasSiteStructCache = true;
              }
            }
          }
        }
      }
      storeAlphaAndMaskedSummaries(args, {
        cacheEntry,
        isPureStore,
        canFpCache,
        effHeapClean,
        returnsObjRef,
        splitHasHeapOrSiteRef,
        anyPathAllowed,
        siteFreeEntry: siteFreeCtx && !cachedExitDynIdx,
        forInKeyFree,
        needListSlot,
        storeTargetMap,
        storeMapSlot,
        storeFpBucket,
      });
      if (args.ownRecFixpoint && !isPassCacheStore) {
        const rf = args.ownRecFixpoint;
        let canPromoteIntermediate = !!(
          rf.passCutoffSubsumeOk &&
          !rf.topFallback &&
          !readLogFullScan &&
          !requiredEntryDynIdx &&
          !mutatedRefinements &&
          !exactNoOpFlowReplay &&
          flowsAfter === flowsBefore &&
          cbsAfter === cbsBefore &&
          epochCacheTag(postEp, false) === baseEpochKey &&
          strictPathInvariant &&
          !(slotReadSnap && slotReadSnap.length > 0) &&
          !hasStackAllocChecks &&
          !hasRecvAllocChecks &&
          !cacheEntry.requiredAllowDeepFalse &&
          !hasHoistedRecency &&
          !hasUnaliasedObjIds &&
          !cachedExitDynIdx &&
          !splitHasDynIdx
        );
        if (canPromoteIntermediate && rf.passCutoffMutatedKeys && readKeysSet) {
          for (const mk of rf.passCutoffMutatedKeys) {
            if (readKeysSet.has(mk)) { canPromoteIntermediate = false; break; }
          }
        }
        return { headEntry: cacheEntry, canPromoteIntermediate, headAllocFree: allocFreeWalk };
      }
    } else if (ctx.profiler) {
      profilerRecordSummaryStoreSkip(ctx.profiler, calleeFn, skipSplitStoreReason || 'skipSplitStore');
    }
  } else if (ctx.profiler) {
    const reason = !cacheAllowed ? 'ineligible'
      : (!ancestorCutoffsClean && !passCacheStoreRf) ? 'multiAncestorCutoff'
      : missingRequiredDynIdx ? 'dynIdxBypass'
      : !(calleeResult && calleeResult.exitState) ? 'noExitState'
      : flowsAfter !== flowsBefore ? 'flowsEmitted'
      : 'other';
    profilerRecordSummaryStoreSkip(ctx.profiler, calleeFn, reason);
  }
  return null;
}

module.exports = Object.freeze({
  storeCallSummary,
  promoteConvergedPassCache,
});
