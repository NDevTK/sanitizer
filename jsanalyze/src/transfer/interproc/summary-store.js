// transfer/interproc/summary-store.js — builds and stores state-correlated
// k-CFA call summaries (exact, alpha-canonical, structural, pure, and
// fingerprint-keyed) after a cache-miss callee walk.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const { snapshotEpochs, epochCacheTag } = require('../effects.js');
const { siteContextSuffix } = require('../primitives.js');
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
  remapObjIdInVal,
  remapObjIdInKeyList,
  remapObjIdInPatchMap,
  remapObjIdInFieldPatchMap,
} = require('../construct/ctor-canon.js');

const _cellObjIdsCache = new WeakMap();
const _NO_OBJ_IDS = Object.freeze({});

function collectValObjIds(root, outSet, seen, stk) {
  if (!root || typeof root !== 'object') return;
  const rk = root.kind;
  if (rk === D.V.BOTTOM) return;
  if (rk === D.V.OBJECT || rk === D.V.KEY_LIST) {
    if (root.objId) outSet.add(root.objId);
    if (!root.boundCall && !root.resolutionValue && !root.rejectionValue) return;
  } else if (rk !== D.V.DISJUNCT && rk !== D.V.CLOSURE) {
    if (!root.boundCall && !root.resolutionValue && !root.rejectionValue) return;
  } else if (rk === D.V.CLOSURE) {
    if ((!root.captures || root.captures.length === 0) &&
        !root.boundCall && !root.resolutionValue && !root.rejectionValue) return;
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
      if (!cur.boundCall && !cur.resolutionValue && !cur.rejectionValue) continue;
    } else if (ck !== D.V.DISJUNCT && ck !== D.V.CLOSURE) {
      if (!cur.boundCall && !cur.resolutionValue && !cur.rejectionValue) continue;
    }
    if (vSeen.has(cur)) continue;
    vSeen.add(cur);
    if (ck === D.V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    } else if (ck === D.V.CLOSURE && Array.isArray(cur.captures)) {
      for (let i = 0; i < cur.captures.length; i++) {
        const cap = cur.captures[i];
        if (cap && cap.value) stack.push(cap.value);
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
        if (!v.boundCall && !v.resolutionValue && !v.rejectionValue) continue;
      } else if (vk !== D.V.DISJUNCT && vk !== D.V.CLOSURE) {
        if (!v.boundCall && !v.resolutionValue && !v.rejectionValue) continue;
      } else if (vk === D.V.CLOSURE && (!v.captures || v.captures.length === 0) &&
                 !v.boundCall && !v.resolutionValue && !v.rejectionValue) {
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

function mergeHeadIntoPromotedEntry(entry, headEntry) {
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
  if (nextReadSnap.length > 0 || nextFieldReadSnap || nextUwReadSnap) {
    entry.isPureHit = false;
  }
  return true;
}

function preHeapMatchesHeadReads(preHeap, headEntry) {
  if (!headEntry) return false;
  if (headEntry.deadGcObjIds && headEntry.deadGcObjIds.length > 0 && preHeap) {
    for (let i = 0; i < headEntry.deadGcObjIds.length; i++) {
      if (D.overlayGetRaw(preHeap, headEntry.deadGcObjIds[i]) !== undefined) return false;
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
function promoteConvergedPassCache(rf, headCtx, headObsReplayList) {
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
    headEntry.uwReadSnap
  ));
  for (let i = 0; i < rf.promotableEntries.length; i++) {
    const p = rf.promotableEntries[i];
    if (!p || !p.calleeFn || !p.calleeFn._summaryCache || !Array.isArray(p.writes) || p.writes.length === 0) continue;
    if (hasHeadObs && !p.siteFreeEntry) continue;
    if (p.intermediate) {
      if (!canInterm) continue;
      if (!preHeapMatchesHeadReads(p.rawPreCallHeap, headEntry)) continue;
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
        if (mergedObs) c.obsReplayList = mergedObs;
        if (p.intermediate) {
          if (!mergeHeadIntoPromotedEntry(c, headEntry)) {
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
        putMapSlot(targetMap, w.key, promoted, w.appendList);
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
    calleeBranchSyms, calleeCalledFns, calleeDeadGcObjIds, calleeFn,
    calleeHitEntryDynKeys, calleeHoistedRecency, calleeInit, calleeNonCutoffStructFps, calleeReadLog,
    calleeRecFpUsedFns, calleeResult, calleeRootHeapUsedFns, calleeShrunkArrLength,
    calleeSlotReadLog, calleeStackAllocObjIds, calleeUnaliasedObjIds, callerPath, cbsAfter, cbsBefore,
    closureCaptures, ctx, deferredOwnRecFixpoint,
    effectiveArgs, entryDynEntryByKey, epochKey, exactNoOpFlowReplay, flowsAfter, flowsBefore,
    forInKeyFreeWalk, fpAnyPBaseKey, fpAnyPSiteKey, fpAnyPSiteKeyNoFk, fpBaseKey, fpSiteKey, fpSiteKeyNoFk, freshEnvSnapshot,
    freshExitPath, freshHasThrown, freshParamAddedSan, freshParamTruth,
    freshThrownPath, getDeltaKeys, getFlowInputKey, getStructCanon,
    hasDiscriminatedExitSplits, heapTag, instr, mergedLiveSlots, passCacheHasCutoff,
    passCacheHitList, passCacheStoreRf, pathKey, pathObsBefore,
    pathPrunedBefore, preEp, projectPathKeyForSyms, pureAnyPathKey,
    pureCacheKey, rawExitHeap, rawPreCallHeap, rawThrownHeap, recordedIntoHeadRf,
    sideEffBefore, sinkObsBefore, siteCacheKey, siteCacheKeyNoFk, state, thisValue,
    valHasRefinedProps,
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
  const deltaKeysFor = getDeltaKeys || ((h) => (h && h !== rawPreCallHeap ? D.overlaysDelta(rawPreCallHeap, h).keys : null));
  if (cacheAllowed && (ancestorCutoffsClean || passCacheStoreRf) && !missingRequiredDynIdx && calleeResult && calleeResult.exitState && !calleeResult.partial && !calleeResult.sliced && !(ctx.budget && ctx.budget.exceeded) && (flowsAfter === flowsBefore || exactNoOpFlowReplay)) {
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
    const returnsObjRef = hasCallScopedRef(calleeResult.returnValue);
    let splitSummaries = null;
    let splitAllCleanDelta = false;
    let splitHasHeapOrSiteRef = false;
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
      splitHasDynIdx = splitRes.splitHasDynIdx;
      skipSplitStore = splitRes.skipSplitStore;
      skipSplitStoreReason = splitRes.skipSplitStoreReason;
      splitExtraFpKeys = splitRes.splitExtraFpKeys;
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
      const effHeapClean = (rawExitHeapClean || localAllocOnly) && effThrownClean && !hasUwWrites;
      const calleeReadHeap = !!(calleeReadLog && (calleeReadLog.size > 0 || calleeReadLog._fullScan));
      const forceFpForPassCache = !!(!ancestorCutoffsClean && passCacheStoreRf && canFpCacheBase);
      const isPureStore = !forceFpForPassCache && !calleeReadHeap && !exactNoOpFlowReplay && !cachedExitDynIdx && !requiredEntryDynIdx && !!(pureCacheKey && effHeapClean && !returnsObjRef && !slotReadSnap && !splitHasHeapOrSiteRef);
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
      const mutatedRefinements = postEp.mutCount !== preEp.mutCount;
      const canFpCache = !isPureStore && canFpCacheBase;
      if (canFpCache) {
        const fpRes = buildFpSnapshotsAndPatches({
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
      const siteFreeEntry = !exactNoOpFlowReplay && !exitDynHasSiteRef && effHeapClean && !returnsObjRef && !splitHasHeapOrSiteRef;
      const allocFreeMutator = !!(
        allocFreeWalk && !exactNoOpFlowReplay && !exitDynHasSiteRef &&
        !freshEnvSnapshot && !splitHasHeapOrSiteRef &&
        (!freshWriteKeys || freshWriteKeys.size === 0) &&
        (!freshThrownWriteKeys || freshThrownWriteKeys.size === 0)
      );
      const siteFreeCtx = siteFreeEntry || allocFreeMutator;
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
        recFpUsedFns: calleeRecFpUsedFns.size > 0 ? new Set(calleeRecFpUsedFns) : null,
        nonCutoffStructFps: calleeNonCutoffStructFps.size > 0
          ? (() => {
              const m = new Map();
              for (const [fid, s] of calleeNonCutoffStructFps) m.set(fid, new Set(s));
              return m;
            })()
          : null,
        alwaysThrows: !!calleeResult.alwaysThrows,
        mayThrow: !!calleeResult.mayThrow,
        heapClean: effHeapClean,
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
      const curTopInLoop = !!(state.callStack && state.callStack.length > 0 &&
        state.callStack[state.callStack.length - 1] &&
        state.callStack[state.callStack.length - 1].inLoop);
      const canPromoteObsOnly = !ancestorCutoffsClean && !passCacheHasCutoff &&
        !deferredOwnRecFixpoint && !exactNoOpFlowReplay &&
        Array.isArray(passCacheHitList) && passCacheHitList.length > 0;
      const isPassCacheStore = !ancestorCutoffsClean && !canPromoteObsOnly && !!passCacheStoreRf;
      if (canPromoteObsOnly) {
        cacheEntry.obsReplayList = passCacheHitList;
        if (!siteFreeCtx) cacheEntry.requiredSiteCtx = siteContextSuffix(state, true);
        if (!allocFreeWalk) cacheEntry.requiredTopInLoop = curTopInLoop;
      } else if (isPassCacheStore) {
        cacheEntry.passMeta = {
          hitList: passCacheHitList,
          ancFrameSigs: buildAncFrameSigsMap(ctx, state.callStack, calleeCalledFns, calleeRootHeapUsedFns, calleeRecFpUsedFns),
          calledFns: cacheEntry.calledFns,
          siteCtxSuffix: siteFreeCtx ? null : siteContextSuffix(state, true),
          forInKey: forInKeyFree ? undefined : activeForInKey,
          topInLoop: allocFreeWalk ? null : curTopInLoop,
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
        if ((siteFreeCtx || isDirectHeadEntry) && !exactNoOpFlowReplay && !deferredOwnRecFixpoint &&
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
      const hasHoistedRecency = !!(cacheEntry.hoistedRecency && cacheEntry.hoistedRecency.length > 0);
      const hasUnaliasedObjIds = !!(cacheEntry.unaliasedObjIds && cacheEntry.unaliasedObjIds.length > 0);
      const hasRequiredEntryDynIdx = !!(cacheEntry.requiredEntryDynIdx && cacheEntry.requiredEntryDynIdx.length > 0);
      const hasUnhitEntryDynIdx = !!(cacheEntry.unhitEntryDynIdx && cacheEntry.unhitEntryDynIdx.length > 0);
      const hasSiteCtxGuard = cacheEntry.requiredSiteCtx != null || cacheEntry.requiredTopInLoop != null;
      const needListSlot = !!(isPassCacheStore || hasSiteCtxGuard || hasStackAllocChecks || hasHoistedRecency || hasUnaliasedObjIds || hasRequiredEntryDynIdx || hasUnhitEntryDynIdx);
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
        // Store field-granular structural object-arg/receiver summaries (read-only
        // or single-object alloc-free mutators/fluent methods) indexed by the first
        // read canonical cell's field-granular fingerprint so callers at distinct
        // allocation sites and distinct unread shapes share summaries in O(1).
        const canStructReadOnly = !!(siteFreeEntry && !cachedExitDynIdx);
        const canStructSingleMutator = !!(
          !siteFreeEntry && allocFreeMutator && !cachedExitDynIdx &&
          !cacheEntry.obsReplayList && !cacheEntry.hoistedRecency &&
          !cacheEntry.hasCanonKeyOwners && !cacheEntry.paramAddedSan && !cacheEntry.paramTruth &&
          (!ctxSideEffects || (!ctxSideEffects.pwDelta && !ctxSideEffects.jsonEscDelta &&
            !ctxSideEffects.jsonProtoEscDelta && !ctxSideEffects.skDelta && !ctxSideEffects.invDelta))
        );
        const canStructPartialRoBase = !!(
          !canStructReadOnly && !exactNoOpFlowReplay &&
          !cachedExitDynIdx && !cacheEntry.obsReplayList && !cacheEntry.hoistedRecency &&
          !cacheEntry.hasCanonKeyOwners && !cacheEntry.paramAddedSan && !cacheEntry.paramTruth &&
          !cacheEntry.exactFlowOnly &&
          (cacheEntry.heapClean || cacheEntry.writtenPatch || cacheEntry.writtenFieldPatch || cacheEntry.deletedKeys)
        );
        if (!isPassCacheStore && (canStructReadOnly || canStructSingleMutator || canStructPartialRoBase) &&
            effThrownClean && !splitSummaries && !freshEnvSnapshot &&
            !thrownHasCallScopedRef && !hasRequiredEntryDynIdx) {
          const sc = getStructCanon();
          const useSingleMutator = !!(sc && canStructSingleMutator && sc.canonOids.length === 1 &&
            (!calleeUnaliasedObjIds || calleeUnaliasedObjIds.every(uoid => !sc.oidToCanon.has(uoid))));
          const canStructPartialRo = !!(sc && canStructPartialRoBase && !useSingleMutator);
          if (sc && (canStructReadOnly || useSingleMutator || canStructPartialRo) &&
              (canStructPartialRo || !calleeUnaliasedObjIds ||
                calleeUnaliasedObjIds.every(uoid => !sc.oidToCanon.has(uoid)))) {
            const canonOids = sc.canonOids;
            const nCanon = canonOids.length;
            const escaped0 = useSingleMutator && !!(
              (ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(canonOids[0])) ||
              (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(canonOids[0])) ||
              (entryDeadGcObjIds && entryDeadGcObjIds.indexOf(canonOids[0]) !== -1)
            );
            let stEntry = null;
            let canonReadSpecs = null;
            let pinnedArr = null;
            if (!escaped0) {
              let oidToIdx = null;
              if (nCanon > 4) {
                oidToIdx = new Map();
                for (let ci = 0; ci < nCanon; ci++) oidToIdx.set(canonOids[ci], ci);
              }
              const idxOfCanon = (oid) => {
                if (typeof oid !== 'string') return -1;
                if (oidToIdx) {
                  const idx = oidToIdx.get(oid);
                  return idx === undefined ? -1 : idx;
                }
                return canonOids.indexOf(oid);
              };
              if (canStructPartialRo) {
                pinnedArr = new Uint8Array(nCanon);
              }
              canonReadSpecs = new Array(nCanon).fill(null);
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
                if (canStructPartialRo) {
                  for (let ci = 0; ci < nCanon; ci++) {
                    if (s.has(canonOids[ci])) pinnedArr[ci] = 1;
                  }
                } else {
                  for (let ci = 0; ci < nCanon; ci++) {
                    if (s.has(canonOids[ci])) return false;
                  }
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
                const cIdx = idxOfCanon(oid);
                if (cIdx >= 0) {
                  if (canStructPartialRo) {
                    pinnedArr[cIdx] = 1;
                    return true;
                  }
                  return false;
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
                  if (v.objId) {
                    if (!extraObjIds) extraObjIds = new Set();
                    extraObjIds.add(v.objId);
                  }
                  if (!v.boundCall && !v.resolutionValue && !v.rejectionValue) return;
                } else if (vk !== D.V.DISJUNCT && vk !== D.V.CLOSURE) {
                  if (!v.boundCall && !v.resolutionValue && !v.rejectionValue) return;
                } else if (vk === D.V.CLOSURE && (!v.captures || v.captures.length === 0) &&
                           !v.boundCall && !v.resolutionValue && !v.rejectionValue) {
                  return;
                }
                if (!extraObjIds) extraObjIds = new Set();
                if (!extraSeen) { extraSeen = new Set(); extraStk = []; }
                collectValObjIds(v, extraObjIds, extraSeen, extraStk);
              };
              let structSound = true;
              for (let si = 0; si < readSnap.length; si += 2) {
                const rk = readSnap[si];
                const rc = readSnap[si + 1];
                const m = readSnapAuxMasks ? readSnapAuxMasks[si >> 1] : D.AUX_META_ALL;
                const cIdx = idxOfCanon(rk);
                if (cIdx >= 0) {
                  canonReadSpecs[cIdx] = { kind: 'full', cell: rc, auxMask: m };
                } else {
                  if (rc && (rc.kind === 'Map' || rc.kind === 'Set' || rc.kind === 'WeakMap' || rc.kind === 'WeakSet')) {
                    structSound = false;
                    break;
                  }
                  if (typeof rk === 'string') {
                    if (!extraObjIds) extraObjIds = new Set();
                    extraObjIds.add(rk);
                  }
                  if (rc && !visitCellObjIds(rc, addOtherSet, addExtraId)) {
                    structSound = false;
                    break;
                  }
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
              if (structSound && fieldReadSnap && fieldReadSnap.length > 0) {
                const maps = D.CELL_VALUE_MAPS;
                for (let fi = 0; fi < fieldReadSnap.length; fi += 4) {
                  const fk = fieldReadSnap[fi];
                  const fc = fieldReadSnap[fi + 1];
                  const fNames = fieldReadSnap[fi + 2];
                  const fMask = fieldReadSnap[fi + 3];
                  const cIdx = idxOfCanon(fk);
                  if (cIdx >= 0) {
                    if (!canonReadSpecs[cIdx]) {
                      canonReadSpecs[cIdx] = { kind: 'field', cell: fc, fieldNames: fNames, auxMask: fMask };
                    }
                  } else {
                    if (typeof fk === 'string') {
                      if (!extraObjIds) extraObjIds = new Set();
                      extraObjIds.add(fk);
                    }
                    if (fc) {
                      const ps = D.cellProtos(fc);
                      for (let pi = 0; pi < ps.length; pi++) {
                        if (typeof ps[pi] === 'string') {
                          if (!extraObjIds) extraObjIds = new Set();
                          extraObjIds.add(ps[pi]);
                        }
                      }
                      if (fc.fields) {
                        for (let ni = 0; ni < fNames.length; ni++) {
                          addExtraVal(fc.fields[fNames[ni]]);
                        }
                      }
                      if (fc.meta) {
                        if (fc.meta.any) addExtraVal(fc.meta.any);
                        if (fc.meta.computedWrite) addExtraVal(fc.meta.computedWrite);
                        if (fc.meta.opaqueSource) addExtraVal(fc.meta.opaqueSource);
                      }
                      for (let mi = 2; mi < maps.length; mi++) {
                        const cm = fc[maps[mi]];
                        if (!cm) continue;
                        for (const ck in cm) addExtraVal(cm[ck]);
                      }
                    }
                    if (!otherFieldReadSnap) otherFieldReadSnap = [];
                    otherFieldReadSnap.push(fk, fc, fNames, fMask);
                  }
                }
              }
              if (structSound && slotReadSnap && slotReadSnap.length > 0) {
                for (let si = 1; si < slotReadSnap.length; si += 2) {
                  addExtraVal(slotReadSnap[si]);
                }
              }
              if (structSound && closureCaptures && closureCaptures.length > 0) {
                for (let ci = 0; ci < closureCaptures.length; ci++) {
                  const cap = closureCaptures[ci];
                  if (!cap || cap.innerReg == null) continue;
                  addExtraVal(D.getReg(calleeInit, cap.innerReg));
                }
              }
              if (structSound && extraObjIds && !addOtherSet(extraObjIds)) {
                structSound = false;
              }
              if (structSound && canStructPartialRo) {
                const pinOid = (oid) => {
                  const ci = idxOfCanon(oid);
                  if (ci >= 0) pinnedArr[ci] = 1;
                };
                const pinSeen = new Set();
                const pinStk = [];
                const pinFromVal = (root) => {
                  if (!root || typeof root !== 'object') return;
                  if (pinSeen.has(root)) return;
                  pinStk.push(root);
                  while (pinStk.length > 0) {
                    const cur = pinStk.pop();
                    if (!cur || typeof cur !== 'object' || pinSeen.has(cur)) continue;
                    pinSeen.add(cur);
                    if (cur.objId) pinOid(cur.objId);
                    if (cur.fnCell) pinOid(cur.fnCell);
                    if (cur.domCell) pinOid(cur.domCell);
                    if (cur.ownKeyOf) for (const k of cur.ownKeyOf) pinOid(k);
                    if (cur.forInOf) for (const k of cur.forInOf) pinOid(k);
                    if (cur.inBoundsOf) for (const k of cur.inBoundsOf) pinOid(k);
                    if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
                      for (let i = 0; i < cur.variants.length; i++) pinStk.push(cur.variants[i]);
                    } else if (cur.kind === D.V.CLOSURE && Array.isArray(cur.captures)) {
                      for (let i = 0; i < cur.captures.length; i++) {
                        const cap = cur.captures[i];
                        if (!cap) continue;
                        if (cap.envCellId) pinOid(cap.envCellId);
                        if (cap.value) pinStk.push(cap.value);
                      }
                    }
                    if (cur.resolutionValue) pinStk.push(cur.resolutionValue);
                    if (cur.rejectionValue) pinStk.push(cur.rejectionValue);
                    if (cur.refinedProps) {
                      for (const rk in cur.refinedProps) pinStk.push(cur.refinedProps[rk]);
                    }
                    if (cur.boundCall) {
                      if (cur.boundCall.target) pinStk.push(cur.boundCall.target);
                      if (cur.boundCall.thisArg) pinStk.push(cur.boundCall.thisArg);
                      if (cur.boundCall.boundThis) pinStk.push(cur.boundCall.boundThis);
                      const bArgs = cur.boundCall.boundArgs || cur.boundCall.args;
                      if (Array.isArray(bArgs)) {
                        for (let i = 0; i < bArgs.length; i++) pinStk.push(bArgs[i]);
                      }
                    }
                  }
                };
                const pinFromCell = (cell) => {
                  if (!cell) return;
                  const ps = D.cellProtos(cell);
                  for (let pi = 0; pi < ps.length; pi++) pinOid(ps[pi]);
                  const maps = D.CELL_VALUE_MAPS;
                  for (let mi = 0; mi < maps.length; mi++) {
                    const cm = cell[maps[mi]];
                    if (!cm) continue;
                    for (const ck in cm) pinFromVal(cm[ck]);
                  }
                };
                if (cacheEntry.writtenHeapKeys) {
                  for (let wi = 0; wi < cacheEntry.writtenHeapKeys.length; wi++) pinOid(cacheEntry.writtenHeapKeys[wi]);
                }
                if (cacheEntry.deletedKeys) {
                  for (let di = 0; di < cacheEntry.deletedKeys.length; di++) pinOid(cacheEntry.deletedKeys[di]);
                }
                if (cacheEntry.writtenPatch) {
                  for (const [wk, wc] of cacheEntry.writtenPatch) {
                    pinOid(wk);
                    pinFromCell(wc);
                  }
                }
                if (cacheEntry.writtenFieldPatch) {
                  for (const [wk, delta] of cacheEntry.writtenFieldPatch) {
                    pinOid(wk);
                    if (delta && Array.isArray(delta.entries)) {
                      for (let ei = 0; ei < delta.entries.length; ei++) {
                        const ent = delta.entries[ei];
                        if (!ent) continue;
                        if (ent.hasVal && ent.val) pinFromVal(ent.val);
                        if (ent.keyMeta) pinFromVal(ent.keyMeta);
                      }
                    }
                  }
                }
                pinFromVal(cacheEntry.returnValue);
                if (cacheEntry.thrownValue) pinFromVal(cacheEntry.thrownValue);
                if (calleeUnaliasedObjIds) {
                  for (let ui = 0; ui < calleeUnaliasedObjIds.length; ui++) pinOid(calleeUnaliasedObjIds[ui]);
                }
                if (entryDeadGcObjIds) {
                  for (let gi = 0; gi < entryDeadGcObjIds.length; gi++) pinOid(entryDeadGcObjIds[gi]);
                }
                if (cacheEntry.stackAllocChecks) {
                  for (let si = 0; si < cacheEntry.stackAllocChecks.length; si += 2) {
                    const bid = cacheEntry.stackAllocChecks[si];
                    pinOid(typeof bid === 'string' && bid.charCodeAt(0) === 1 ? bid.slice(1) : bid);
                  }
                }
                for (let ci = 0; ci < nCanon; ci++) {
                  const oid = canonOids[ci];
                  if ((ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(oid)) ||
                      (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(oid))) {
                    pinnedArr[ci] = 1;
                  }
                }
                if (ctxSideEffects) {
                  if (ctxSideEffects.jsonEscDelta) {
                    for (let i = 0; i < ctxSideEffects.jsonEscDelta.length; i++) pinOid(ctxSideEffects.jsonEscDelta[i]);
                  }
                  if (ctxSideEffects.jsonProtoEscDelta) {
                    for (let i = 0; i < ctxSideEffects.jsonProtoEscDelta.length; i++) pinOid(ctxSideEffects.jsonProtoEscDelta[i]);
                  }
                  if (ctxSideEffects.skDelta) {
                    for (let i = 0; i < ctxSideEffects.skDelta.length; i++) pinOid(ctxSideEffects.skDelta[i]);
                  }
                  if (ctxSideEffects.pwDelta) {
                    for (let i = 0; i < ctxSideEffects.pwDelta.length; i++) {
                      const [pk, ents] = ctxSideEffects.pwDelta[i];
                      pinOid(pk);
                      if (Array.isArray(ents)) {
                        for (let ei = 0; ei < ents.length; ei++) {
                          const ent = ents[ei];
                          if (!ent) continue;
                          if (ent.target) pinFromVal(ent.target);
                          if (ent.keyVal) pinFromVal(ent.keyVal);
                          if (ent.value) pinFromVal(ent.value);
                        }
                      }
                    }
                  }
                }
                // Transitive closure: if a pinned canonical arg's read cell
                // references another canonical arg, pin that arg too so RO args
                // stay strictly unaliased from pinned inputs.
                const pinExpanded = new Uint8Array(nCanon);
                let pinGrew = true;
                while (pinGrew) {
                  pinGrew = false;
                  for (let ci = 0; ci < nCanon; ci++) {
                    if (!pinnedArr[ci] || pinExpanded[ci]) continue;
                    pinExpanded[ci] = 1;
                    const spec = canonReadSpecs[ci];
                    if (spec && spec.cell) {
                      const prevCount = pinnedArr.reduce((a, b) => a + b, 0);
                      pinFromCell(spec.cell);
                      visitCellObjIds(spec.cell, addOtherSet, addExtraId);
                      if (pinnedArr.reduce((a, b) => a + b, 0) > prevCount) pinGrew = true;
                    }
                  }
                }
                let roCount = 0;
                for (let ci = 0; ci < nCanon; ci++) {
                  if (!pinnedArr[ci]) roCount++;
                }
                if (roCount === 0) structSound = false;
                else if (extraObjIds) addOtherSet(extraObjIds);
              }
              if (structSound) {
                const effOtherSets = otherObjIdSets.length > 0 ? otherObjIdSets : null;
                if (canStructReadOnly) {
                  stEntry = Object.assign({}, cacheEntry, {
                    canonReadSpecs,
                    fixedCanonOids: null,
                    otherReadSnap,
                    otherReadSnapAuxMasks,
                    otherFieldReadSnap,
                    otherObjIdSets: effOtherSets,
                    structRemapTag: null,
                  });
                } else if (canStructPartialRo) {
                  const fixedCanonOids = new Array(nCanon);
                  for (let ci = 0; ci < nCanon; ci++) {
                    fixedCanonOids[ci] = pinnedArr[ci] ? canonOids[ci] : null;
                  }
                  stEntry = Object.assign({}, cacheEntry, {
                    exitHeap: null,
                    canonReadSpecs,
                    fixedCanonOids,
                    otherReadSnap,
                    otherReadSnapAuxMasks,
                    otherFieldReadSnap,
                    otherObjIdSets: effOtherSets,
                    structRemapTag: null,
                  });
                } else {
                  const oid0 = canonOids[0];
                  const canonTag0 = '$A0';
                  const mRet = remapObjIdInVal(cacheEntry.returnValue, oid0, canonTag0);
                  const mThr = cacheEntry.thrownValue
                    ? remapObjIdInVal(cacheEntry.thrownValue, oid0, canonTag0)
                    : null;
                  const mWP = remapObjIdInPatchMap(cacheEntry.writtenPatch, oid0, canonTag0);
                  const mWFP = remapObjIdInFieldPatchMap(cacheEntry.writtenFieldPatch, oid0, canonTag0);
                  if (mRet !== UNMAPPABLE && mThr !== UNMAPPABLE && mWP !== UNMAPPABLE && mWFP !== UNMAPPABLE) {
                    stEntry = Object.assign({}, cacheEntry, {
                      exitHeap: null,
                      returnValue: mRet,
                      thrownValue: mThr,
                      writtenHeapKeys: remapObjIdInKeyList(cacheEntry.writtenHeapKeys, oid0, canonTag0),
                      deletedKeys: remapObjIdInKeyList(cacheEntry.deletedKeys, oid0, canonTag0),
                      writtenPatch: mWP,
                      writtenFieldPatch: mWFP,
                      canonReadSpecs,
                      fixedCanonOids: null,
                      otherReadSnap,
                      otherReadSnapAuxMasks,
                      otherFieldReadSnap,
                      otherObjIdSets: effOtherSets,
                      structRemapTag: canonTag0,
                    });
                  }
                }
              }
            }
            if (stEntry) {
              const stKey = (canStructPartialRo && !siteFreeCtx)
                ? (anyPathAllowed
                    ? (forInKeyFree ? sc.structAnyPSiteKeyNoFk : sc.structAnyPSiteKey)
                    : (forInKeyFree ? sc.structSiteKeyNoFk : sc.structSiteKey))
                : (anyPathAllowed ? sc.structAnyPKey : sc.structKey);
              let stBucket = calleeFn._summaryCache.get(stKey);
              if (!stBucket) {
                stBucket = { byCanon0: null, empty: null };
                calleeFn._summaryCache.set(stKey, stBucket);
              }
              let idxCi = -1;
              if (canStructPartialRo && pinnedArr) {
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
                const slotKey = spec.kind === 'field'
                  ? (idxCi + '\0f\0' + spec.auxMask + '\0' + spec.fieldNames.join('\x01'))
                  : (idxCi + '\0a\0' + spec.auxMask);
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
              calleeFn._hasStructCache = true;
              if (canStructPartialRo && !siteFreeCtx) calleeFn._hasSiteStructCache = true;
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
          !hasHoistedRecency &&
          !hasUnaliasedObjIds &&
          !(calleeDeadGcObjIds && calleeDeadGcObjIds.length > 0) &&
          !cachedExitDynIdx &&
          !splitHasDynIdx
        );
        if (canPromoteIntermediate && rf.passCutoffMutatedKeys && readKeysSet) {
          for (const mk of rf.passCutoffMutatedKeys) {
            if (readKeysSet.has(mk)) { canPromoteIntermediate = false; break; }
          }
        }
        return { headEntry: cacheEntry, canPromoteIntermediate };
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
