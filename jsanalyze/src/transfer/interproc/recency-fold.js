// transfer/interproc/recency-fold.js — Balakrishnan & Reps (2006)
// function-scoped recency abstraction (`#r` MRAB + exit fold).
//
// Per ECMA-262 §13.2.5.4 / §10.2.1.2, every object literal, array literal,
// and ClosureCell allocation creates a brand-new singleton cell distinct from
// all previously-allocated instances at the same site. When a site's base
// `objId` already exists and is live/escaped (so strong-overwrite is unsound),
// `alloc.js` allocates into a fresh singleton `objId + '#r'` (`isSummary: false`)
// so initialization writes strong-update cleanly instead of weak-joining with
// older instances.
//
// Because `recentId` did not exist prior to the current callee activation,
// every reference to it is confined to:
//   - callee return/thrown values & exitVariants,
//   - heap cells in `D.overlaysDelta(preCallHeap, exitHeap)`,
//   - `state.dynIdx`,
//   - callbacks registered/updated on `ctx.events.registeredCallbacks`,
//   - escape/metadata sets on `ctx.alloc` / `ctx.opaque`.
//
// At callee exit (before summary storage and recursion observation),
// `foldRecencyAllocs` verifies no `recentId` leaked into unrewritten external
// side-channels (promise boxes, dispatched events, channel messages, generator
// yields, pending jobs, protoWrites), rewrites all remaining `recentId -> baseId`
// references non-mutatively in a single pass, folds each `recentId` cell (marked
// `isSummary: true`) into `baseId`, and deletes `recentId` from the exit heap.
//
// Zero catch clauses; strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { valueMentionsObjId, noteObjectAllocation, stateRegsMentionObjId, stackHasObjId, getFunctionById } = require('../primitives.js');

function rewriteSetDropRecents(s, foldMap) {
  if (!s || typeof s.has !== 'function') return s;
  let dirty = false;
  for (const rid of foldMap.keys()) {
    if (s.has(rid)) { dirty = true; break; }
  }
  if (!dirty) return s;
  const next = new Set();
  for (const k of s) {
    if (!foldMap.has(k)) next.add(k);
  }
  return next.size > 0 ? D.freezeSet(next) : null;
}

function rewriteSetMapRecents(s, foldMap) {
  if (!s || typeof s.has !== 'function') return s;
  let dirty = false;
  for (const rid of foldMap.keys()) {
    if (s.has(rid)) { dirty = true; break; }
  }
  if (!dirty) return s;
  const next = new Set();
  for (const k of s) {
    next.add(foldMap.has(k) ? foldMap.get(k) : k);
  }
  return D.freezeSet(next);
}

function rewriteArrayMapRecents(arr, foldMap, dedup) {
  if (!Array.isArray(arr) || arr.length === 0) return arr;
  let dirty = false;
  for (let i = 0; i < arr.length; i++) {
    if (foldMap.has(arr[i])) { dirty = true; break; }
  }
  if (!dirty) return arr;
  const out = [];
  const seen = dedup ? new Set() : null;
  for (let i = 0; i < arr.length; i++) {
    const v = foldMap.has(arr[i]) ? foldMap.get(arr[i]) : arr[i];
    if (seen) {
      if (seen.has(v)) continue;
      seen.add(v);
    }
    out.push(v);
  }
  return Object.freeze(out);
}

function createRecencyRewriter(foldMap) {
  const valMemo = new Map();

  function rewriteVal(val) {
    if (!val || typeof val !== 'object') return val;
    // Fast path for plain non-reference leaf values without extra facets.
    // Avoid touching valMemo for primitive leaves so we don't allocate/hash
    // thousands of untouched leaf entries per rollover.
    if (val.kind !== D.V.OBJECT && val.kind !== D.V.CLOSURE && val.kind !== D.V.DISJUNCT &&
        !val.boundCall && !val.refinedProps && !val.resolutionValue && !val.rejectionValue &&
        !val.ownKeyOf && !val.forInOf && !val.fnCell && !val.domCell && !val._proxyRevokeTarget) {
      return val;
    }
    if (valMemo.has(val)) return valMemo.get(val);
    // Guard against any unexpected reference cycle by seeding memo first.
    valMemo.set(val, val);

    if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
      let vChanged = false;
      const nextVars = new Array(val.variants.length);
      for (let i = 0; i < val.variants.length; i++) {
        const nv = rewriteVal(val.variants[i]);
        if (nv !== val.variants[i]) vChanged = true;
        nextVars[i] = nv;
      }
      const nextOwn = val.ownKeyOf ? rewriteSetDropRecents(val.ownKeyOf, foldMap) : val.ownKeyOf;
      const nextForIn = val.forInOf ? rewriteSetDropRecents(val.forInOf, foldMap) : val.forInOf;
      if (!vChanged && nextOwn === val.ownKeyOf && nextForIn === val.forInOf) {
        return val;
      }
      let res = D.disjunct(nextVars, val.provenance);
      if (nextOwn || nextForIn) {
        const extra = {};
        if (nextOwn) extra.ownKeyOf = nextOwn;
        if (nextForIn) extra.forInOf = nextForIn;
        res = Object.freeze(Object.assign({}, res, extra));
      }
      valMemo.set(val, res);
      return res;
    }

    let patch = null;
    const setField = (k, nv) => {
      if (!patch) patch = Object.assign({}, val);
      if (nv === undefined) delete patch[k];
      else patch[k] = nv;
    };

    if (val.kind === D.V.OBJECT && val.objId && foldMap.has(val.objId)) {
      setField('objId', foldMap.get(val.objId));
    }
    if (val.fnCell && foldMap.has(val.fnCell)) {
      setField('fnCell', foldMap.get(val.fnCell));
    }
    if (val.domCell) {
      if (foldMap.has(val.domCell)) {
        setField('domCell', foldMap.get(val.domCell));
      } else if (val.domCell.startsWith('celchild:cel:')) {
        const rootId = val.domCell.slice('celchild:'.length);
        if (foldMap.has(rootId)) setField('domCell', 'celchild:' + foldMap.get(rootId));
      }
    }
    if (val._proxyRevokeTarget && foldMap.has(val._proxyRevokeTarget)) {
      const nextRev = foldMap.get(val._proxyRevokeTarget);
      setField('_proxyRevokeTarget', nextRev);
      if (val.entityId === 'prxrev:' + val._proxyRevokeTarget) {
        setField('entityId', 'prxrev:' + nextRev);
      }
    }
    if (val.kind === D.V.CLOSURE && Array.isArray(val.captures) && val.captures.length > 0) {
      let capsChanged = false;
      const nextCaps = new Array(val.captures.length);
      for (let ci = 0; ci < val.captures.length; ci++) {
        const cap = val.captures[ci];
        if (!cap) { nextCaps[ci] = cap; continue; }
        const nVal = cap.value ? rewriteVal(cap.value) : cap.value;
        const nEnvId = (cap.envCellId && foldMap.has(cap.envCellId)) ? foldMap.get(cap.envCellId) : cap.envCellId;
        const nEnvIds = cap.envCellIds ? rewriteSetMapRecents(cap.envCellIds, foldMap) : cap.envCellIds;
        if (nVal !== cap.value || nEnvId !== cap.envCellId || nEnvIds !== cap.envCellIds) {
          capsChanged = true;
          const nc = Object.assign({}, cap);
          if (nVal !== cap.value) nc.value = nVal;
          if (nEnvId !== cap.envCellId) nc.envCellId = nEnvId;
          if (nEnvIds !== cap.envCellIds) nc.envCellIds = nEnvIds;
          nextCaps[ci] = Object.freeze(nc);
        } else {
          nextCaps[ci] = cap;
        }
      }
      if (capsChanged) setField('captures', Object.freeze(nextCaps));
    }
    if (val.boundCall) {
      const bc = val.boundCall;
      const nTgt = bc.target ? rewriteVal(bc.target) : bc.target;
      const nThis = bc.thisArg ? rewriteVal(bc.thisArg) : bc.thisArg;
      const nBThis = bc.boundThis ? rewriteVal(bc.boundThis) : bc.boundThis;
      let nArgs = bc.args;
      if (Array.isArray(bc.args)) {
        let ac = false;
        const tmp = new Array(bc.args.length);
        for (let i = 0; i < bc.args.length; i++) {
          tmp[i] = rewriteVal(bc.args[i]);
          if (tmp[i] !== bc.args[i]) ac = true;
        }
        if (ac) nArgs = Object.freeze(tmp);
      }
      let nBArgs = bc.boundArgs;
      if (Array.isArray(bc.boundArgs)) {
        let ac = false;
        const tmp = new Array(bc.boundArgs.length);
        for (let i = 0; i < bc.boundArgs.length; i++) {
          tmp[i] = rewriteVal(bc.boundArgs[i]);
          if (tmp[i] !== bc.boundArgs[i]) ac = true;
        }
        if (ac) nBArgs = Object.freeze(tmp);
      }
      if (nTgt !== bc.target || nThis !== bc.thisArg || nBThis !== bc.boundThis ||
          nArgs !== bc.args || nBArgs !== bc.boundArgs) {
        setField('boundCall', Object.freeze(Object.assign({}, bc, {
          target: nTgt,
          thisArg: nThis,
          boundThis: nBThis,
          args: nArgs,
          boundArgs: nBArgs,
        })));
      }
    }
    if (val.resolutionValue) {
      const nr = rewriteVal(val.resolutionValue);
      if (nr !== val.resolutionValue) setField('resolutionValue', nr);
    }
    if (val.rejectionValue) {
      const nr = rewriteVal(val.rejectionValue);
      if (nr !== val.rejectionValue) setField('rejectionValue', nr);
    }
    if (val.refinedProps && typeof val.refinedProps === 'object') {
      const rp = val.refinedProps;
      let nextRp = null;
      for (const pk in rp) {
        if (pk === '_epoch') {
          if (nextRp) nextRp._epoch = rp._epoch;
          continue;
        }
        const orig = rp[pk];
        const nv = rewriteVal(orig);
        if (nv !== orig) {
          if (!nextRp) {
            nextRp = Object.create(null);
            for (const qk in rp) {
              if (qk === pk) break;
              nextRp[qk] = rp[qk];
            }
          }
          nextRp[pk] = nv;
        } else if (nextRp) {
          nextRp[pk] = orig;
        }
      }
      if (nextRp) setField('refinedProps', Object.freeze(nextRp));
    }
    if (val.ownKeyOf) {
      const nextOwn = rewriteSetDropRecents(val.ownKeyOf, foldMap);
      if (nextOwn !== val.ownKeyOf) setField('ownKeyOf', nextOwn || undefined);
    }
    if (val.forInOf) {
      const nextForIn = rewriteSetDropRecents(val.forInOf, foldMap);
      if (nextForIn !== val.forInOf) setField('forInOf', nextForIn || undefined);
    }

    if (!patch) return val;
    const out = Object.freeze(patch);
    valMemo.set(val, out);
    return out;
  }

  function rewriteCell(cell) {
    if (!cell || typeof cell !== 'object') return cell;
    let patch = null;
    const setField = (k, nv) => {
      if (!patch) patch = Object.assign({}, cell);
      if (nv === undefined) delete patch[k];
      else patch[k] = nv;
    };
    if (cell.proto && foldMap.has(cell.proto)) {
      setField('proto', foldMap.get(cell.proto));
    }
    if (cell.protos) {
      if (typeof cell.protos.has === 'function') {
        const np = rewriteSetMapRecents(cell.protos, foldMap);
        if (np !== cell.protos) setField('protos', np);
      } else if (Array.isArray(cell.protos)) {
        const np = rewriteArrayMapRecents(cell.protos, foldMap, true);
        if (np !== cell.protos) setField('protos', np);
      }
    }
    if (cell.copiedFrom && foldMap.has(cell.copiedFrom.srcId)) {
      setField('copiedFrom', undefined);
      setField('copiedFromBroken', true);
    }
    if (cell.cwCopiedFrom && foldMap.has(cell.cwCopiedFrom.srcId)) {
      setField('cwCopiedFrom', undefined);
    }
    if (Array.isArray(cell.classChain)) {
      const nc = rewriteArrayMapRecents(cell.classChain, foldMap, false);
      if (nc !== cell.classChain) setField('classChain', nc);
    }
    const maps = D.CELL_VALUE_MAPS;
    for (let mi = 0; mi < maps.length; mi++) {
      const mn = maps[mi];
      const m = cell[mn];
      if (!m) continue;
      let nm = null;
      for (const k in m) {
        const orig = m[k];
        const nv = rewriteVal(orig);
        if (nv !== orig) {
          if (!nm) {
            nm = Object.create(null);
            for (const pk in m) {
              if (pk === k) break;
              nm[pk] = m[pk];
            }
          }
          nm[k] = nv;
        } else if (nm) {
          nm[k] = orig;
        }
      }
      if (nm) setField(mn, Object.freeze(nm));
    }
    return patch ? Object.freeze(patch) : cell;
  }

  return { rewriteVal, rewriteCell };
}

function collectLeakedRecencyIds(ctx, res, recencyAllocs, snap) {
  const leaked = new Set();
  const testVal = (v) => {
    if (!v || typeof v !== 'object') return;
    for (const rid of recencyAllocs.keys()) {
      if (!leaked.has(rid) && valueMentionsObjId(v, rid)) leaked.add(rid);
    }
  };
  if (ctx.events) {
    const promBoxes = ctx.events.promiseResolveBoxes;
    if (promBoxes && promBoxes.size > 0 &&
        (promBoxes.size !== snap.promBoxesBefore || (ctx.epochs.promise || 0) !== snap.promEpochBefore)) {
      if (ctx.frame) ctx.frame.observedPromiseBox = true;
      for (const box of promBoxes.values()) {
        if (!box) continue;
        if (box.objId && recencyAllocs.has(box.objId)) leaked.add(box.objId);
        if (box.value) testVal(box.value);
        if (box.rejected) testVal(box.rejected);
      }
    }
    const dispEv = ctx.events.dispatchedEvents;
    if (dispEv && dispEv.size > 0) {
      for (const evVal of dispEv.values()) testVal(evVal);
    }
    const emEv = ctx.events.emittedEventArgs;
    if (emEv && emEv.size > 0) {
      for (const em of emEv.values()) {
        if (!em) continue;
        if (em.thisValue) testVal(em.thisValue);
        if (Array.isArray(em.args)) {
          for (let ei = 0; ei < em.args.length; ei++) testVal(em.args[ei]);
        }
      }
    }
    const chanMsgs = ctx.events.channelMessages;
    if (chanMsgs && chanMsgs.size > 0) {
      for (const msgList of chanMsgs.values()) {
        if (!Array.isArray(msgList)) continue;
        for (let i = 0; i < msgList.length; i++) testVal(msgList[i]);
      }
    }
  }
  if (ctx.frame && Array.isArray(ctx.frame.generatorYields) &&
      ctx.frame.generatorYields.length !== snap.yieldsBefore) {
    for (let i = snap.yieldsBefore; i < ctx.frame.generatorYields.length; i++) {
      testVal(ctx.frame.generatorYields[i]);
    }
  }
  if (ctx.tamper && ctx.tamper.protoWrites && ctx.tamper.protoWrites.size > 0) {
    for (const [pk, arr] of ctx.tamper.protoWrites) {
      if (!Array.isArray(arr)) continue;
      const startIdx = (snap.pwLens && snap.pwLens.get(pk)) || 0;
      for (let i = startIdx; i < arr.length; i++) {
        const pw = arr[i];
        if (!pw) continue;
        if (pw.value) testVal(pw.value);
        if (pw.target) testVal(pw.target);
      }
    }
  }
  const checkPendingJobs = (st) => {
    if (!st || !Array.isArray(st.pendingJobs) || st.pendingJobs.length === 0) return;
    for (let i = 0; i < st.pendingJobs.length; i++) {
      const job = st.pendingJobs[i];
      if (!job) continue;
      if (job.fn) testVal(job.fn);
      if (job.thisVal) testVal(job.thisVal);
      if (Array.isArray(job.args)) {
        for (let ai = 0; ai < job.args.length; ai++) testVal(job.args[ai]);
      }
    }
  };
  if (res) {
    checkPendingJobs(res.exitState);
    checkPendingJobs(res.thrownState);
    if (Array.isArray(res.thrownStates)) {
      for (let i = 0; i < res.thrownStates.length; i++) checkPendingJobs(res.thrownStates[i]);
    }
    if (Array.isArray(res.exitVariants)) {
      for (let i = 0; i < res.exitVariants.length; i++) checkPendingJobs(res.exitVariants[i]);
    }
  }
  return leaked;
}

function foldHeapWithMap(heap, preHeap, foldMap, rewriter, typeDB, liveRids, recJoinTracker, isExitState) {
  if (!heap) return heap;
  const rl = heap._readLog;
  const raw = D.overlayWithoutReadLog(heap);
  const delta = D.overlaysDelta(preHeap, raw).keys;
  const rewritten = new Map();
  let anyWork = false;
  let nonDroppedDelta = false;
  for (const k of delta) {
    const c = D.overlayGetRaw(raw, k);
    if (!c) { nonDroppedDelta = true; continue; }
    if (foldMap.has(k)) {
      if (!liveRids || liveRids.has(k)) {
        rewritten.set(k, rewriter.rewriteCell(c));
        nonDroppedDelta = true;
      }
      anyWork = true;
      continue;
    }
    nonDroppedDelta = true;
    const nc = rewriter.rewriteCell(c);
    if (nc !== c) {
      rewritten.set(k, nc);
      anyWork = true;
    }
  }
  let anyDeletedRid = false;
  for (const rid of foldMap.keys()) {
    const isLive = !liveRids || liveRids.has(rid);
    if (isLive) {
      if (!rewritten.has(rid)) {
        const rc = D.overlayGetRaw(raw, rid);
        if (rc) {
          rewritten.set(rid, rewriter.rewriteCell(rc));
          anyWork = true;
        }
      }
    } else if (D.overlayGetRaw(raw, rid) !== undefined) {
      anyWork = true;
      anyDeletedRid = true;
    }
  }
  if (!anyWork) return heap;
  let nextRaw = raw;
  const updates = new Map();
  for (const [k, c] of rewritten) {
    if (!foldMap.has(k)) {
      updates.set(k, c);
      if (recJoinTracker && recJoinTracker.eligibleBases.has(k)) {
        recJoinTracker.disqualified.add(k);
      }
    }
  }
  for (const [rid, baseId] of foldMap) {
    if (liveRids && !liveRids.has(rid)) {
      if (D.overlayGetRaw(nextRaw, rid) !== undefined) {
        nextRaw = D.overlayDelete(nextRaw, rid);
      }
      continue;
    }
    const rc = rewritten.get(rid);
    if (!rc) continue;
    const summaryRc = rc.isSummary ? rc : Object.freeze(Object.assign({}, rc, { isSummary: true }));
    const curBase = updates.has(baseId)
      ? updates.get(baseId)
      : D.overlayGetRaw(raw, baseId);
    const foldedBase = curBase
      ? D.joinObject(curBase, summaryRc, null, null, { typeDB }, D.join)
      : summaryRc;
    if (recJoinTracker && recJoinTracker.eligible.has(rid) && !recJoinTracker.disqualified.has(baseId)) {
      const origBase = D.overlayGetRaw(recJoinTracker.origPreCallHeap, baseId);
      const prevRec = recJoinTracker.prevRecJoins && recJoinTracker.prevRecJoins.get(baseId);
      if (origBase !== undefined && !updates.has(baseId) &&
          (curBase === origBase || (prevRec && prevRec.exitSummaryCell))) {
        const combinedSum = (prevRec && prevRec.exitSummaryCell)
          ? D.joinObject(prevRec.exitSummaryCell, summaryRc, null, null, { typeDB }, D.join)
          : summaryRc;
        recJoinTracker.record(baseId, foldedBase, combinedSum, !!isExitState);
      } else {
        recJoinTracker.disqualified.add(baseId);
      }
    }
    if (recJoinTracker && recJoinTracker.isRollover) {
      if (updates.has(baseId) || curBase === undefined) {
        recJoinTracker.disqualified.add(baseId);
      } else {
        recJoinTracker.rolloverSummary = summaryRc;
      }
    }
    updates.set(baseId, foldedBase);
    nextRaw = D.overlayDelete(nextRaw, rid);
  }
  if (updates.size > 0) {
    nextRaw = D.overlayMergeMap(nextRaw, updates);
  } else if (!nonDroppedDelta && anyDeletedRid && preHeap) {
    let preClean = true;
    for (const rid of foldMap.keys()) {
      if (D.overlayGetRaw(preHeap, rid) !== undefined) { preClean = false; break; }
    }
    if (preClean) nextRaw = preHeap;
  }
  if (rl !== undefined) {
    if (!recJoinTracker || (rl !== recJoinTracker.calleeReadLog && !recJoinTracker.isRollover)) {
      foldReadLogWithMap(rl, foldMap, rewriter, liveRids);
    }
    return D.overlayWithReadLog(nextRaw, rl);
  }
  return nextRaw;
}

function foldReadLogWithMap(rl, foldMap, rewriter, liveRids, recJoinAccepted, keepRidReadInLog) {
  if (!rl || !foldMap || foldMap.size === 0) return;
  for (const [rid, baseId] of foldMap) {
    if (keepRidReadInLog) {
      rl.add(rid);
      if (rl._full) rl._full.add(rid);
    } else {
      rl.delete(rid);
      if (rl._full) rl._full.delete(rid);
      if (rl._fields) rl._fields.delete(rid);
      if (rl._auxMeta) rl._auxMeta.delete(rid);
      if (rl._freshAllocs) rl._freshAllocs.delete(rid);
      if (rl._freshMrabAllocs) rl._freshMrabAllocs.delete(rid);
      if (rl._arrPushWrites) rl._arrPushWrites.delete(rid);
      if (rl._recencyJoinWrites) rl._recencyJoinWrites.delete(rid);
    }
    if (!liveRids || liveRids.has(rid)) {
      rl.add(baseId);
      if (rl._full && !(recJoinAccepted && recJoinAccepted.has(baseId))) {
        rl._full.add(baseId);
      }
    }
  }
  if (rl._uwWrites && rl._uwWrites.size > 0) {
    for (const [bk, info] of rl._uwWrites) {
      if (!info) continue;
      const nv = info.val ? rewriter.rewriteVal(info.val) : info.val;
      const nk = info.keyMeta ? rewriter.rewriteVal(info.keyMeta) : info.keyMeta;
      if (nv !== info.val || nk !== info.keyMeta) {
        rl._uwWrites.set(bk, { val: nv, keyMeta: nk });
      }
    }
  }
  if (rl._arrPushWrites && rl._arrPushWrites.size > 0) {
    for (const [oid, info] of rl._arrPushWrites) {
      if (!info || !info.pushedVal) continue;
      const nv = rewriter.rewriteVal(info.pushedVal);
      if (nv !== info.pushedVal) {
        rl._arrPushWrites.set(oid, { oldLo: info.oldLo, pushedVal: nv });
      }
    }
  }
  if (rl._recencyJoinWrites && rl._recencyJoinWrites.size > 0) {
    for (const [oid, info] of rl._recencyJoinWrites) {
      if (!info) continue;
      let changed = false;
      const nExit = info.exitSummaryCell ? rewriter.rewriteCell(info.exitSummaryCell) : info.exitSummaryCell;
      if (nExit !== info.exitSummaryCell) changed = true;
      let nByPost = info.byPostCell;
      if (info.byPostCell && info.byPostCell.size > 0) {
        let mapDirty = false;
        const rebuilt = new Map();
        for (const [pc, sc] of info.byPostCell) {
          const npc = rewriter.rewriteCell(pc);
          const nsc = rewriter.rewriteCell(sc);
          if (npc !== pc || nsc !== sc) mapDirty = true;
          rebuilt.set(npc, nsc);
        }
        if (mapDirty) { nByPost = rebuilt; changed = true; }
      }
      if (changed) {
        rl._recencyJoinWrites.set(oid, { byPostCell: nByPost, exitSummaryCell: nExit, allocFnId: info.allocFnId || null });
      }
    }
  }
}

function rewriteDynKeyPart(part, foldMap) {
  if (part.startsWith('c:')) {
    const id = part.slice(2);
    if (foldMap.has(id)) return 'c:' + foldMap.get(id);
  } else if (part.startsWith('rp:')) {
    const colon = part.indexOf(':', 3);
    if (colon !== -1) {
      const id = part.slice(3, colon);
      if (foldMap.has(id)) return 'rp:' + foldMap.get(id) + part.slice(colon);
    }
  }
  return part;
}

function foldDynIdxWithMap(di, foldMap, rewriter) {
  if (!di) return di;
  let out = null;
  for (const dk in di) {
    const e = di[dk];
    if (!e) continue;
    const nv = e.val ? rewriter.rewriteVal(e.val) : e.val;
    const nObjIds = e.objIds ? rewriteArrayMapRecents(e.objIds, foldMap, true) : e.objIds;
    const nCovered = e.coveredObjIds ? rewriteArrayMapRecents(e.coveredObjIds, foldMap, true) : e.coveredObjIds;
    const nCells = e.cells ? rewriteArrayMapRecents(e.cells, foldMap, true) : e.cells;
    const sep = dk.indexOf('\0');
    const nextDk = sep !== -1
      ? (rewriteDynKeyPart(dk.slice(0, sep), foldMap) + '\0' + rewriteDynKeyPart(dk.slice(sep + 1), foldMap))
      : dk;
    if (nextDk !== dk || nv !== e.val || nObjIds !== e.objIds || nCovered !== e.coveredObjIds || nCells !== e.cells) {
      if (!out) out = Object.assign(Object.create(null), di);
      if (nextDk !== dk) {
        delete out[dk];
        // Dropping on key rewrite avoids unsoundly strong-merging two distinct
        // folded allocation sites under the same dynKey.
        continue;
      }
      out[dk] = Object.freeze(Object.assign({}, e, {
        val: nv,
        objIds: nObjIds,
        coveredObjIds: nCovered,
        cells: nCells,
      }));
    }
  }
  return out ? Object.freeze(out) : di;
}

function foldRegisteredCallbacks(ctx, foldMap, rewriter) {
  const cbs = ctx.events && ctx.events.registeredCallbacks;
  if (!Array.isArray(cbs) || cbs.length === 0) return;
  for (let i = 0; i < cbs.length; i++) {
    const cb = cbs[i];
    if (!cb) continue;
    if (cb.thisValue) {
      const nt = rewriter.rewriteVal(cb.thisValue);
      if (nt !== cb.thisValue) cb.thisValue = nt;
    }
    if (cb.firstParamValue) {
      const nf = rewriter.rewriteVal(cb.firstParamValue);
      if (nf !== cb.firstParamValue) cb.firstParamValue = nf;
    }
    if (cb.eventTarget) {
      const ne = rewriter.rewriteVal(cb.eventTarget);
      if (ne !== cb.eventTarget) cb.eventTarget = ne;
    }
    if (Array.isArray(cb.boundArgs)) {
      for (let bi = 0; bi < cb.boundArgs.length; bi++) {
        const nb = rewriter.rewriteVal(cb.boundArgs[bi]);
        if (nb !== cb.boundArgs[bi]) cb.boundArgs[bi] = nb;
      }
    }
    if (Array.isArray(cb.extraArgs)) {
      for (let ei = 0; ei < cb.extraArgs.length; ei++) {
        const ne = rewriter.rewriteVal(cb.extraArgs[ei]);
        if (ne !== cb.extraArgs[ei]) cb.extraArgs[ei] = ne;
      }
    }
    if (Array.isArray(cb.resolvedCaptures)) {
      for (let ci = 0; ci < cb.resolvedCaptures.length; ci++) {
        const rc = cb.resolvedCaptures[ci];
        if (!rc || !rc.value) continue;
        const nv = rewriter.rewriteVal(rc.value);
        if (nv !== rc.value) rc.value = nv;
      }
    }
    if (Array.isArray(cb.rawCaptures)) {
      let rcChanged = false;
      const nextRaw = new Array(cb.rawCaptures.length);
      for (let ci = 0; ci < cb.rawCaptures.length; ci++) {
        const cap = cb.rawCaptures[ci];
        if (!cap) { nextRaw[ci] = cap; continue; }
        const nVal = cap.value ? rewriter.rewriteVal(cap.value) : cap.value;
        const nEnvId = (cap.envCellId && foldMap.has(cap.envCellId)) ? foldMap.get(cap.envCellId) : cap.envCellId;
        const nEnvIds = cap.envCellIds ? rewriteSetMapRecents(cap.envCellIds, foldMap) : cap.envCellIds;
        if (nVal !== cap.value || nEnvId !== cap.envCellId || nEnvIds !== cap.envCellIds) {
          rcChanged = true;
          const nc = Object.assign({}, cap);
          if (nVal !== cap.value) nc.value = nVal;
          if (nEnvId !== cap.envCellId) nc.envCellId = nEnvId;
          if (nEnvIds !== cap.envCellIds) nc.envCellIds = nEnvIds;
          nextRaw[ci] = Object.freeze(nc);
        } else {
          nextRaw[ci] = cap;
        }
      }
      if (rcChanged) cb.rawCaptures = nextRaw;
    }
  }
}

function collectReturnReachableKeys(returnValue, rawH, callPreHeap, targetKeys) {
  if (!returnValue || !targetKeys || targetKeys.size === 0) return null;
  const reachable = new Set();
  const visitedCells = new Set();
  const seenVals = new Set();
  const q = [];
  const totalTarget = targetKeys.size;

  const markId = (id) => {
    if (typeof id !== 'string') return;
    if (targetKeys.has(id)) reachable.add(id);
    if (rawH && !visitedCells.has(id)) {
      const c = D.overlayGetRaw(rawH, id);
      if (c) {
        const preC = callPreHeap ? D.overlayGetRaw(callPreHeap, id) : undefined;
        if (c !== preC) {
          visitedCells.add(id);
          q.push(id);
        }
      }
    }
  };

  const scanVal = (root) => {
    if (!root || typeof root !== 'object' || reachable.size >= totalTarget || seenVals.has(root)) return;
    const stk = [root];
    while (stk.length > 0 && reachable.size < totalTarget) {
      const v = stk.pop();
      if (!v || typeof v !== 'object' || seenVals.has(v)) continue;
      seenVals.add(v);
      if (v.objId) markId(v.objId);
      if (v.fnCell) markId(v.fnCell);
      if (v._promiseBox && v._promiseBox.objId) markId(v._promiseBox.objId);
      if (v._proxyRevokeTarget) markId(v._proxyRevokeTarget);
      if (reachable.size >= totalTarget) return;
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
          if (!cap) continue;
          if (cap.envCellId) markId(cap.envCellId);
          if (cap.envCellIds) {
            for (const eid of cap.envCellIds) markId(eid);
          }
          if (cap.value) stk.push(cap.value);
        }
      } else if (v.kind === D.V.OPAQUE) {
        if (v.resolutionValue) stk.push(v.resolutionValue);
        if (v.rejectionValue) stk.push(v.rejectionValue);
      }
    }
  };

  scanVal(returnValue);
  if (rawH) {
    const maps = D.CELL_VALUE_MAPS;
    for (let qi = 0; qi < q.length && reachable.size < totalTarget; qi++) {
      const id = q[qi];
      const c = D.overlayGetRaw(rawH, id);
      if (!c) continue;
      const preC = callPreHeap ? D.overlayGetRaw(callPreHeap, id) : undefined;
      if (c === preC) continue;
      if (!preC || c.protos !== preC.protos || c.proto !== preC.proto) {
        const ps = D.cellProtos(c);
        for (let pi = 0; pi < ps.length; pi++) if (typeof ps[pi] === 'string') markId(ps[pi]);
      }
      if (Array.isArray(c.classChain) && (!preC || c.classChain !== preC.classChain)) {
        for (let ci = 0; ci < c.classChain.length; ci++) if (typeof c.classChain[ci] === 'string') markId(c.classChain[ci]);
      }
      for (let mi = 0; mi < maps.length && reachable.size < totalTarget; mi++) {
        const mn = maps[mi];
        const m = c[mn];
        if (!m) continue;
        const preM = preC && preC[mn];
        if (m === preM) continue;
        for (const fk in m) {
          const fv = m[fk];
          if (preM && preM[fk] === fv) continue;
          scanVal(fv);
          if (reachable.size >= totalTarget) break;
        }
      }
    }
  }
  return reachable.size > 0 ? reachable : null;
}

function collectReturnReachableHoistIds(res, recencyAllocs, callPreHeap) {
  if (!res || !res.returnValue || !recencyAllocs || recencyAllocs.size === 0) return null;
  const rawH = res.exitState && res.exitState.heap ? D.overlayWithoutReadLog(res.exitState.heap) : null;
  return collectReturnReachableKeys(res.returnValue, rawH, callPreHeap, recencyAllocs);
}

function foldRecencyAllocs(ctx, calleeFn, res, recencyAllocs, preCallHeap, snap, hoistOpts) {
  if (!res || !recencyAllocs || recencyAllocs.size === 0) return res;
  const leaked = collectLeakedRecencyIds(ctx, res, recencyAllocs, snap);
  const foldMap = new Map();
  const canHoistMap = !!(hoistOpts && hoistOpts.callerRecencyPreHeap && hoistOpts.hoistedOut && res.returnValue);
  const callPreHeap = (hoistOpts && hoistOpts.callPreHeap) || preCallHeap;
  const callerRolled = hoistOpts && hoistOpts.callerRolledOverRecencyIds;
  const hoistReachable = canHoistMap
    ? collectReturnReachableHoistIds(res, recencyAllocs, callPreHeap)
    : null;
  for (const [rid, baseId] of recencyAllocs) {
    if (leaked.has(rid)) {
      if (ctx.alloc && ctx.alloc.leakedRecencyIds) ctx.alloc.leakedRecencyIds.add(rid);
      if (res.exitState) noteObjectAllocation(ctx, res.exitState, rid);
    } else if (canHoistMap &&
        hoistReachable && hoistReachable.has(rid) &&
        !D.overlayGetRaw(hoistOpts.callerRecencyPreHeap, rid) &&
        !(callPreHeap && D.overlayGetRaw(callPreHeap, rid) !== undefined) &&
        !(callerRolled && callerRolled.has(rid))) {
      hoistOpts.hoistedOut.set(rid, baseId);
    } else {
      foldMap.set(rid, baseId);
    }
  }
  if (foldMap.size === 0) return res;

  const rewriter = createRecencyRewriter(foldMap);
  const typeDB = ctx ? ctx.typeDB : null;
  let exitBaseHeap = preCallHeap;
  if (foldMap.size === 1 && ctx && ctx.frame && ctx.frame.recencyCleanHeaps) {
    for (const rid of foldMap.keys()) {
      const ch = ctx.frame.recencyCleanHeaps.get(rid);
      if (ch) exitBaseHeap = ch;
    }
  }

  const calleeRl = hoistOpts && hoistOpts.calleeReadLog;
  let recJoinTracker = null;
  if (calleeRl && !calleeRl._fullScan && callPreHeap) {
    const eligible = new Map();
    const eligibleBases = new Set();
    let prevRecJoins = null;
    for (const [rid, baseId] of foldMap) {
      const notReadBase = !(calleeRl._full && calleeRl._full.has(baseId)) &&
        !(calleeRl._fields && calleeRl._fields.has(baseId));
      const onlyRecJoinOrUnread = !calleeRl.has(baseId) ||
        (notReadBase && calleeRl._recencyJoinWrites && calleeRl._recencyJoinWrites.has(baseId));
      if (onlyRecJoinOrUnread &&
          !D.isDomCellKey(baseId) && !baseId.startsWith('builtin:') && !baseId.startsWith('env:') &&
          D.overlayGetRaw(callPreHeap, baseId) !== undefined &&
          D.overlayGetRaw(callPreHeap, rid) === undefined) {
        eligible.set(rid, baseId);
        eligibleBases.add(baseId);
        if (calleeRl._recencyJoinWrites && calleeRl._recencyJoinWrites.has(baseId)) {
          if (!prevRecJoins) prevRecJoins = new Map();
          prevRecJoins.set(baseId, calleeRl._recencyJoinWrites.get(baseId));
        }
      }
    }
    if (eligible.size > 0) {
      const records = new Map();
      recJoinTracker = {
        calleeReadLog: calleeRl,
        origPreCallHeap: callPreHeap,
        eligible,
        eligibleBases,
        prevRecJoins,
        disqualified: new Set(),
        records,
        record(baseId, foldedBase, summaryRc, isExitState) {
          let rec = records.get(baseId);
          if (!rec) {
            rec = { byPostCell: new Map(), summaryCells: new Set(), exitSummaryCell: null };
            records.set(baseId, rec);
          }
          rec.byPostCell.set(foldedBase, summaryRc);
          rec.summaryCells.add(summaryRc);
          if (isExitState) rec.exitSummaryCell = summaryRc;
        },
      };
    }
  }

  const cbReachRids = new Set();
  const cbsForReach = ctx && ctx.events && ctx.events.registeredCallbacks;
  if (Array.isArray(cbsForReach) && cbsForReach.length > 0) {
    const markCbVal = (v) => {
      if (!v || typeof v !== 'object') return;
      for (const rid of foldMap.keys()) {
        if (!cbReachRids.has(rid) && valueMentionsObjId(v, rid)) cbReachRids.add(rid);
      }
    };
    for (let i = 0; i < cbsForReach.length && cbReachRids.size < foldMap.size; i++) {
      const cb = cbsForReach[i];
      if (!cb) continue;
      if (cb.thisValue) markCbVal(cb.thisValue);
      if (cb.firstParamValue) markCbVal(cb.firstParamValue);
      if (cb.eventTarget) markCbVal(cb.eventTarget);
      if (Array.isArray(cb.boundArgs)) {
        for (let bi = 0; bi < cb.boundArgs.length; bi++) markCbVal(cb.boundArgs[bi]);
      }
      if (Array.isArray(cb.extraArgs)) {
        for (let ei = 0; ei < cb.extraArgs.length; ei++) markCbVal(cb.extraArgs[ei]);
      }
      if (Array.isArray(cb.resolvedCaptures)) {
        for (let ci = 0; ci < cb.resolvedCaptures.length; ci++) {
          if (cb.resolvedCaptures[ci] && cb.resolvedCaptures[ci].value) markCbVal(cb.resolvedCaptures[ci].value);
        }
      }
      if (Array.isArray(cb.rawCaptures)) {
        for (let ci = 0; ci < cb.rawCaptures.length; ci++) {
          const cap = cb.rawCaptures[ci];
          if (!cap) continue;
          if (cap.envCellId && foldMap.has(cap.envCellId)) cbReachRids.add(cap.envCellId);
          if (cap.envCellIds) {
            for (const eid of cap.envCellIds) if (foldMap.has(eid)) cbReachRids.add(eid);
          }
          if (cap.value) markCbVal(cap.value);
        }
      }
    }
  }

  const collectLiveRidsForHeap = (heap, st, extraVals) => {
    if (!heap) return null;
    const rawH = D.overlayWithoutReadLog(heap);
    const present = new Set();
    for (const rid of foldMap.keys()) {
      if (D.overlayGetRaw(rawH, rid) !== undefined) present.add(rid);
    }
    if (present.size === 0) return null;
    const live = new Set();
    const visitedCells = new Set();
    const q = [];
    const markId = (id) => {
      if (typeof id !== 'string') return;
      if (present.has(id)) {
        if (!live.has(id)) {
          live.add(id);
          if (!visitedCells.has(id)) { visitedCells.add(id); q.push(id); }
        }
      } else if (id.endsWith(':proto')) {
        const base = id.slice(0, -6);
        if (present.has(base)) markId(base);
      } else if (present.has(id + ':proto')) {
        markId(id + ':proto');
      }
    };
    for (const rid of cbReachRids) {
      if (present.has(rid)) markId(rid);
    }
    if (live.size >= present.size) return live;
    const seenVals = new Set();
    const scanVal = (root) => {
      if (!root || typeof root !== 'object' || live.size >= present.size || seenVals.has(root)) return;
      const stk = [root];
      while (stk.length > 0 && live.size < present.size) {
        const v = stk.pop();
        if (!v || typeof v !== 'object' || seenVals.has(v)) continue;
        seenVals.add(v);
        if (v.objId) markId(v.objId);
        if (v.fnCell) markId(v.fnCell);
        if (v._promiseBox && v._promiseBox.objId) markId(v._promiseBox.objId);
        if (v.domCell) {
          markId(v.domCell);
          if (v.domCell.startsWith('celchild:cel:')) markId(v.domCell.slice('celchild:'.length));
        }
        if (v._proxyRevokeTarget) markId(v._proxyRevokeTarget);
        if (live.size >= present.size) return;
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
            if (!cap) continue;
            if (cap.envCellId) markId(cap.envCellId);
            if (cap.envCellIds) {
              for (const eid of cap.envCellIds) markId(eid);
            }
            if (cap.value) stk.push(cap.value);
          }
        } else if (v.kind === D.V.OPAQUE) {
          if (v.resolutionValue) stk.push(v.resolutionValue);
          if (v.rejectionValue) stk.push(v.rejectionValue);
        }
      }
    };
    if (Array.isArray(extraVals)) {
      for (let i = 0; i < extraVals.length && live.size < present.size; i++) scanVal(extraVals[i]);
    }
    if (st && live.size < present.size) {
      if (st.throws) {
        if (st.throws.pending) scanVal(st.throws.pending);
        if (st.throws.value) scanVal(st.throws.value);
      }
      if (calleeFn && Array.isArray(calleeFn.params)) {
        for (let pi = 0; pi < calleeFn.params.length && live.size < present.size; pi++) {
          if (calleeFn.params[pi] != null) scanVal(D.getReg(st, calleeFn.params[pi]));
        }
      }
      if (calleeFn && calleeFn._paramAliasRegs) {
        for (const pr of calleeFn._paramAliasRegs) {
          if (live.size >= present.size) break;
          scanVal(D.getReg(st, pr));
        }
      }
      if (calleeFn && calleeFn._finalSlotRegs) {
        for (const sk in calleeFn._finalSlotRegs) {
          if (live.size >= present.size) break;
          if (calleeFn._finalSlotRegs[sk] != null) scanVal(D.getReg(st, calleeFn._finalSlotRegs[sk]));
        }
      }
      if (st.dynIdx && live.size < present.size) {
        for (const dk in st.dynIdx) {
          if (live.size >= present.size) break;
          const de = st.dynIdx[dk];
          if (!de) continue;
          const sep = dk.indexOf('\0');
          if (sep !== -1) {
            const p0 = dk.slice(0, sep);
            const p1 = dk.slice(sep + 1);
            if (p0.startsWith('c:')) markId(p0.slice(2));
            else if (p0.startsWith('rp:')) { const c0 = p0.indexOf(':', 3); if (c0 !== -1) markId(p0.slice(3, c0)); }
            if (p1.startsWith('c:')) markId(p1.slice(2));
            else if (p1.startsWith('rp:')) { const c1 = p1.indexOf(':', 3); if (c1 !== -1) markId(p1.slice(3, c1)); }
          }
          scanVal(de.val);
          scanVal(de.obj);
          scanVal(de.key);
          if (Array.isArray(de.objIds)) {
            for (let oi = 0; oi < de.objIds.length; oi++) markId(de.objIds[oi]);
          }
          if (Array.isArray(de.coveredObjIds)) {
            for (let oi = 0; oi < de.coveredObjIds.length; oi++) markId(de.coveredObjIds[oi]);
          }
          if (Array.isArray(de.cells)) {
            for (let oi = 0; oi < de.cells.length; oi++) markId(de.cells[oi]);
          } else if (de.cells && typeof de.cells === 'object') {
            for (const cid in de.cells) markId(cid);
          }
        }
      }
    }
    const delta = D.overlaysDelta(exitBaseHeap, rawH).keys;
    for (const k of delta) {
      if (live.size >= present.size) break;
      if (foldMap.has(k)) continue;
      if (k.endsWith(':proto')) {
        const base = k.slice(0, -6);
        if (present.has(base)) markId(base);
      } else if (present.has(k + ':proto')) {
        markId(k + ':proto');
      }
      if (!visitedCells.has(k)) {
        visitedCells.add(k);
        q.push(k);
      }
    }
    const maps = D.CELL_VALUE_MAPS;
    for (let qi = 0; qi < q.length && live.size < present.size; qi++) {
      const id = q[qi];
      const c = D.overlayGetRaw(rawH, id);
      if (!c) continue;
      const preC = D.overlayGetRaw(exitBaseHeap, id);
      if (c === preC) continue;
      if (!preC || c.protos !== preC.protos || c.proto !== preC.proto) {
        const ps = D.cellProtos(c);
        for (let pi = 0; pi < ps.length; pi++) if (typeof ps[pi] === 'string') markId(ps[pi]);
      }
      if (Array.isArray(c.classChain) && (!preC || c.classChain !== preC.classChain)) {
        for (let ci = 0; ci < c.classChain.length; ci++) if (typeof c.classChain[ci] === 'string') markId(c.classChain[ci]);
      }
      if (c.meta && (!preC || c.meta !== preC.meta)) {
        const preMeta = preC && preC.meta;
        const markLink = (lv) => {
          if (!lv || lv.kind === D.V.BOTTOM) return;
          if (lv.kind === D.V.CONCRETE && typeof lv.value === 'string') markId(lv.value);
          else if (lv.kind === D.V.ONE_OF && lv.typeName === 'string' && Array.isArray(lv.values)) {
            for (let li = 0; li < lv.values.length; li++) markId(lv.values[li]);
          }
        };
        if (c.meta.domParentCell && (!preMeta || c.meta.domParentCell !== preMeta.domParentCell)) markLink(c.meta.domParentCell);
        if (c.meta.domSubtreeChildren && (!preMeta || c.meta.domSubtreeChildren !== preMeta.domSubtreeChildren)) markLink(c.meta.domSubtreeChildren);
      }
      for (let mi = 0; mi < maps.length && live.size < present.size; mi++) {
        const mn = maps[mi];
        const m = c[mn];
        if (!m) continue;
        const preM = preC && preC[mn];
        if (m === preM) continue;
        for (const fk in m) {
          const fv = m[fk];
          if (preM && preM[fk] === fv) continue;
          scanVal(fv);
          if (live.size >= present.size) break;
        }
      }
    }
    return live;
  };

  const everFoldedRids = new Set(cbReachRids);
  const recordFolded = (liveRids) => {
    if (!liveRids) return;
    for (const rid of liveRids) everFoldedRids.add(rid);
  };

  const foldState = (st, liveRids, isExitState) => {
    if (!st) return st;
    let cur = st;
    const origDynIdx = cur.dynIdx;
    if (cur.heap) {
      const nH = foldHeapWithMap(cur.heap, exitBaseHeap, foldMap, rewriter, typeDB, liveRids, recJoinTracker, isExitState);
      if (nH !== cur.heap) cur = D.withHeap(cur, nH);
    }
    if (cur.throws) {
      const nPend = cur.throws.pending ? rewriter.rewriteVal(cur.throws.pending) : cur.throws.pending;
      const nVal = cur.throws.value ? rewriter.rewriteVal(cur.throws.value) : cur.throws.value;
      if (nPend !== cur.throws.pending || nVal !== cur.throws.value) {
        cur = D.deriveState(cur, {
          throws: Object.freeze(Object.assign({}, cur.throws, { pending: nPend, value: nVal })),
        });
      }
    }
    if (calleeFn && Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
      for (let pi = 0; pi < calleeFn.params.length; pi++) {
        const pr = calleeFn.params[pi];
        const pv = D.getReg(cur, pr);
        if (!pv) continue;
        const npv = rewriter.rewriteVal(pv);
        if (npv !== pv) cur = D.setReg(cur, pr, npv);
      }
    }
    if (calleeFn && calleeFn._finalSlotRegs) {
      for (const sk in calleeFn._finalSlotRegs) {
        const sr = calleeFn._finalSlotRegs[sk];
        const sv = D.getReg(cur, sr);
        if (!sv) continue;
        const nsv = rewriter.rewriteVal(sv);
        if (nsv !== sv) cur = D.setReg(cur, sr, nsv);
      }
    }
    if (origDynIdx) {
      const ndi = foldDynIdxWithMap(origDynIdx, foldMap, rewriter);
      if (ndi !== cur.dynIdx) cur = D.deriveState(cur, { dynIdx: ndi });
    }
    return cur;
  };

  let patched = null;
  const nRet = res.returnValue ? rewriter.rewriteVal(res.returnValue) : res.returnValue;
  if (nRet !== res.returnValue) patched = Object.assign({}, res, { returnValue: nRet });
  if (res.thrownValue) {
    const nThr = rewriter.rewriteVal(res.thrownValue);
    if (nThr !== res.thrownValue) {
      patched = patched || Object.assign({}, res);
      patched.thrownValue = nThr;
    }
  }
  const hasExitVariants = !res.alwaysThrows &&
    Array.isArray(res.exitVariants) && res.exitVariants.length > 0 &&
    Array.isArray(res.exitVariantReturns) && res.exitVariantReturns.length === res.exitVariants.length;
  let foldedEvs = res.exitVariants;
  let anyEvDropped = false;
  if (Array.isArray(res.exitVariants) && res.exitVariants.length > 0) {
    let nEvs = null;
    for (let vi = 0; vi < res.exitVariants.length; vi++) {
      const ev = res.exitVariants[vi];
      if (!ev) continue;
      let evLive = null;
      if (hasExitVariants && ev.heap) {
        evLive = collectLiveRidsForHeap(ev.heap, ev, [res.exitVariantReturns[vi]]);
        if (evLive) {
          recordFolded(evLive);
          if (evLive.size < foldMap.size) anyEvDropped = true;
        }
      } else if (ev.heap) {
        for (const rid of foldMap.keys()) everFoldedRids.add(rid);
      }
      const nEv = foldState(ev, evLive, false);
      if (nEv !== ev) {
        if (!nEvs) nEvs = res.exitVariants.slice();
        nEvs[vi] = nEv;
      }
    }
    if (nEvs) {
      patched = patched || Object.assign({}, res);
      patched.exitVariants = nEvs;
      foldedEvs = nEvs;
    }
  }
  if (res.exitState) {
    let nES;
    if (hasExitVariants && anyEvDropped) {
      const esRl = res.exitState.heap && res.exitState.heap._readLog;
      let joinedH = null;
      let seenEvH = null;
      for (let vi = 0; vi < foldedEvs.length; vi++) {
        const ev = foldedEvs[vi];
        if (!ev || !ev.heap) continue;
        const vh = D.overlayWithoutReadLog(ev.heap);
        if (!joinedH) {
          joinedH = vh;
        } else if (vh !== joinedH) {
          if (!seenEvH) seenEvH = new Set([joinedH]);
          if (!seenEvH.has(vh)) {
            seenEvH.add(vh);
            joinedH = D.joinHeaps(joinedH, vh, typeDB);
          }
        }
      }
      if (recJoinTracker && joinedH) {
        for (const [baseId, rec] of recJoinTracker.records) {
          if (recJoinTracker.disqualified.has(baseId)) continue;
          let combined = null;
          for (const sc of rec.summaryCells) {
            combined = combined ? D.joinObject(combined, sc, null, null, { typeDB }, D.join) : sc;
          }
          const jp = D.overlayGetRaw(joinedH, baseId);
          if (combined && jp) {
            rec.byPostCell.set(jp, combined);
            rec.exitSummaryCell = combined;
          }
        }
      }
      const nextEsHeap = joinedH
        ? (esRl !== undefined ? D.overlayWithReadLog(joinedH, esRl) : joinedH)
        : res.exitState.heap;
      let curEs = nextEsHeap !== res.exitState.heap ? D.withHeap(res.exitState, nextEsHeap) : res.exitState;
      const esNoHeap = D.withHeap(curEs, null);
      const foldedEsNoHeap = foldState(esNoHeap, null, false);
      nES = foldedEsNoHeap === esNoHeap ? curEs : D.withHeap(foldedEsNoHeap, curEs.heap);
    } else {
      const esLive = collectLiveRidsForHeap(res.exitState.heap, res.exitState, [res.returnValue]);
      recordFolded(esLive);
      nES = foldState(res.exitState, esLive, true);
    }
    if (nES !== res.exitState) {
      patched = patched || Object.assign({}, res);
      patched.exitState = nES;
    }
  }
  if (res.thrownState) {
    const tsLive = collectLiveRidsForHeap(res.thrownState.heap, res.thrownState, [res.thrownValue]);
    recordFolded(tsLive);
    const nTS = foldState(res.thrownState, tsLive, false);
    if (nTS !== res.thrownState) {
      patched = patched || Object.assign({}, res);
      patched.thrownState = nTS;
    }
  }
  if (res.thrownHeap) {
    const thLive = collectLiveRidsForHeap(res.thrownHeap, null, [res.thrownValue]);
    recordFolded(thLive);
    const nTH = foldHeapWithMap(res.thrownHeap, exitBaseHeap, foldMap, rewriter, typeDB, thLive, recJoinTracker, false);
    if (nTH !== res.thrownHeap) {
      patched = patched || Object.assign({}, res);
      patched.thrownHeap = nTH;
    }
  }
  if (Array.isArray(res.thrownStates) && res.thrownStates.length > 0) {
    let nTs = null;
    for (let ti = 0; ti < res.thrownStates.length; ti++) {
      const ts = res.thrownStates[ti];
      if (!ts) continue;
      const tLive = collectLiveRidsForHeap(ts.heap, ts, [res.thrownValue]);
      recordFolded(tLive);
      const nT = foldState(ts, tLive, false);
      if (nT !== ts) {
        if (!nTs) nTs = res.thrownStates.slice();
        nTs[ti] = nT;
      }
    }
    if (nTs) {
      patched = patched || Object.assign({}, res);
      patched.thrownStates = nTs;
    }
  }
  if (Array.isArray(res.exitVariantReturns) && res.exitVariantReturns.length > 0) {
    let nEvR = null;
    for (let vi = 0; vi < res.exitVariantReturns.length; vi++) {
      const rv = res.exitVariantReturns[vi];
      const nrv = rv ? rewriter.rewriteVal(rv) : rv;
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

  foldRegisteredCallbacks(ctx, foldMap, rewriter);
  let recJoinAccepted = null;
  if (recJoinTracker && calleeRl) {
    for (const [rid, baseId] of recJoinTracker.eligible) {
      if (!everFoldedRids.has(rid)) continue;
      if (recJoinTracker.disqualified.has(baseId)) {
        if (calleeRl._recencyJoinWrites) calleeRl._recencyJoinWrites.delete(baseId);
        continue;
      }
      const rec = recJoinTracker.records.get(baseId);
      if (!rec || rec.byPostCell.size === 0) continue;
      if (!rec.exitSummaryCell && rec.summaryCells.size > 0) {
        let combined = null;
        for (const sc of rec.summaryCells) {
          combined = combined ? D.joinObject(combined, sc, null, null, { typeDB }, D.join) : sc;
        }
        rec.exitSummaryCell = combined;
      }
      if (!recJoinAccepted) recJoinAccepted = new Set();
      recJoinAccepted.add(baseId);
      if (!calleeRl._recencyJoinWrites) calleeRl._recencyJoinWrites = new Map();
      const prevRec = recJoinTracker.prevRecJoins && recJoinTracker.prevRecJoins.get(baseId);
      calleeRl._recencyJoinWrites.set(baseId, {
        byPostCell: rec.byPostCell,
        exitSummaryCell: rec.exitSummaryCell,
        allocFnId: (prevRec && prevRec.allocFnId) || (calleeFn ? calleeFn.id : null),
      });
    }
  }
  if (calleeRl) {
    foldReadLogWithMap(calleeRl, foldMap, rewriter, everFoldedRids, recJoinAccepted);
  }

  for (const [rid, baseId] of foldMap) {
    const didFold = everFoldedRids.has(rid);
    if (ctx.alloc && ctx.alloc.escapedObjIds && ctx.alloc.escapedObjIds.has(rid)) {
      if (didFold) ctx.alloc.escapedObjIds.add(baseId);
      ctx.alloc.escapedObjIds.delete(rid);
    }
    if (ctx.opaque && ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(rid)) {
      if (didFold) ctx.opaque.jsonEscapedObjIds.add(baseId);
      ctx.opaque.jsonEscapedObjIds.delete(rid);
      if (ctx.opaque.jsonEscapedLastCell) ctx.opaque.jsonEscapedLastCell.delete(rid);
      ctx.opaque.jsonEscapedVer++;
    }
    if (ctx.opaque && ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(rid)) {
      if (didFold) ctx.opaque.jsonOrProtoEscapedObjIds.add(baseId);
      ctx.opaque.jsonOrProtoEscapedObjIds.delete(rid);
      if (ctx.opaque.jsonOrProtoEscapedLastCell) ctx.opaque.jsonOrProtoEscapedLastCell.delete(rid);
      ctx.opaque.jsonOrProtoEscapedVer++;
    }
    if (ctx.frame && ctx.frame.deadGcObjIds && ctx.frame.deadGcObjIds.has(rid)) {
      ctx.frame.deadGcObjIds.delete(rid);
    }
  }

  return patched || res;
}

// Balakrishnan & Reps (2006) MRAB rollover: when an allocation site executes
// again inside the same activation (or a helper called in a caller's loop) and
// `recentId` (`baseId + '#r'`) already holds the previous iteration's singleton
// cell, fold the old `recentId` into `baseId` (`isSummary: true`) and rewrite
// all modified heap/dynIdx/callback references from `recentId -> baseId`,
// provided no live local/caller register, call-stack frame, pending throw/job,
// or unrewritten side-channel directly holds `recentId`. Returns the rolled
// `State` on success, or `null` if rollover is unsafe.
function buildLiveRegFilter(fn, blockId, stopInstr) {
  if (!fn || fn.hasDirectEval || !fn._liveAfterPhis || !blockId) return null;
  const bLive = fn._liveAfterPhis.get(blockId);
  const blk = fn.cfg && fn.cfg.blocks && fn.cfg.blocks.get(blockId);
  if (!bLive || !blk || !Array.isArray(blk.instructions)) return null;
  const live = new Set(bLive);
  if (fn._finalSlotRegs) {
    for (const sk in fn._finalSlotRegs) {
      const sr = fn._finalSlotRegs[sk];
      if (sr != null) live.add(sr);
    }
  }
  for (let ii = 0; ii < blk.instructions.length; ii++) {
    const bi = blk.instructions[ii];
    if (bi === stopInstr) break;
    if (bi && bi.dest) live.add(bi.dest);
  }
  if (stopInstr && stopInstr.dest) live.delete(stopInstr.dest);
  return live;
}

function tryRolloverRecencyId(ctx, state, recentId, baseId, excludeReg, instr) {
  if (!ctx || !state || !state.heap) return null;
  if (ctx.alloc && ctx.alloc.leakedRecencyIds && ctx.alloc.leakedRecencyIds.has(recentId)) {
    return null;
  }
  let ownerPreHeap = null;
  let ownerFrame = null;
  const cs = (ctx.walk && Array.isArray(ctx.walk.callerRegsStack)) ? ctx.walk.callerRegsStack : null;
  let ownerIdx = cs ? cs.length : 0;
  if (ctx.frame && ctx.frame.recencyAllocs && ctx.frame.recencyAllocs.has(recentId)) {
    ownerPreHeap = ctx.frame.recencyPreHeap;
    ownerFrame = ctx.frame;
  } else if (cs) {
    for (let fi = cs.length - 1; fi >= 0; fi--) {
      const sf = cs[fi] && cs[fi].savedFrame;
      if (sf && sf.recencyAllocs && sf.recencyAllocs.has(recentId)) {
        ownerPreHeap = sf.recencyPreHeap;
        ownerFrame = sf;
        ownerIdx = fi;
        break;
      }
    }
  }
  if (!ownerPreHeap || D.overlayGetRaw(ownerPreHeap, recentId)) return null;
  const curFn = (ctx.module && ctx.step && ctx.step.currentFnId)
    ? getFunctionById(ctx.module, ctx.step.currentFnId)
    : null;
  const curLive = buildLiveRegFilter(curFn, ctx.frame ? ctx.frame.blockId : null, instr || null);
  if (stateRegsMentionObjId(state, recentId, excludeReg, curLive)) return null;
  if (state.callStack && stackHasObjId(state.callStack, recentId, null)) return null;
  const seen = new Set();
  if (state.throws) {
    if (state.throws.pending && valueMentionsObjId(state.throws.pending, recentId, seen)) return null;
    if (state.throws.value && valueMentionsObjId(state.throws.value, recentId, seen)) return null;
  }
  if (Array.isArray(state.pendingJobs) && state.pendingJobs.length > 0) {
    for (let ji = 0; ji < state.pendingJobs.length; ji++) {
      const job = state.pendingJobs[ji];
      if (!job) continue;
      if (job.fn && valueMentionsObjId(job.fn, recentId, seen)) return null;
      if (job.thisVal && valueMentionsObjId(job.thisVal, recentId, seen)) return null;
      if (Array.isArray(job.args)) {
        for (let ai = 0; ai < job.args.length; ai++) {
          if (valueMentionsObjId(job.args[ai], recentId, seen)) return null;
        }
      }
    }
  }
  // Because `ownerPreHeap` does not contain `recentId`, caller frames strictly
  // below `ownerIdx` were saved before `ownerFrame` started and cannot mention
  // `recentId`. Only scan from `ownerIdx` upward.
  if (cs && ownerIdx < cs.length) {
    for (let fi = ownerIdx; fi < cs.length; fi++) {
      const fr = cs[fi];
      if (!fr) continue;
      if (fr.thisVal && valueMentionsObjId(fr.thisVal, recentId, seen)) return null;
      if (Array.isArray(fr.args)) {
        for (let ai = 0; ai < fr.args.length; ai++) {
          if (valueMentionsObjId(fr.args[ai], recentId, seen)) return null;
        }
      }
      if (fr.regs) {
        let frLive = fr._liveFilter;
        if (frLive === undefined) {
          frLive = buildLiveRegFilter(fr.callerFn, fr.callerBlockId, fr.callInstr);
          fr._liveFilter = frLive;
        }
        const frExcl = fr.callInstr && fr.callInstr.dest ? fr.callInstr.dest : null;
        if (frLive) {
          for (const reg of frLive) {
            if (frExcl && reg === frExcl) continue;
            const rv = D.overlayGetRaw(fr.regs, reg);
            if (rv && valueMentionsObjId(rv, recentId, seen)) return null;
          }
        } else {
          if (D.overlaySome(fr.regs, (reg, rv) => (!frExcl || reg !== frExcl) && valueMentionsObjId(rv, recentId, seen))) {
            return null;
          }
        }
      }
    }
  }
  if (ctx.events) {
    const promBoxes = ctx.events.promiseResolveBoxes;
    if (promBoxes && promBoxes.size > 0) {
      if (ctx.frame) ctx.frame.observedPromiseBox = true;
      for (const box of promBoxes.values()) {
        if (!box) continue;
        if (box.objId === recentId) return null;
        if (box.value && valueMentionsObjId(box.value, recentId, seen)) return null;
        if (box.rejected && valueMentionsObjId(box.rejected, recentId, seen)) return null;
      }
    }
    const dispEv = ctx.events.dispatchedEvents;
    if (dispEv && dispEv.size > 0) {
      for (const evVal of dispEv.values()) {
        if (valueMentionsObjId(evVal, recentId, seen)) return null;
      }
    }
    const emEv = ctx.events.emittedEventArgs;
    if (emEv && emEv.size > 0) {
      for (const em of emEv.values()) {
        if (!em) continue;
        if (em.thisValue && valueMentionsObjId(em.thisValue, recentId, seen)) return null;
        if (Array.isArray(em.args)) {
          for (let ei = 0; ei < em.args.length; ei++) {
            if (valueMentionsObjId(em.args[ei], recentId, seen)) return null;
          }
        }
      }
    }
    const chanMsgs = ctx.events.channelMessages;
    if (chanMsgs && chanMsgs.size > 0) {
      for (const msgList of chanMsgs.values()) {
        if (!Array.isArray(msgList)) continue;
        for (let mi = 0; mi < msgList.length; mi++) {
          if (valueMentionsObjId(msgList[mi], recentId, seen)) return null;
        }
      }
    }
  }
  if (ctx.frame && Array.isArray(ctx.frame.generatorYields)) {
    for (let yi = 0; yi < ctx.frame.generatorYields.length; yi++) {
      if (valueMentionsObjId(ctx.frame.generatorYields[yi], recentId, seen)) return null;
    }
  }
  if (ctx.tamper && ctx.tamper.protoWrites && ctx.tamper.protoWrites.size > 0) {
    for (const arr of ctx.tamper.protoWrites.values()) {
      if (!Array.isArray(arr)) continue;
      for (let pi = 0; pi < arr.length; pi++) {
        const pw = arr[pi];
        if (!pw) continue;
        if (pw.value && valueMentionsObjId(pw.value, recentId, seen)) return null;
        if (pw.target && valueMentionsObjId(pw.target, recentId, seen)) return null;
      }
    }
  }

  const foldMap = new Map([[recentId, baseId]]);
  const rewriter = createRecencyRewriter(foldMap);
  let nextState = state;
  const origDynIdx = nextState.dynIdx;
  const ndi = origDynIdx ? foldDynIdxWithMap(origDynIdx, foldMap, rewriter) : null;
  const origDenseRel = nextState.denseRel;
  const diffBaseHeap = (ownerFrame && ownerFrame.recencyCleanHeaps && ownerFrame.recencyCleanHeaps.get(recentId)) || ownerPreHeap;
  const curRl = nextState.heap && nextState.heap._readLog;
  const curFramePreHeap = ctx && ctx.frame && ctx.frame.recencyPreHeap;
  const keepRidReadInLog = !!(curFramePreHeap && D.overlayGetRaw(curFramePreHeap, recentId) !== undefined);
  const canTrackRolloverJoin = !!(
    curRl && !curRl._fullScan && curFramePreHeap &&
    !(curRl._full && curRl._full.has(baseId)) &&
    !(curRl._fields && curRl._fields.has(baseId)) &&
    !D.isDomCellKey(baseId) && !baseId.startsWith('builtin:') && !baseId.startsWith('env:') &&
    D.overlayGetRaw(curFramePreHeap, baseId) !== undefined
  );
  const rolloverTracker = canTrackRolloverJoin
    ? {
        isRollover: true,
        eligible: new Map(),
        eligibleBases: new Set([baseId]),
        disqualified: new Set(),
        rolloverSummary: null,
      }
    : null;
  const nH = foldHeapWithMap(nextState.heap, diffBaseHeap, foldMap, rewriter, ctx.typeDB, null, rolloverTracker);
  if (curRl && rolloverTracker) {
    let accepted = null;
    if (rolloverTracker.rolloverSummary && !rolloverTracker.disqualified.has(baseId)) {
      accepted = new Set([baseId]);
      if (!curRl._recencyJoinWrites) curRl._recencyJoinWrites = new Map();
      const prev = curRl._recencyJoinWrites.get(baseId);
      const nextSum = (prev && prev.exitSummaryCell)
        ? D.joinObject(prev.exitSummaryCell, rolloverTracker.rolloverSummary, null, null, { typeDB: ctx.typeDB }, D.join)
        : rolloverTracker.rolloverSummary;
      const curFnId = ctx.step && ctx.step.currentFnId ? ctx.step.currentFnId : null;
      curRl._recencyJoinWrites.set(baseId, {
        byPostCell: null,
        exitSummaryCell: nextSum,
        allocFnId: (prev && prev.allocFnId) || curFnId,
      });
    } else if (curRl._recencyJoinWrites) {
      curRl._recencyJoinWrites.delete(baseId);
    }
    foldReadLogWithMap(curRl, foldMap, rewriter, null, accepted, keepRidReadInLog);
  } else if (curRl) {
    if (nH === nextState.heap) {
      foldReadLogWithMap(curRl, foldMap, rewriter, null, null, keepRidReadInLog);
    } else if (keepRidReadInLog) {
      curRl.add(recentId);
      if (curRl._full) curRl._full.add(recentId);
    }
  }
  let nextDenseRel = origDenseRel;
  if (origDenseRel) {
    nextDenseRel = D.invalidateDenseRelForHeap(origDenseRel, nextState.heap, nH);
    if (origDenseRel.tail) {
      for (const tk in origDenseRel.tail) {
        const te = origDenseRel.tail[tk];
        if (!te) continue;
        let hasRecentWatch = false;
        let hasMutatedOther = false;
        if (te.watchIds) {
          for (let wi = 0; wi < te.watchIds.length; wi++) {
            const wid = te.watchIds[wi];
            if (wid === recentId) {
              hasRecentWatch = true;
            } else if (D.overlayGetRaw(nextState.heap, wid) !== D.overlayGetRaw(nH, wid)) {
              hasMutatedOther = true;
              break;
            }
          }
        }
        if (hasMutatedOther) continue;
        const nVal = rewriter.rewriteVal(te.val);
        if (hasRecentWatch || nVal !== te.val) {
          const nWatchIds = hasRecentWatch
            ? te.watchIds.map((w) => (w === recentId ? baseId : w))
            : te.watchIds;
          nextDenseRel = D.setDenseTailInRel(nextDenseRel, tk, nVal, nWatchIds, te.watchRegs);
        }
      }
    }
    const foldElemMap = (map, isPrev) => {
      if (!map) return;
      for (const ek in map) {
        const e = map[ek];
        if (!e) continue;
        let hasRecentWatch = false;
        let hasMutatedOther = false;
        if (e.watchIds) {
          for (let wi = 0; wi < e.watchIds.length; wi++) {
            const wid = e.watchIds[wi];
            if (wid === recentId) hasRecentWatch = true;
            else if (D.overlayGetRaw(nextState.heap, wid) !== D.overlayGetRaw(nH, wid)) {
              hasMutatedOther = true;
              break;
            }
          }
        }
        if (hasMutatedOther) continue;
        const nVal = rewriter.rewriteVal(e.val);
        const sep = ek.lastIndexOf('\0');
        const arrId = sep > 0 ? ek.slice(0, sep) : '';
        const newKey = (arrId === recentId) ? (baseId + ek.slice(sep)) : ek;
        if (hasRecentWatch || nVal !== e.val || newKey !== ek) {
          const nWatchIds = hasRecentWatch
            ? e.watchIds.map((w) => (w === recentId ? baseId : w))
            : e.watchIds;
          nextDenseRel = D.setDenseElemInRel(nextDenseRel, newKey, nVal, e.elemRegs, nWatchIds, isPrev);
        }
      }
    };
    foldElemMap(origDenseRel.elem, false);
    foldElemMap(origDenseRel.prevElem, true);
  }
  if (nH !== nextState.heap) {
    nextState = D.deriveState(nextState, { heap: nH, dynIdx: ndi, denseRel: nextDenseRel });
  } else if (ndi !== nextState.dynIdx || nextDenseRel !== nextState.denseRel) {
    nextState = D.deriveState(nextState, { dynIdx: ndi, denseRel: nextDenseRel });
  }
  if (ownerFrame) {
    if (!ownerFrame.recencyCleanHeaps) ownerFrame.recencyCleanHeaps = new Map();
    ownerFrame.recencyCleanHeaps.set(recentId, D.overlayFreeze(D.overlayWithoutReadLog(nH)));
    if (ownerFrame !== ctx.frame) {
      if (!ownerFrame.rolledOverRecencyIds) ownerFrame.rolledOverRecencyIds = new Set();
      ownerFrame.rolledOverRecencyIds.add(recentId);
    }
  }
  foldRegisteredCallbacks(ctx, foldMap, rewriter);
  if (ctx.alloc && ctx.alloc.escapedObjIds && ctx.alloc.escapedObjIds.has(recentId)) {
    ctx.alloc.escapedObjIds.add(baseId);
    ctx.alloc.escapedObjIds.delete(recentId);
  }
  if (ctx.opaque && ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(recentId)) {
    ctx.opaque.jsonEscapedObjIds.add(baseId);
    ctx.opaque.jsonEscapedObjIds.delete(recentId);
    if (ctx.opaque.jsonEscapedLastCell) ctx.opaque.jsonEscapedLastCell.delete(recentId);
    ctx.opaque.jsonEscapedVer++;
  }
  if (ctx.opaque && ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(recentId)) {
    ctx.opaque.jsonOrProtoEscapedObjIds.add(baseId);
    ctx.opaque.jsonOrProtoEscapedObjIds.delete(recentId);
    if (ctx.opaque.jsonOrProtoEscapedLastCell) ctx.opaque.jsonOrProtoEscapedLastCell.delete(recentId);
    ctx.opaque.jsonOrProtoEscapedVer++;
  }
  if (ctx.frame && ctx.frame.deadGcObjIds && ctx.frame.deadGcObjIds.has(recentId)) {
    ctx.frame.deadGcObjIds.delete(recentId);
  }
  return nextState;
}

module.exports = {
  collectReturnReachableKeys,
  foldRecencyAllocs,
  tryRolloverRecencyId,
};
