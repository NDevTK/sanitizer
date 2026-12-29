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

function foldHeapWithMap(heap, preHeap, foldMap, rewriter, typeDB) {
  if (!heap) return heap;
  const rl = heap._readLog;
  const raw = D.overlayWithoutReadLog(heap);
  const delta = D.overlaysDelta(preHeap, raw).keys;
  const rewritten = new Map();
  let anyWork = false;
  for (const k of delta) {
    const c = D.overlayGetRaw(raw, k);
    if (!c) continue;
    const nc = rewriter.rewriteCell(c);
    if (nc !== c) {
      rewritten.set(k, nc);
      anyWork = true;
    } else if (foldMap.has(k)) {
      rewritten.set(k, c);
      anyWork = true;
    }
  }
  for (const rid of foldMap.keys()) {
    if (!rewritten.has(rid)) {
      const rc = D.overlayGetRaw(raw, rid);
      if (rc) {
        rewritten.set(rid, rewriter.rewriteCell(rc));
        anyWork = true;
      }
    }
  }
  if (!anyWork) return heap;
  let nextRaw = raw;
  const updates = new Map();
  for (const [k, c] of rewritten) {
    if (!foldMap.has(k)) updates.set(k, c);
  }
  for (const [rid, baseId] of foldMap) {
    const rc = rewritten.get(rid);
    if (!rc) continue;
    const summaryRc = rc.isSummary ? rc : Object.freeze(Object.assign({}, rc, { isSummary: true }));
    const curBase = updates.has(baseId)
      ? updates.get(baseId)
      : D.overlayGetRaw(raw, baseId);
    const foldedBase = curBase
      ? D.joinObject(curBase, summaryRc, null, null, { typeDB }, D.join)
      : summaryRc;
    updates.set(baseId, foldedBase);
    nextRaw = D.overlayDelete(nextRaw, rid);
  }
  if (updates.size > 0) {
    nextRaw = D.overlayMergeMap(nextRaw, updates);
  }
  if (rl !== undefined) {
    foldReadLogWithMap(rl, foldMap, rewriter);
    return D.overlayWithReadLog(nextRaw, rl);
  }
  return nextRaw;
}

function foldReadLogWithMap(rl, foldMap, rewriter) {
  if (!rl || !foldMap || foldMap.size === 0) return;
  for (const [rid, baseId] of foldMap) {
    rl.delete(rid);
    if (rl._full) rl._full.delete(rid);
    if (rl._fields) rl._fields.delete(rid);
    if (rl._auxMeta) rl._auxMeta.delete(rid);
    if (rl._freshAllocs) rl._freshAllocs.delete(rid);
    rl.add(baseId);
    if (rl._full) rl._full.add(baseId);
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

function isDirectlyReturnedObjId(val, rid) {
  if (!val || typeof val !== 'object') return false;
  if (val.kind === D.V.OBJECT) return val.objId === rid;
  if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
    for (let i = 0; i < val.variants.length; i++) {
      const v = val.variants[i];
      if (v && v.kind === D.V.OBJECT && v.objId === rid) return true;
    }
  }
  return false;
}

function foldRecencyAllocs(ctx, calleeFn, res, recencyAllocs, preCallHeap, snap, hoistOpts) {
  if (!res || !recencyAllocs || recencyAllocs.size === 0) return res;
  const leaked = collectLeakedRecencyIds(ctx, res, recencyAllocs, snap);
  const foldMap = new Map();
  const canHoistMap = !!(hoistOpts && hoistOpts.callerRecencyPreHeap && hoistOpts.hoistedOut && res.returnValue);
  for (const [rid, baseId] of recencyAllocs) {
    if (leaked.has(rid)) {
      if (ctx.alloc && ctx.alloc.leakedRecencyIds) ctx.alloc.leakedRecencyIds.add(rid);
      if (res.exitState) noteObjectAllocation(ctx, res.exitState, rid);
    } else if (canHoistMap &&
        isDirectlyReturnedObjId(res.returnValue, rid) &&
        !D.overlayGetRaw(hoistOpts.callerRecencyPreHeap, rid)) {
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

  const foldState = (st) => {
    if (!st) return st;
    let cur = st;
    const origDynIdx = cur.dynIdx;
    if (cur.heap) {
      const nH = foldHeapWithMap(cur.heap, exitBaseHeap, foldMap, rewriter, typeDB);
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
  if (res.exitState) {
    const nES = foldState(res.exitState);
    if (nES !== res.exitState) {
      patched = patched || Object.assign({}, res);
      patched.exitState = nES;
    }
  }
  if (res.thrownState) {
    const nTS = foldState(res.thrownState);
    if (nTS !== res.thrownState) {
      patched = patched || Object.assign({}, res);
      patched.thrownState = nTS;
    }
  }
  if (res.thrownHeap) {
    const nTH = foldHeapWithMap(res.thrownHeap, exitBaseHeap, foldMap, rewriter, typeDB);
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
      const nT = foldState(ts);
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
  if (Array.isArray(res.exitVariants) && res.exitVariants.length > 0) {
    let nEvs = null;
    for (let vi = 0; vi < res.exitVariants.length; vi++) {
      const ev = res.exitVariants[vi];
      if (!ev) continue;
      const nEv = foldState(ev);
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
  if (hoistOpts && hoistOpts.calleeReadLog) {
    foldReadLogWithMap(hoistOpts.calleeReadLog, foldMap, rewriter);
  }

  for (const [rid, baseId] of foldMap) {
    if (ctx.alloc && ctx.alloc.escapedObjIds && ctx.alloc.escapedObjIds.has(rid)) {
      ctx.alloc.escapedObjIds.add(baseId);
      ctx.alloc.escapedObjIds.delete(rid);
    }
    if (ctx.opaque && ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(rid)) {
      ctx.opaque.jsonEscapedObjIds.add(baseId);
      ctx.opaque.jsonEscapedObjIds.delete(rid);
      if (ctx.opaque.jsonEscapedLastCell) ctx.opaque.jsonEscapedLastCell.delete(rid);
      ctx.opaque.jsonEscapedVer++;
    }
    if (ctx.opaque && ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(rid)) {
      ctx.opaque.jsonOrProtoEscapedObjIds.add(baseId);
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
  const nH = foldHeapWithMap(nextState.heap, diffBaseHeap, foldMap, rewriter, ctx.typeDB);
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
  } else {
    if (nextState.heap && nextState.heap._readLog !== undefined) {
      foldReadLogWithMap(nextState.heap._readLog, foldMap, rewriter);
    }
    if (ndi !== nextState.dynIdx || nextDenseRel !== nextState.denseRel) {
      nextState = D.deriveState(nextState, { dynIdx: ndi, denseRel: nextDenseRel });
    }
  }
  if (ownerFrame) {
    if (!ownerFrame.recencyCleanHeaps) ownerFrame.recencyCleanHeaps = new Map();
    ownerFrame.recencyCleanHeaps.set(recentId, D.overlayFreeze(D.overlayWithoutReadLog(nH)));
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
  foldRecencyAllocs,
  tryRolloverRecencyId,
};
