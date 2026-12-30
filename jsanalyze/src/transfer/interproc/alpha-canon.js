// transfer/interproc/alpha-canon.js — dynIdx rebinding, path-condition
// symbol projection, formula alpha-renaming, and structural/alpha summary
// canonicalization for interprocedural call caching.
//
// Strictly iterative; zero catch clauses; zero circular requires.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const GEN = require('../../generations.js');

function rebindDynIdx(srcDynIdx, fromThisKey, toThisKey, toTrackReg, validThisObjId, partMap) {
  if (!srcDynIdx) return null;
  const fromPrefix = (fromThisKey != null && toThisKey != null && validThisObjId != null)
    ? ('rp:' + fromThisKey + ':') : null;
  const toPrefix = fromPrefix ? ('rp:' + toThisKey + ':') : null;
  const rebindPart = (part) => {
    if (part.startsWith('c:') || part.startsWith('p:')) return { part, trackReg: null };
    if (fromPrefix && part.startsWith(fromPrefix)) {
      return { part: toPrefix + part.slice(fromPrefix.length), trackReg: toTrackReg };
    }
    if (partMap && partMap.has(part)) return partMap.get(part);
    return null;
  };
  let out = null;
  for (const dk in srcDynIdx) {
    const sep = dk.indexOf('\0');
    if (sep === -1) continue;
    let ro = rebindPart(dk.slice(0, sep));
    const rk = rebindPart(dk.slice(sep + 1));
    if (!rk) continue;
    const e = srcDynIdx[dk];
    if (!e || (!e.specialOnly && (!e.val || e.val.kind === D.V.BOTTOM))) continue;
    // `OPAQUE_JSON_COV_ID` entries are intraprocedural (dropped across
    // every CALL by `dropOpaqueDynIdx` in the worklist), so rebinding
    // them across call boundaries is dead on exit and would only defeat
    // function summary caching on entry.
    if (e.coveredObjIds && (e.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
        e.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) continue;
    let reboundSameVal = null;
    const pushReboundSame = (reg) => {
      if (reg == null || !partMap) return;
      const mapped = reg === D.DYN_IDX_RET_REG ? partMap.get(D.DYN_IDX_RET_REG) : partMap.get('r:' + reg);
      if (mapped && mapped.trackReg != null) {
        if (!reboundSameVal) reboundSameVal = [];
        if (reboundSameVal.indexOf(mapped.trackReg) === -1) reboundSameVal.push(mapped.trackReg);
      }
    };
    if (!e.partial || e.specialOnly) {
      if (!e.partial && e.aliasReg != null) pushReboundSame(e.aliasReg);
      if (e.sameValRegs && e.sameValRegs.length > 0) {
        for (let si = 0; si < e.sameValRegs.length; si++) pushReboundSame(e.sameValRegs[si]);
      }
    }
    if (!ro) {
      if (!e.partial && !e.specialOnly && reboundSameVal && reboundSameVal.length > 0 &&
          Array.isArray(e.coveredObjIds) && e.coveredObjIds.length === 1) {
        const cid = e.coveredObjIds[0];
        if (typeof cid === 'string' && !cid.startsWith('prim:') && !cid.startsWith('ctor:') &&
            !cid.startsWith('bm:') && cid !== 'fn:jp') {
          ro = { part: 'cell:' + cid, trackReg: null };
        }
      }
      if (!ro) continue;
    }
    const regs = [];
    if (ro.trackReg != null) regs.push(ro.trackReg);
    if (rk.trackReg != null && regs.indexOf(rk.trackReg) === -1) regs.push(rk.trackReg);
    if (e.specialOnly && (!reboundSameVal || reboundSameVal.length === 0)) continue;
    const reboundEntry = {
      val: e.specialOnly ? null : e.val,
      objIds: e.objIds,
      coveredObjIds: e.specialOnly ? [] : e.coveredObjIds,
      partial: e.specialOnly ? true : !!e.partial,
      regs,
      cells: e.cells,
      aliasReg: null,
      sameValRegs: reboundSameVal,
    };
    if (e.specialOnly) {
      reboundEntry.specialOnly = true;
      reboundEntry.protoStable = !!e.protoStable;
      reboundEntry.ctorStable = !!e.ctorStable;
      if (e.stableProps && e.stableProps.length > 0) {
        reboundEntry.stableProps = e.stableProps;
      }
    }
    if (!out) out = [];
    out.push({
      key: ro.part + '\0' + rk.part,
      entry: reboundEntry,
      srcKey: dk,
    });
  }
  return out;
}

function filterRebindableExitDynIdx(exitDm, calleeFn, calleeThisDynKey, entryDynEntryByKey) {
  if (!exitDm) return null;
  const calleeThisPrefix = calleeThisDynKey != null ? ('rp:' + calleeThisDynKey + ':') : null;
  let paramKeySet = null;
  if (calleeFn && Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
    paramKeySet = new Set();
    for (let pi = 0; pi < calleeFn.params.length; pi++) {
      if (calleeFn.params[pi] != null) paramKeySet.add('r:' + calleeFn.params[pi]);
    }
  }
  const isRebindablePart = (part) => (
    part.startsWith('c:') || part.startsWith('p:') ||
    (calleeThisPrefix !== null && part.startsWith(calleeThisPrefix)) ||
    !!(paramKeySet && paramKeySet.has(part))
  );
  const arrEqStr = (a, b) => {
    const al = a ? a.length : 0;
    const bl = b ? b.length : 0;
    if (al !== bl) return false;
    for (let i = 0; i < al; i++) if (a[i] !== b[i]) return false;
    return true;
  };
  const rebindableSameRegs = (ent) => {
    if (!ent) return null;
    let out = null;
    const push = (r) => {
      if (r == null) return;
      if (r !== D.DYN_IDX_RET_REG && !(paramKeySet && paramKeySet.has('r:' + r))) return;
      if (!out) out = [];
      if (out.indexOf(r) === -1) out.push(r);
    };
    if (!ent.partial || ent.specialOnly) {
      if (!ent.partial && ent.aliasReg != null) push(ent.aliasReg);
      if (ent.sameValRegs && ent.sameValRegs.length > 0) {
        for (let i = 0; i < ent.sameValRegs.length; i++) push(ent.sameValRegs[i]);
      }
    }
    return out;
  };
  let kept = null;
  for (const dk in exitDm) {
    const e = exitDm[dk];
    const entryE = entryDynEntryByKey ? entryDynEntryByKey.get(dk) : undefined;
    if (entryE && e === entryE) continue;
    const sep = dk.indexOf('\0');
    if (sep === -1) continue;
    const keyPart = dk.slice(sep + 1);
    if (!isRebindablePart(keyPart)) continue;
    if (!e || (!e.specialOnly && (!e.val || e.val.kind === D.V.BOTTOM))) continue;
    if (e.coveredObjIds && (e.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
        e.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) continue;
    const rebSame = rebindableSameRegs(e);
    if (e.specialOnly && (!rebSame || rebSame.length === 0)) continue;
    const objPart = dk.slice(0, sep);
    if (!isRebindablePart(objPart)) {
      const canRebindViaCell = !e.partial && !e.specialOnly &&
        rebSame && rebSame.length > 0 &&
        Array.isArray(e.coveredObjIds) && e.coveredObjIds.length === 1 &&
        typeof e.coveredObjIds[0] === 'string' &&
        !e.coveredObjIds[0].startsWith('prim:') && !e.coveredObjIds[0].startsWith('ctor:') &&
        !e.coveredObjIds[0].startsWith('bm:') && e.coveredObjIds[0] !== 'fn:jp';
      if (!canRebindViaCell) continue;
    }
    if (entryE &&
        !!e.partial === !!entryE.partial &&
        !!e.specialOnly === !!entryE.specialOnly &&
        !!e.protoStable === !!entryE.protoStable &&
        !!e.ctorStable === !!entryE.ctorStable &&
        arrEqStr(e.objIds, entryE.objIds) &&
        arrEqStr(e.coveredObjIds, entryE.coveredObjIds) &&
        arrEqStr(e.cells, entryE.cells) &&
        arrEqStr(e.stableProps, entryE.stableProps) &&
        (e.specialOnly || e.val === entryE.val || (e.val && entryE.val && D.equals(e.val, entryE.val))) &&
        arrEqStr(rebSame, rebindableSameRegs(entryE))) {
      continue;
    }
    if (!kept) kept = Object.create(null);
    kept[dk] = e;
  }
  return kept ? Object.freeze(kept) : null;
}

function projectPathKeyForSyms(p, symSet) {
  if (!p || !symSet || symSet.size === 0) return '';
  if (p.incompatible) return null;
  const pSorts = p.sorts;
  if (pSorts) {
    let intersects = false;
    for (const s of symSet) {
      if (Object.prototype.hasOwnProperty.call(pSorts, s)) { intersects = true; break; }
    }
    if (!intersects) return '';
  }
  const root = SMT.astOf(p);
  if (!root) return null;
  const conjs = [];
  const stk = [root];
  while (stk.length > 0) {
    const cur = stk.pop();
    if (!cur) continue;
    if (cur.op === 'and' && Array.isArray(cur.args)) {
      for (let i = cur.args.length - 1; i >= 0; i--) stk.push(cur.args[i]);
    } else {
      conjs.push(cur);
    }
  }
  const cSyms = new Array(conjs.length);
  for (let i = 0; i < conjs.length; i++) {
    const syms = [];
    const ws = [conjs[i]];
    while (ws.length > 0) {
      const n = ws.pop();
      if (!n) continue;
      if (n.sym !== undefined) syms.push(n.sym);
      else if (Array.isArray(n.args)) {
        for (let ai = 0; ai < n.args.length; ai++) ws.push(n.args[ai]);
      }
    }
    cSyms[i] = syms;
  }
  const active = new Set(symSet);
  const picked = new Uint8Array(conjs.length);
  let anyPicked = false;
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i < conjs.length; i++) {
      if (picked[i]) continue;
      const syms = cSyms[i];
      let hit = false;
      for (let si = 0; si < syms.length; si++) {
        if (active.has(syms[si])) { hit = true; break; }
      }
      if (hit) {
        picked[i] = 1;
        anyPicked = true;
        changed = true;
        for (let si = 0; si < syms.length; si++) active.add(syms[si]);
      }
    }
  }
  if (!anyPicked) return '';
  const parts = [];
  for (let i = 0; i < conjs.length; i++) {
    if (picked[i]) parts.push(SMT.serializeSmtAst(conjs[i]));
  }
  parts.sort();
  return parts.join('\x02');
}

function renameValFormulas(root, symMap, forFp, typeDB) {
  if (!root || root.kind === D.V.BOTTOM || !symMap || symMap.size === 0) return root;
  const memo = new Map();
  const walk = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return v;
    if (memo.has(v)) return memo.get(v);
    // Break cycles conservatively by storing identity first.
    memo.set(v, v);
    let out = v;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      let changed = false;
      const nextVars = new Array(v.variants.length);
      for (let i = 0; i < v.variants.length; i++) {
        const nv = walk(v.variants[i]);
        nextVars[i] = nv;
        if (nv !== v.variants[i]) changed = true;
      }
      let nf = v.formula;
      if (nf) {
        const rf = SMT.renameSymbols(nf, symMap);
        if (rf !== nf) { nf = rf; changed = true; }
      }
      if (changed) {
        out = forFp
          ? Object.freeze(Object.assign({}, v, { variants: nextVars, formula: nf }))
          : (nf !== v.formula
            ? Object.freeze(Object.assign({}, D.disjunct(nextVars, v.provenance, typeDB), { formula: nf }))
            : D.disjunct(nextVars, v.provenance, typeDB));
      }
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures) && v.captures.length > 0) {
      let changed = false;
      const nextCaps = new Array(v.captures.length);
      for (let i = 0; i < v.captures.length; i++) {
        const c = v.captures[i];
        if (c && c.value) {
          const nv = walk(c.value);
          if (nv !== c.value) {
            changed = true;
            nextCaps[i] = Object.freeze(Object.assign({}, c, { value: nv }));
            continue;
          }
        }
        nextCaps[i] = c;
      }
      if (changed) out = Object.freeze(Object.assign({}, v, { captures: nextCaps }));
    } else {
      let patch = null;
      if (v.formula) {
        const nf = SMT.renameSymbols(v.formula, symMap);
        if (nf !== v.formula) patch = { formula: nf };
      }
      if (v.kind === D.V.OPAQUE) {
        if (v.resolutionValue) {
          const nr = walk(v.resolutionValue);
          if (nr !== v.resolutionValue) { if (!patch) patch = {}; patch.resolutionValue = nr; }
        }
        if (v.rejectionValue) {
          const nj = walk(v.rejectionValue);
          if (nj !== v.rejectionValue) { if (!patch) patch = {}; patch.rejectionValue = nj; }
        }
      }
      if (patch) out = Object.freeze(Object.assign({}, v, patch));
    }
    memo.set(v, out);
    return out;
  };
  return walk(root);
}

function renameSingleCellFormulas(cell, symMap, typeDB) {
  if (!cell) return cell;
  let mapPatch = null;
  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
    const mName = D.CELL_VALUE_MAPS[mi];
    const m = cell[mName];
    if (!m) continue;
    let sub = null;
    for (const fk in m) {
      const ov = m[fk];
      const nv = renameValFormulas(ov, symMap, false, typeDB);
      if (nv !== ov) {
        if (!sub) sub = Object.create(null);
        sub[fk] = nv;
      }
    }
    if (sub) {
      if (!mapPatch) mapPatch = Object.create(null);
      mapPatch[mName] = sub;
    }
  }
  return mapPatch ? D.cellPatchMaps(cell, mapPatch) : cell;
}

function renamePatchFormulas(patch, symMap, typeDB) {
  if (!patch || !symMap || symMap.size === 0) return patch;
  let nextPatch = null;
  for (const [cid, cell] of patch) {
    if (!cell) continue;
    const nc = renameSingleCellFormulas(cell, symMap, typeDB);
    if (nc !== cell) {
      if (!nextPatch) nextPatch = new Map(patch);
      nextPatch.set(cid, nc);
    }
  }
  return nextPatch || patch;
}

function renameFieldPatchFormulas(fPatch, symMap, typeDB) {
  if (!fPatch || !symMap || symMap.size === 0) return fPatch;
  let nextFP = null;
  for (const [cid, delta] of fPatch) {
    if (!delta) continue;
    if (delta.isRecencyJoinDelta && delta.summaryCell) {
      const nc = renameSingleCellFormulas(delta.summaryCell, symMap, typeDB);
      if (nc !== delta.summaryCell) {
        if (!nextFP) nextFP = new Map(fPatch);
        nextFP.set(cid, Object.freeze(Object.assign({}, delta, { summaryCell: nc })));
      }
      continue;
    }
    if (!delta.entries) continue;
    let changed = false;
    const nextEntries = new Array(delta.entries.length);
    for (let ei = 0; ei < delta.entries.length; ei++) {
      const ent = delta.entries[ei];
      if (ent && ((ent.hasVal && ent.val) || ent.keyMeta)) {
        const nv = (ent.hasVal && ent.val) ? renameValFormulas(ent.val, symMap, false, typeDB) : ent.val;
        const nk = ent.keyMeta ? renameValFormulas(ent.keyMeta, symMap, false, typeDB) : ent.keyMeta;
        if (nv !== ent.val || nk !== ent.keyMeta) {
          changed = true;
          nextEntries[ei] = Object.assign({}, ent, { val: nv, keyMeta: nk });
          continue;
        }
      }
      nextEntries[ei] = ent;
    }
    if (changed) {
      if (!nextFP) nextFP = new Map(fPatch);
      nextFP.set(cid, Object.assign({}, delta, { entries: nextEntries }));
    }
  }
  return nextFP || fPatch;
}

const SAFE_STRUCT_CELL_KINDS = new Set([
  'Object', 'object', 'Array', 'Function', 'RegExp', 'Arguments',
  'ClosureCell', 'Event', 'Error', 'DOMException', 'Date', 'URL',
  'URLSearchParams', 'Headers', 'FormData', 'Blob', 'Request',
  'Response', 'AbortSignal', 'AbortController', 'Iterator', 'Set',
]);

function isExcludedStructOid(oid) {
  if (typeof oid !== 'string' || oid.length === 0) return true;
  return oid.startsWith('builtin:') || oid.startsWith('dom:') || oid.startsWith('env:') ||
    oid.startsWith('fn:') || oid.startsWith('prim:') || oid.startsWith('ctor:') ||
    oid.startsWith('bm:') || oid.endsWith(':proto');
}

function hasCellAccessors(c) {
  return !!(c && (c.getters || c.setters || c.symbolGetters || c.symbolSetters ||
    c.privateGetters || c.privateSetters || D.cellMeta(c, 'hasAccessor')));
}

function collectAllIdsFromValue(root, outSet) {
  if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return;
  const seen = new Set();
  const stack = [root];
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM || seen.has(v)) continue;
    seen.add(v);
    if (v.objId) outSet.add(v.objId);
    if (v.fnCell) outSet.add(v.fnCell);
    if (v.domCell) outSet.add(v.domCell);
    if (v._promiseBox && v._promiseBox.objId) outSet.add(v._promiseBox.objId);
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let i = 0; i < v.captures.length; i++) {
        const cap = v.captures[i];
        if (!cap) continue;
        if (cap.envCellId) outSet.add(cap.envCellId);
        if (cap.envCellIds) {
          for (const eid of cap.envCellIds) outSet.add(eid);
        }
        if (cap.value) stack.push(cap.value);
      }
    }
    if (v.resolutionValue) stack.push(v.resolutionValue);
    if (v.rejectionValue) stack.push(v.rejectionValue);
    if (v.refinedProps && typeof v.refinedProps === 'object') {
      for (const pk in v.refinedProps) {
        if (pk !== '_epoch' && v.refinedProps[pk] && typeof v.refinedProps[pk] === 'object') {
          stack.push(v.refinedProps[pk]);
        }
      }
    }
    if (v.boundCall) {
      if (v.boundCall.target) stack.push(v.boundCall.target);
      if (v.boundCall.thisArg) stack.push(v.boundCall.thisArg);
      if (v.boundCall.boundThis) stack.push(v.boundCall.boundThis);
      if (Array.isArray(v.boundCall.args)) {
        for (let i = 0; i < v.boundCall.args.length; i++) stack.push(v.boundCall.args[i]);
      }
      if (Array.isArray(v.boundCall.boundArgs)) {
        for (let i = 0; i < v.boundCall.boundArgs.length; i++) stack.push(v.boundCall.boundArgs[i]);
      }
    }
  }
}

const _closureNoSideFacet = new WeakSet();

function collectExcludedSideFacetIds(root, outSet, ctx, scanLiveRp) {
  if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return;
  if (root.kind === D.V.CLOSURE && _closureNoSideFacet.has(root)) return;
  const seen = new Set();
  const stack = [root];
  let foundAnySideFacet = false;
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM || seen.has(v)) continue;
    if (v.kind === D.V.CLOSURE && _closureNoSideFacet.has(v)) continue;
    seen.add(v);
    if (v.refinedProps) {
      foundAnySideFacet = true;
      if (scanLiveRp && GEN.refinementLive(ctx, v.refinedProps)) {
        for (const pk in v.refinedProps) {
          if (pk !== '_epoch') collectAllIdsFromValue(v.refinedProps[pk], outSet);
        }
      }
    }
    if (v.boundCall) {
      foundAnySideFacet = true;
      if (v.boundCall.target) collectAllIdsFromValue(v.boundCall.target, outSet);
      if (v.boundCall.thisArg) collectAllIdsFromValue(v.boundCall.thisArg, outSet);
      if (v.boundCall.boundThis) collectAllIdsFromValue(v.boundCall.boundThis, outSet);
      if (Array.isArray(v.boundCall.args)) {
        for (let i = 0; i < v.boundCall.args.length; i++) collectAllIdsFromValue(v.boundCall.args[i], outSet);
      }
      if (Array.isArray(v.boundCall.boundArgs)) {
        for (let i = 0; i < v.boundCall.boundArgs.length; i++) collectAllIdsFromValue(v.boundCall.boundArgs[i], outSet);
      }
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let i = 0; i < v.captures.length; i++) {
        if (v.captures[i] && v.captures[i].value) stack.push(v.captures[i].value);
      }
    }
    if (v.resolutionValue) stack.push(v.resolutionValue);
    if (v.rejectionValue) stack.push(v.rejectionValue);
  }
  if (!foundAnySideFacet && root.kind === D.V.CLOSURE) {
    for (const v of seen) {
      if (v && v.kind === D.V.CLOSURE && Object.isFrozen(v)) _closureNoSideFacet.add(v);
    }
  }
}

function formatMetaPartForStruct(v) {
  const lp = (v.labels && v.labels.size > 0)
    ? ':L[' + Array.from(v.labels).sort().join(',') + ']'
    : '';
  const sp = (v.sanitizedFor && v.sanitizedFor.size > 0)
    ? ':S[' + Array.from(v.sanitizedFor).sort().join(',') + ']'
    : '';
  return lp + sp;
}

// Strictly iterative, cycle-safe, zero-clone structural fingerprint formatter:
// substitutes canonical tags (`$A0:Kind:1`, `$F1:Function:0`, `$E2:F5:0:E`)
// directly without allocating frozen temporary closure graphs or invoking
// `crypto.createHash('sha256')`, reusing `D.valueFingerprint(v, true)` in O(1)
// for every unchanged leaf or single-instance static closure subtree.
function formatStructCanonFp(root, oidToTag, envToTag, multiInstFnIds) {
  if (!root || typeof root !== 'object') return 'none';
  const rk = root.kind;
  if (rk === D.V.OBJECT && !root.resolutionValue && !root.rejectionValue) {
    const tag = root.objId ? oidToTag.get(root.objId) : undefined;
    if (tag === undefined) return D.valueFingerprint(root, true);
    const baseFp = D.valueFingerprint(root, true);
    const prefix = 'R:' + root.objId + ':';
    if (baseFp.startsWith(prefix)) return 'R:' + tag + baseFp.slice(2 + root.objId.length);
    return D.valueFingerprint(Object.assign({}, root, { objId: tag }), true);
  }
  if (rk === D.V.CLOSURE && !(multiInstFnIds && multiInstFnIds.has(root.functionId))) {
    return D.valueFingerprint(root, true);
  }
  if (rk !== D.V.CLOSURE && rk !== D.V.DISJUNCT &&
      !(rk === D.V.OPAQUE && (root.resolutionValue || root.rejectionValue))) {
    return D.valueFingerprint(root, true);
  }

  const memoFp = new Map();
  const memoChanged = new Map();
  const active = new Set();
  const stack = [root];

  while (stack.length > 0) {
    const v = stack[stack.length - 1];
    if (!v || typeof v !== 'object' || memoFp.has(v)) {
      stack.pop();
      continue;
    }
    const k = v.kind;
    if (k === D.V.OBJECT && !v.resolutionValue && !v.rejectionValue) {
      stack.pop();
      const tag = v.objId ? oidToTag.get(v.objId) : undefined;
      if (tag !== undefined && tag !== v.objId) {
        const baseFp = D.valueFingerprint(v, true);
        const prefix = 'R:' + v.objId + ':';
        memoFp.set(v, baseFp.startsWith(prefix)
          ? ('R:' + tag + baseFp.slice(2 + v.objId.length))
          : D.valueFingerprint(Object.assign({}, v, { objId: tag }), true));
        memoChanged.set(v, true);
      } else {
        memoFp.set(v, D.valueFingerprint(v, true));
        memoChanged.set(v, false);
      }
      continue;
    }
    if ((k === D.V.CLOSURE && !(multiInstFnIds && multiInstFnIds.has(v.functionId))) ||
        (k !== D.V.CLOSURE && k !== D.V.DISJUNCT &&
         !(k === D.V.OPAQUE && (v.resolutionValue || v.rejectionValue)))) {
      stack.pop();
      memoFp.set(v, D.valueFingerprint(v, true));
      memoChanged.set(v, false);
      continue;
    }

    if (!active.has(v)) {
      active.add(v);
      let pushed = false;
      const pushChild = (c) => {
        if (!c || typeof c !== 'object' || memoFp.has(c) || active.has(c)) return;
        stack.push(c);
        pushed = true;
      };
      if (k === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) pushChild(v.variants[i]);
      } else if (k === D.V.CLOSURE && Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          if (v.captures[i] && v.captures[i].value) pushChild(v.captures[i].value);
        }
      }
      if (v.resolutionValue) pushChild(v.resolutionValue);
      if (v.rejectionValue) pushChild(v.rejectionValue);
      if (pushed) continue;
    }

    stack.pop();
    let changed = false;
    const childFp = (c) => {
      if (!c || typeof c !== 'object') return 'none';
      const mf = memoFp.get(c);
      if (mf !== undefined) {
        if (memoChanged.get(c)) changed = true;
        return mf;
      }
      return '~';
    };

    if (k === D.V.CLOSURE) {
      const fTag = v.fnCell ? oidToTag.get(v.fnCell) : undefined;
      if (fTag !== undefined && fTag !== v.fnCell) changed = true;
      let capPart = '';
      if (Array.isArray(v.captures) && v.captures.length > 0) {
        const capStrs = new Array(v.captures.length);
        for (let i = 0; i < v.captures.length; i++) {
          const c = v.captures[i];
          if (!c) { capStrs[i] = '_'; continue; }
          let envPart = '';
          if (c.envCellId) {
            const eTag = envToTag ? envToTag.get(c.envCellId) : undefined;
            if (eTag !== undefined && eTag !== c.envCellId) {
              changed = true;
              envPart = '@' + eTag;
            } else {
              envPart = '@' + c.envCellId;
            }
          } else if (c.envCellIds && c.envCellIds.size > 0) {
            envPart = '@{' + Array.from(c.envCellIds).sort().join('|') + '}';
          }
          capStrs[i] = c.innerReg + envPart + '=' + childFp(c.value);
        }
        capPart = ':C[' + capStrs.join(',') + ']';
      }
      if (!changed) {
        memoFp.set(v, D.valueFingerprint(v, true));
        memoChanged.set(v, false);
      } else {
        const fcPart = v.fnCell ? ':FC[' + (fTag !== undefined ? fTag : v.fnCell) + ']' : '';
        memoFp.set(v, 'f:' + v.functionId + fcPart + capPart + formatMetaPartForStruct(v));
        memoChanged.set(v, true);
      }
    } else if (k === D.V.DISJUNCT && Array.isArray(v.variants)) {
      const vStrs = new Array(v.variants.length);
      for (let i = 0; i < v.variants.length; i++) vStrs[i] = childFp(v.variants[i]);
      if (!changed) {
        memoFp.set(v, D.valueFingerprint(v, true));
        memoChanged.set(v, false);
      } else {
        vStrs.sort();
        const formPart = (v.formula && v.formula.expr)
          ? (v.formula.witnessOnly ? ':WF[' : ':F[') + v.formula.expr + ']'
          : '';
        memoFp.set(v, 'D[' + vStrs.join('|') + ']' + formatMetaPartForStruct(v) + formPart);
        memoChanged.set(v, true);
      }
    } else {
      const resFp = v.resolutionValue ? childFp(v.resolutionValue) : null;
      const rejFp = v.rejectionValue ? childFp(v.rejectionValue) : null;
      if (!changed) {
        memoFp.set(v, D.valueFingerprint(v, true));
        memoChanged.set(v, false);
      } else {
        const base = D.valueFingerprint(Object.assign({}, v, { resolutionValue: null, rejectionValue: null }), true);
        memoFp.set(v, base + (resFp !== null ? ':PR[' + resFp + ']' : '') + (rejFp !== null ? ':PJ[' + rejFp + ']' : ''));
        memoChanged.set(v, true);
      }
    }
  }
  return memoFp.has(root) ? memoFp.get(root) : D.valueFingerprint(root, true);
}

function createStructCanonGetter(args) {
  const { activeForInKey, calleeFn, calleeInit, closureCaptures, ctx, effectiveArgs, elemAliasTag, epochKey, extraArgsTag, heapIndependentInputs, instr, isArgDeadForRec, liveRpTag, noThisSafe, pathKey, rawPreCallHeap, recFpParts, thisValue } = args;
  // AST-level structural canonicalization across `thisValue`, `calleeInit`
  // parameters, extra arguments, and `closureCaptures`: alpha-rename safe
  // `V.OBJECT`, `V.DISJUNCT`, `V.CLOSURE` (`fnCell`, `captures`, `envCellId`),
  // `ClosureCell`, and `Event` cells to `$A0..$Ak` / `$F..` / `$E..` and
  // re-fingerprint canonicalized values directly so 96-char `#H:` Merkle
  // hashes never defeat summary reuse while preserving exact ECMA-262 §7.2.15
  // reference aliasing and singleton identity.
  let structCanon = undefined;
  const getStructCanon = () => {
    if (structCanon !== undefined) return structCanon;
    structCanon = null;
    if (heapIndependentInputs || elemAliasTag || !rawPreCallHeap) return null;

    const paramCount = calleeFn.params ? calleeFn.params.length : 0;
    const paramVals = paramCount > 0 ? new Array(paramCount) : null;
    for (let i = 0; i < paramCount; i++) {
      if (isArgDeadForRec(i) || (recFpParts.paramFps && recFpParts.paramFps[i] === '*')) {
        paramVals[i] = null;
      } else {
        paramVals[i] = D.getReg(calleeInit, calleeFn.params[i]);
      }
    }
    const usesExtraArgs = !!(calleeFn && (calleeFn.usesArguments || calleeFn.hasDirectEval || calleeFn.restParamIndex != null));
    const extraLen = (usesExtraArgs && effectiveArgs && effectiveArgs.length > paramCount)
      ? (effectiveArgs.length - paramCount) : 0;
    const nCaps = closureCaptures ? closureCaptures.length : 0;
    const capVals = nCaps > 0 ? new Array(nCaps) : null;
    for (let ci = 0; ci < nCaps; ci++) {
      const cap = closureCaptures[ci];
      capVals[ci] = (cap && cap.innerReg != null) ? D.getReg(calleeInit, cap.innerReg) : null;
    }
    const includeThis = !noThisSafe && !!thisValue;

    let excludedOids = null;
    const ensureExcluded = () => {
      if (!excludedOids) excludedOids = new Set();
      return excludedOids;
    };
    const scanLiveRp = !!(liveRpTag && liveRpTag.length > 0 && ctx && ctx.gens && ctx.gens.hasRefinements);
    let preScanSeenCc = null;
    const preScanExcluded = (v, ccDepth) => {
      if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM) return;
      if (ccDepth === 0 && v.kind === D.V.OBJECT && !v._promiseBox && !v.domCell && !v.boundCall && v.objId) {
        const c = D.overlayGetRaw(rawPreCallHeap, v.objId);
        if (c && c.kind === 'ClosureCell' && c.fields && c.fields.v &&
            !(preScanSeenCc && preScanSeenCc.has(v.objId))) {
          if (!preScanSeenCc) preScanSeenCc = new Set();
          preScanSeenCc.add(v.objId);
          preScanExcluded(c.fields.v, 1);
        }
      }
      if (!scanLiveRp && !v.boundCall && v.kind !== D.V.DISJUNCT && v.kind !== D.V.CLOSURE &&
          !v.resolutionValue && !v.rejectionValue) return;
      collectExcludedSideFacetIds(v, ensureExcluded(), ctx, scanLiveRp);
    };
    if (calleeFn.selfReg != null) {
      const selfVal = D.getReg(calleeInit, calleeFn.selfReg);
      if (selfVal && selfVal.kind !== D.V.BOTTOM) collectAllIdsFromValue(selfVal, ensureExcluded());
    }
    if (includeThis) preScanExcluded(thisValue, 0);
    if (paramVals) {
      for (let i = 0; i < paramCount; i++) if (paramVals[i]) preScanExcluded(paramVals[i], 0);
    }
    if (extraLen > 0) {
      for (let i = 0; i < extraLen; i++) {
        if (!isArgDeadForRec(paramCount + i)) preScanExcluded(effectiveArgs[paramCount + i], 0);
      }
    }
    if (capVals) {
      for (let ci = 0; ci < nCaps; ci++) if (capVals[ci]) preScanExcluded(capVals[ci], 0);
    }

    const oidToCanon = new Map();
    const oidToCanonIdx = new Map();
    const oidToTag = new Map();
    let envToTag = null;
    const canonOids = [];
    const canonCells = [];
    const canonMeta = [];
    const singObj = ctx && ctx.alloc ? ctx.alloc.singletonObjIds : null;
    const multiObj = ctx && ctx.alloc ? ctx.alloc.multiAllocObjIds : null;
    const singFn = ctx && ctx.alloc ? ctx.alloc.singletonFnCells : null;
    const multiFn = ctx && ctx.alloc ? ctx.alloc.multiAllocFnCells : null;
    const multiInstFnIds = ctx && ctx.alloc ? ctx.alloc.multiInstFnIds : null;

    let effEnvCells = null;
    const getEffEnvCells = () => {
      if (effEnvCells !== null) return effEnvCells;
      const base = (ctx && ctx.frame && ctx.frame.envCells) ? ctx.frame.envCells : null;
      const merged = base ? Object.assign(Object.create(null), base) : Object.create(null);
      if (closureCaptures && closureCaptures.length > 0) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const c = closureCaptures[ci];
          if (c && c.envCellId && c.slotKey) {
            const colon = c.slotKey.indexOf(':');
            if (colon > 0) merged[c.slotKey.slice(0, colon)] = c.envCellId;
          }
        }
      }
      effEnvCells = merged;
      return effEnvCells;
    };

    const canonSingBits = [];
    const tryAddObj = (oid) => {
      if (isExcludedStructOid(oid)) return false;
      if (excludedOids && excludedOids.has(oid)) return false;
      if (oidToCanon.has(oid)) return true;
      const c = D.overlayGetRaw(rawPreCallHeap, oid);
      if (!c || c.isDomCell || !SAFE_STRUCT_CELL_KINDS.has(c.kind) || hasCellAccessors(c)) return false;
      const idx = canonOids.length;
      const isSing = !!(singObj && singObj.has(oid) && !(multiObj && multiObj.has(oid)));
      oidToCanon.set(oid, '$A' + idx);
      oidToCanonIdx.set(oid, idx);
      oidToTag.set(oid, '$A' + idx + ':' + c.kind);
      canonOids.push(oid);
      canonCells.push(c);
      canonMeta.push({ isFnCell: false, isEnv: false });
      canonSingBits.push(isSing ? 1 : 0);
      return true;
    };

    const tryAddFnCell = (fc) => {
      if (isExcludedStructOid(fc)) return false;
      if (excludedOids && excludedOids.has(fc)) return false;
      if (oidToCanon.has(fc)) return true;
      const c = D.overlayGetRaw(rawPreCallHeap, fc);
      if (c !== undefined) {
        if (c.isDomCell || (c.kind !== 'Function' && c.kind !== 'Object' && c.kind !== 'object') || hasCellAccessors(c)) {
          return false;
        }
      }
      const idx = canonOids.length;
      const isSing = !!(singFn && singFn.has(fc) && !(multiFn && multiFn.has(fc)));
      oidToCanon.set(fc, '$A' + idx);
      oidToCanonIdx.set(fc, idx);
      oidToTag.set(fc, '$F' + idx + ':' + (c ? c.kind : 'U'));
      canonOids.push(fc);
      canonCells.push(c);
      canonMeta.push({ isFnCell: true, isEnv: false });
      canonSingBits.push(isSing ? 1 : 0);
      return true;
    };

    const tryAddEnvCell = (eid, declFnId) => {
      if (typeof eid !== 'string' || !eid.startsWith('env:')) return false;
      if (excludedOids && excludedOids.has(eid)) return false;
      if (oidToCanon.has(eid)) return true;
      const ec = D.overlayGetRaw(rawPreCallHeap, eid);
      if (ec !== undefined && ec.kind !== 'Env') return false;
      const effEnv = getEffEnvCells();
      const matchesLiveEnv = !!(effEnv && effEnv[declFnId] === eid);
      const idx = canonOids.length;
      oidToCanon.set(eid, '$A' + idx);
      oidToCanonIdx.set(eid, idx);
      if (!envToTag) envToTag = new Map();
      envToTag.set(eid, '$E' + idx + ':' + declFnId + ':' + (matchesLiveEnv ? '1' : '0') + ':' + (ec ? 'E' : 'U'));
      canonOids.push(eid);
      canonCells.push(ec);
      canonMeta.push({ isFnCell: false, isEnv: true });
      canonSingBits.push(0);
      return true;
    };

    const disjOrderKey = (v) => {
      if (!v || typeof v !== 'object') return '';
      if (v.kind === D.V.OBJECT && v.objId) {
        const c = D.overlayGetRaw(rawPreCallHeap, v.objId);
        return 'O|' + (v.typeName || '') + '|' + (c ? c.kind : '') + '|' + (c ? D.cellCacheFingerprint(c) : '');
      }
      if (v.kind === D.V.CLOSURE) {
        const c = v.fnCell ? D.overlayGetRaw(rawPreCallHeap, v.fnCell) : undefined;
        return 'C|' + (v.functionId || '') + '|' + (c ? D.cellCacheFingerprint(c) : '');
      }
      return 'X|' + v.kind;
    };

    // Unbox 1 hop of mutable ClosureCell boxes (`{ v: val }`) so captured
    // mutable objects/arrays receive the same structural canonicalization as
    // immutable captures. Record `(ccIdx, childTag)` entries into `ccTags` so
    // `stArgsFp` preserves exact kind, singleton status, and aliasing.
    let unboxedCcSet = null;
    let ccTags = null;
    const scanVal = (root, allowCcUnbox, ownerCcIdx) => {
      if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return false;
      if (root.kind === D.V.OBJECT && !root.resolutionValue && !root.rejectionValue) {
        if (root._promiseBox || root.domCell || root.boundCall || !root.objId) return false;
        const ok = tryAddObj(root.objId);
        if (!ok) return false;
        if (ownerCcIdx >= 0) {
          if (!ccTags) ccTags = [];
          ccTags.push(ownerCcIdx + ':' + oidToTag.get(root.objId));
        }
        if (allowCcUnbox) {
          const cIdx = oidToCanonIdx.get(root.objId);
          const cell = cIdx !== undefined ? canonCells[cIdx] : null;
          if (cell && cell.kind === 'ClosureCell' && cell.fields && cell.fields.v &&
              !(unboxedCcSet && unboxedCcSet.has(cIdx))) {
            if (!unboxedCcSet) unboxedCcSet = new Set();
            unboxedCcSet.add(cIdx);
            scanVal(cell.fields.v, false, cIdx);
          }
        }
        return true;
      }
      if (root.kind === D.V.CLOSURE && !(multiInstFnIds && multiInstFnIds.has(root.functionId))) {
        return false;
      }
      if (root.kind !== D.V.OBJECT && root.kind !== D.V.CLOSURE && root.kind !== D.V.DISJUNCT &&
          !(root.kind === D.V.OPAQUE && (root.resolutionValue || root.rejectionValue))) {
        return false;
      }
      let hit = false;
      const seen = new Set();
      const stack = [root];
      while (stack.length > 0) {
        const v = stack.pop();
        if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM || seen.has(v)) continue;
        seen.add(v);
        if (v.kind === D.V.OBJECT) {
          if (!v._promiseBox && !v.domCell && !v.boundCall && v.objId) {
            if (tryAddObj(v.objId)) {
              hit = true;
              if (ownerCcIdx >= 0) {
                if (!ccTags) ccTags = [];
                ccTags.push(ownerCcIdx + ':' + oidToTag.get(v.objId));
              }
              if (allowCcUnbox) {
                const cIdx = oidToCanonIdx.get(v.objId);
                const cell = cIdx !== undefined ? canonCells[cIdx] : null;
                if (cell && cell.kind === 'ClosureCell' && cell.fields && cell.fields.v &&
                    !(unboxedCcSet && unboxedCcSet.has(cIdx))) {
                  if (!unboxedCcSet) unboxedCcSet = new Set();
                  unboxedCcSet.add(cIdx);
                  scanVal(cell.fields.v, false, cIdx);
                }
              }
            }
          }
        } else if (v.kind === D.V.CLOSURE) {
          if (!(multiInstFnIds && multiInstFnIds.has(v.functionId))) continue;
          if (v.fnCell && tryAddFnCell(v.fnCell)) {
            hit = true;
            if (ownerCcIdx >= 0) {
              if (!ccTags) ccTags = [];
              ccTags.push(ownerCcIdx + ':' + oidToTag.get(v.fnCell));
            }
          }
          if (Array.isArray(v.captures)) {
            for (let ci = v.captures.length - 1; ci >= 0; ci--) {
              const cap = v.captures[ci];
              if (!cap) continue;
              if (cap.envCellId && !(cap.envCellIds && cap.envCellIds.size > 0) && cap.slotKey) {
                const colon = cap.slotKey.indexOf(':');
                if (colon > 0) {
                  const declFnId = cap.slotKey.slice(0, colon);
                  if (declFnId !== calleeFn.id && tryAddEnvCell(cap.envCellId, declFnId)) {
                    hit = true;
                    if (ownerCcIdx >= 0) {
                      if (!ccTags) ccTags = [];
                      ccTags.push(ownerCcIdx + ':' + envToTag.get(cap.envCellId));
                    }
                  }
                }
              }
              if (cap.value) stack.push(cap.value);
            }
          }
        } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          const vs = v.variants;
          if (vs.length >= 2) {
            let objClosCount = 0;
            for (let i = 0; i < vs.length; i++) {
              const vv = vs[i];
              if (vv && (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE)) objClosCount++;
            }
            if (objClosCount >= 2) {
              const decorated = vs.map((vv, idx) => ({ vv, k: disjOrderKey(vv), idx }));
              decorated.sort((a, b) => (a.k < b.k ? -1 : (a.k > b.k ? 1 : a.idx - b.idx)));
              for (let i = decorated.length - 1; i >= 0; i--) stack.push(decorated[i].vv);
            } else {
              for (let i = vs.length - 1; i >= 0; i--) stack.push(vs[i]);
            }
          } else if (vs.length === 1) {
            stack.push(vs[0]);
          }
        }
        if (v.rejectionValue) stack.push(v.rejectionValue);
        if (v.resolutionValue) stack.push(v.resolutionValue);
      }
      return hit;
    };

    const paramHits = paramCount > 0 ? new Uint8Array(paramCount) : null;
    for (let i = 0; i < paramCount; i++) {
      if (paramVals[i] && scanVal(paramVals[i], true, -1)) paramHits[i] = 1;
    }
    const extraHits = extraLen > 0 ? new Uint8Array(extraLen) : null;
    let anyExtraHit = false;
    for (let i = 0; i < extraLen; i++) {
      if (!isArgDeadForRec(paramCount + i) && scanVal(effectiveArgs[paramCount + i], true, -1)) {
        extraHits[i] = 1;
        anyExtraHit = true;
      }
    }
    const capHits = nCaps > 0 ? new Uint8Array(nCaps) : null;
    let anyCapHit = false;
    for (let ci = 0; ci < nCaps; ci++) {
      if (capVals[ci] && scanVal(capVals[ci], true, -1)) {
        capHits[ci] = 1;
        anyCapHit = true;
      }
    }
    const thisHit = includeThis ? scanVal(thisValue, true, -1) : false;

    if (canonOids.length === 0) return null;

    const fpCanon = (v) => formatStructCanonFp(v, oidToTag, envToTag, multiInstFnIds);
    const parts = [];
    if (calleeFn.params) {
      parts.push('p=');
      for (let i = 0; i < paramCount; i++) {
        parts.push(paramHits[i] ? fpCanon(paramVals[i]) : recFpParts.paramFps[i], ',');
      }
    }
    if (extraLen > 0) {
      if (anyExtraHit) {
        parts.push('|ea=');
        for (let i = 0; i < extraLen; i++) {
          const ev = effectiveArgs[paramCount + i];
          parts.push(extraHits[i] ? fpCanon(ev) : D.valueFingerprint(ev, true), ',');
        }
      } else if (recFpParts.extraArgsPart) {
        parts.push(recFpParts.extraArgsPart);
      }
    }
    if (nCaps > 0) {
      if (anyCapHit) {
        parts.push('|c=');
        for (let ci = 0; ci < nCaps; ci++) {
          if (!closureCaptures[ci]) continue;
          parts.push(capHits[ci] ? fpCanon(capVals[ci]) : recFpParts.capFps[ci], ',');
        }
      } else if (recFpParts.capsPart) {
        parts.push(recFpParts.capsPart);
      }
    }
    if (includeThis) {
      parts.push(thisHit ? ('|t=' + fpCanon(thisValue)) : recFpParts.thisPart);
    }
    if (ccTags && ccTags.length > 0) {
      parts.push('|cc=', ccTags.join(','));
    }
    if (extraArgsTag) parts.push(extraArgsTag);
    const stArgsFp = parts.join('');

    const structKey = 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=' + pathKey + epochKey;
    const structAnyPKey = 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=*' + epochKey;
    const csPart = '|cs=' + (instr && instr._id != null ? instr._id : '');
    const structSiteKeyNoFk = structKey + csPart;
    const structSiteKey = activeForInKey ? (structSiteKeyNoFk + '|fk=' + activeForInKey) : structSiteKeyNoFk;
    const structAnyPSiteKeyNoFk = structAnyPKey + csPart;
    const structAnyPSiteKey = activeForInKey ? (structAnyPSiteKeyNoFk + '|fk=' + activeForInKey) : structAnyPSiteKeyNoFk;
    structCanon = {
      oidToCanon,
      oidToCanonIdx,
      canonOids,
      canonCells,
      canonMeta,
      canonSingBits: Uint8Array.from(canonSingBits),
      excludedOids,
      structKey,
      structAnyPKey,
      structSiteKey,
      structSiteKeyNoFk,
      structAnyPSiteKey,
      structAnyPSiteKeyNoFk,
    };
    return structCanon;
  };
  return getStructCanon;
}

function createAlphaCanonBuilders(args) {
  const { activeForInKey, calleeFn, calleeInit, callerPath, closureCaptures, ctx, effectiveArgs, epochKey, extraArgsTag, heapIndependentInputs, instr, isArgDeadForRec, noThisSafe, pathKey, recFpParts, thisValue } = args;
  let _alphaScan = undefined;
  const getAlphaScan = () => {
    if (_alphaScan !== undefined) return _alphaScan;
    _alphaScan = null;
    const pathSorts = (callerPath && callerPath.sorts) || null;
    const unconstrainedSet = new Set();
    const symSortMap = new Map();
    const conflictedSyms = new Set();
    const st = [];
    const paramCount = calleeFn.params ? calleeFn.params.length : 0;
    if (calleeFn.params) {
      for (let i = 0; i < paramCount; i++) {
        if (isArgDeadForRec(i)) continue;
        const pv = D.getReg(calleeInit, calleeFn.params[i]);
        if (pv) st.push(pv);
      }
    }
    if (effectiveArgs && effectiveArgs.length > paramCount) {
      for (let ai = paramCount; ai < effectiveArgs.length; ai++) {
        if (isArgDeadForRec(ai)) continue;
        if (effectiveArgs[ai]) st.push(effectiveArgs[ai]);
      }
    }
    if (closureCaptures) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const c = closureCaptures[ci];
        const cv = c ? (c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : c.value) : null;
        if (cv) st.push(cv);
      }
    }
    if (!noThisSafe && thisValue) st.push(thisValue);
    const scanFormulaSorts = (f, markConflicted) => {
      if (!f) return;
      const fStack = [f];
      const fSeen = new Set();
      while (fStack.length > 0) {
        const cf = fStack.pop();
        if (!cf || fSeen.has(cf)) continue;
        fSeen.add(cf);
        if (cf.sorts) {
          for (const sn in cf.sorts) {
            if (markConflicted) {
              conflictedSyms.add(sn);
            } else if (!pathSorts || !Object.prototype.hasOwnProperty.call(pathSorts, sn)) {
              const srt = cf.sorts[sn];
              if (symSortMap.has(sn) && symSortMap.get(sn) !== srt) {
                conflictedSyms.add(sn);
              } else {
                symSortMap.set(sn, srt);
                unconstrainedSet.add(sn);
              }
            }
          }
        }
        if (cf._indexOfZero) {
          if (cf._indexOfZero.haystack) fStack.push(cf._indexOfZero.haystack);
          if (cf._indexOfZero.needle) fStack.push(cf._indexOfZero.needle);
        }
        if (cf._lastIndexOfZero) {
          if (cf._lastIndexOfZero.haystack) fStack.push(cf._lastIndexOfZero.haystack);
          if (cf._lastIndexOfZero.needle) fStack.push(cf._lastIndexOfZero.needle);
        }
      }
    };
    const markValSymsConflicted = (rv) => {
      if (!rv) return;
      const rs = [rv];
      const rSeen = new Set();
      while (rs.length > 0) {
        const x = rs.pop();
        if (!x || rSeen.has(x)) continue;
        rSeen.add(x);
        if (x.formula) scanFormulaSorts(x.formula, true);
        if (x.kind === D.V.DISJUNCT && Array.isArray(x.variants)) {
          for (let i = 0; i < x.variants.length; i++) if (x.variants[i]) rs.push(x.variants[i]);
        } else if (x.kind === D.V.OPAQUE) {
          if (x.resolutionValue) rs.push(x.resolutionValue);
          if (x.rejectionValue) rs.push(x.rejectionValue);
        }
      }
    };
    const seenV = new Set();
    while (st.length > 0) {
      const v = st.pop();
      if (!v || seenV.has(v)) continue;
      seenV.add(v);
      if (v.formula) scanFormulaSorts(v.formula, false);
      if (v.refinedProps && ctx.gens.hasRefinements && GEN.refinementLive(ctx, v.refinedProps)) {
        for (const rk in v.refinedProps) markValSymsConflicted(v.refinedProps[rk]);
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
    for (const sn of conflictedSyms) unconstrainedSet.delete(sn);
    if (unconstrainedSet.size === 0) return null;
    const symTable = (ctx && ctx.symbols && ctx.symbols.table) || null;
    const clsCache = new Map();
    const symRootClass = (sn) => {
      const hit = clsCache.get(sn);
      if (hit !== undefined) return hit;
      let cls = '';
      if (symTable && symTable[sn]) {
        let cur = sn;
        let meta = symTable[cur];
        const guard = new Set();
        while (meta && meta.parent && symTable[meta.parent] && !guard.has(cur)) {
          guard.add(cur);
          const pMeta = symTable[meta.parent];
          if (pMeta.splitRoot && typeof meta.splitIndex === 'number' && meta.splitIndex > 0) {
            cls = meta.parent + '#' + meta.splitIndex + (pMeta.jsonEncoded ? ':J' : '');
            clsCache.set(sn, cls);
            return cls;
          }
          cur = meta.parent;
          meta = pMeta;
        }
        cls = cur + (meta && meta.jsonEncoded ? ':J' : '');
      }
      clsCache.set(sn, cls);
      return cls;
    };
    _alphaScan = { unconstrainedSet, symSortMap, symRootClass };
    return _alphaScan;
  };
  const buildAlphaCanonFor = (maskStr, allowPure, epKeyStr) => {
    const scan = getAlphaScan();
    if (!scan) return null;
    const { unconstrainedSet, symSortMap, symRootClass } = scan;
    const symToIdx = new Map();
    const idxToSym = [];
    const canonSymMap = new Map();
    const registerSym = (raw) => {
      if (!unconstrainedSet.has(raw)) return false;
      let idx = symToIdx.get(raw);
      if (idx === undefined) {
        idx = idxToSym.length;
        symToIdx.set(raw, idx);
        idxToSym.push(raw);
        canonSymMap.set(raw, '$U' + idx + '<' + symRootClass(raw) + ':' + (symSortMap.get(raw) || '') + '>');
      }
      return true;
    };
    const collectFormulaSyms = (f) => {
      if (!f) return false;
      let hit = false;
      if (f.expr) {
        const matches = f.expr.match(/\|[^|]+\||"(?:""|[^"])*"|[^\s()|"]+/g);
        if (matches) {
          for (let mi = 0; mi < matches.length; mi++) {
            const tok = matches[mi];
            if (tok[0] === '"') continue;
            const raw = (tok[0] === '|' && tok[tok.length - 1] === '|') ? tok.slice(1, -1) : tok;
            if (registerSym(raw)) hit = true;
          }
        }
      }
      if (f.sorts) {
        for (const sn in f.sorts) {
          if (registerSym(sn)) hit = true;
        }
      }
      if (f._indexOfZero) {
        if (collectFormulaSyms(f._indexOfZero.haystack)) hit = true;
        if (collectFormulaSyms(f._indexOfZero.needle)) hit = true;
      }
      if (f._lastIndexOfZero) {
        if (collectFormulaSyms(f._lastIndexOfZero.haystack)) hit = true;
        if (collectFormulaSyms(f._lastIndexOfZero.needle)) hit = true;
      }
      return hit;
    };
    const collectValSyms = (root) => {
      if (!root || root.kind === D.V.BOTTOM) return false;
      let hit = false;
      const seen = new Set();
      const st = [root];
      while (st.length > 0) {
        const v = st.pop();
        if (!v || v.kind === D.V.BOTTOM || seen.has(v)) continue;
        seen.add(v);
        if (v.formula && collectFormulaSyms(v.formula)) hit = true;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = v.variants.length - 1; i >= 0; i--) {
            if (v.variants[i]) st.push(v.variants[i]);
          }
        } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
          for (let i = v.captures.length - 1; i >= 0; i--) {
            const cv = v.captures[i] && v.captures[i].value;
            if (cv) st.push(cv);
          }
        } else if (v.kind === D.V.OPAQUE) {
          if (v.rejectionValue) st.push(v.rejectionValue);
          if (v.resolutionValue) st.push(v.resolutionValue);
        }
      }
      return hit;
    };
    const paramCount = calleeFn.params ? calleeFn.params.length : 0;
    const paramVals = paramCount > 0 ? new Array(paramCount) : null;
    const paramHits = paramCount > 0 ? new Uint8Array(paramCount) : null;
    for (let i = 0; i < paramCount; i++) {
      if ((maskStr && maskStr[i] !== '1') || isArgDeadForRec(i)) continue;
      const pv = D.getReg(calleeInit, calleeFn.params[i]);
      paramVals[i] = pv;
      if (collectValSyms(pv)) paramHits[i] = 1;
    }
    let extraHits = null;
    const usesExtraArgs = !!(calleeFn && (calleeFn.usesArguments || calleeFn.hasDirectEval || calleeFn.restParamIndex != null));
    if (!maskStr && usesExtraArgs && effectiveArgs && effectiveArgs.length > paramCount) {
      const extraLen = effectiveArgs.length - paramCount;
      extraHits = new Uint8Array(extraLen);
      for (let i = 0; i < extraLen; i++) {
        if (collectValSyms(effectiveArgs[paramCount + i])) extraHits[i] = 1;
      }
    }
    let capVals = null;
    let capAnyHit = false;
    if (closureCaptures && closureCaptures.length > 0) {
      capVals = new Array(closureCaptures.length);
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const c = closureCaptures[ci];
        if (!c) continue;
        const cv = c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : null;
        capVals[ci] = cv;
        if (collectValSyms(cv)) capAnyHit = true;
      }
    }
    const thisHit = (!noThisSafe && thisValue) ? collectValSyms(thisValue) : false;
    if (symToIdx.size === 0) return null;
    const fpRenamed = (v) => D.valueFingerprint(renameValFormulas(v, canonSymMap, true), true);
    const parts = [];
    if (maskStr) {
      parts.push('pm=', maskStr, '|p=');
      for (let i = 0; i < paramCount; i++) {
        if (maskStr[i] !== '1') parts.push('*', ',');
        else parts.push(paramHits[i] ? fpRenamed(paramVals[i]) : recFpParts.paramFps[i], ',');
      }
    } else {
      if (paramCount > 0) {
        parts.push('p=');
        for (let i = 0; i < paramCount; i++) {
          parts.push(paramHits[i] ? fpRenamed(paramVals[i]) : recFpParts.paramFps[i], ',');
        }
      }
      if (extraHits) {
        let anyExtra = false;
        for (let i = 0; i < extraHits.length; i++) if (extraHits[i]) { anyExtra = true; break; }
        if (anyExtra) {
          parts.push('|ea=');
          for (let i = 0; i < extraHits.length; i++) {
            const ev = effectiveArgs[paramCount + i];
            parts.push(extraHits[i] ? fpRenamed(ev) : D.valueFingerprint(ev, true), ',');
          }
        } else if (recFpParts.extraArgsPart) {
          parts.push(recFpParts.extraArgsPart);
        }
      }
    }
    if (capVals) {
      if (capAnyHit) {
        parts.push('|c=');
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          if (!closureCaptures[ci]) continue;
          parts.push(fpRenamed(capVals[ci]), ',');
        }
      } else if (recFpParts.capsPart) {
        parts.push(recFpParts.capsPart);
      }
    }
    if (!noThisSafe && thisValue) {
      parts.push(thisHit ? ('|t=' + fpRenamed(thisValue)) : recFpParts.thisPart);
    }
    if (extraArgsTag) parts.push(extraArgsTag);
    const alphaCacheArgsFp = parts.join('');
    const alphaPureFp = allowPure ? alphaCacheArgsFp : null;
    const aFpBase = 'afp=' + calleeFn.id + '|a=' + alphaCacheArgsFp + '|p=' + pathKey + epKeyStr;
    const aFpAnyP = 'afp=' + calleeFn.id + '|a=' + alphaCacheArgsFp + '|p=*' + epKeyStr;
    const siteSfxNoFk = '|cs=' + instr._id;
    const siteSfx = activeForInKey ? (siteSfxNoFk + '|fk=' + activeForInKey) : siteSfxNoFk;
    const symSet = new Set(symToIdx.keys());
    let _noFormKeys = undefined;
    const stripAlphaFormulas = (rootVal) => {
      if (!rootVal) return rootVal;
      const formOnlyAlpha = (f) => {
        if (!f || !f.sorts) return false;
        let hasAny = false;
        for (const sn in f.sorts) {
          hasAny = true;
          if (!symSet.has(sn)) return false;
        }
        return hasAny;
      };
      const memo = new Map();
      const stripVal = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return v;
        if (memo.has(v)) return memo.get(v);
        memo.set(v, v);
        let out = v;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          let changed = false;
          const nv = new Array(v.variants.length);
          for (let i = 0; i < v.variants.length; i++) {
            const sv = stripVal(v.variants[i]);
            nv[i] = sv;
            if (sv !== v.variants[i]) changed = true;
          }
          const stripF = formOnlyAlpha(v.formula);
          if (changed || stripF) {
            const next = Object.assign({}, v, { variants: Object.freeze(nv) });
            if (stripF) next.formula = null;
            out = Object.freeze(next);
          }
        } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures) && v.captures.length > 0) {
          let changed = false;
          const nextCaps = new Array(v.captures.length);
          for (let i = 0; i < v.captures.length; i++) {
            const c = v.captures[i];
            if (c && c.value) {
              const sv = stripVal(c.value);
              if (sv !== c.value) {
                changed = true;
                nextCaps[i] = Object.freeze(Object.assign({}, c, { value: sv }));
                continue;
              }
            }
            nextCaps[i] = c;
          }
          if (changed) out = Object.freeze(Object.assign({}, v, { captures: nextCaps }));
        } else {
          let needCopy = formOnlyAlpha(v.formula);
          let nextRes = v.resolutionValue;
          let nextRej = v.rejectionValue;
          if (v.kind === D.V.OPAQUE) {
            if (nextRes) {
              const sr = stripVal(nextRes);
              if (sr !== nextRes) { nextRes = sr; needCopy = true; }
            }
            if (nextRej) {
              const sj = stripVal(nextRej);
              if (sj !== nextRej) { nextRej = sj; needCopy = true; }
            }
          }
          if (needCopy) {
            const next = Object.assign({}, v);
            if (formOnlyAlpha(next.formula)) next.formula = null;
            if (nextRes !== v.resolutionValue) next.resolutionValue = nextRes;
            if (nextRej !== v.rejectionValue) next.rejectionValue = nextRej;
            out = Object.freeze(next);
          }
        }
        memo.set(v, out);
        return out;
      };
      return stripVal(rootVal);
    };
    const getNoFormKeys = () => {
      if (_noFormKeys !== undefined) return _noFormKeys;
      const fpStripped = (v) => D.valueFingerprint(stripAlphaFormulas(v), true);
      const nfParts = [];
      if (maskStr) {
        nfParts.push('pm=', maskStr, '|p=');
        for (let i = 0; i < paramCount; i++) {
          if (maskStr[i] !== '1') nfParts.push('*', ',');
          else nfParts.push(paramHits[i] ? fpStripped(paramVals[i]) : recFpParts.paramFps[i], ',');
        }
      } else {
        if (paramCount > 0) {
          nfParts.push('p=');
          for (let i = 0; i < paramCount; i++) {
            nfParts.push(paramHits[i] ? fpStripped(paramVals[i]) : recFpParts.paramFps[i], ',');
          }
        }
        if (extraHits) {
          let anyExtra = false;
          for (let i = 0; i < extraHits.length; i++) if (extraHits[i]) { anyExtra = true; break; }
          if (anyExtra) {
            nfParts.push('|ea=');
            for (let i = 0; i < extraHits.length; i++) {
              const ev = effectiveArgs[paramCount + i];
              nfParts.push(extraHits[i] ? fpStripped(ev) : D.valueFingerprint(ev, true), ',');
            }
          } else if (recFpParts.extraArgsPart) {
            nfParts.push(recFpParts.extraArgsPart);
          }
        }
      }
      if (capVals) {
        if (capAnyHit) {
          nfParts.push('|c=');
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            if (!closureCaptures[ci]) continue;
            nfParts.push(fpStripped(capVals[ci]), ',');
          }
        } else if (recFpParts.capsPart) {
          nfParts.push(recFpParts.capsPart);
        }
      }
      if (!noThisSafe && thisValue) {
        nfParts.push(thisHit ? ('|t=' + fpStripped(thisValue)) : recFpParts.thisPart);
      }
      if (extraArgsTag) nfParts.push(extraArgsTag);
      const nfArgsFp = nfParts.join('');
      const nfFpBase = 'fp=' + calleeFn.id + '|a=' + nfArgsFp + '|p=' + pathKey + epKeyStr;
      const nfFpAnyP = 'fp=' + calleeFn.id + '|a=' + nfArgsFp + '|p=*' + epKeyStr;
      _noFormKeys = {
        pureKey: allowPure ? ('b=' + calleeFn.id + '|a=' + nfArgsFp + '|p=' + pathKey + epKeyStr) : null,
        pureAnyPKey: allowPure ? ('b=' + calleeFn.id + '|a=' + nfArgsFp + '|p=*' + epKeyStr) : null,
        fpBaseKey: nfFpBase,
        fpSiteKey: nfFpBase + siteSfx,
        fpSiteKeyNoFk: nfFpBase + siteSfxNoFk,
        fpAnyPBaseKey: nfFpAnyP,
        fpAnyPSiteKey: nfFpAnyP + siteSfx,
        fpAnyPSiteKeyNoFk: nfFpAnyP + siteSfxNoFk,
      };
      return _noFormKeys;
    };
    return {
      symToIdx,
      idxToSym,
      symSet,
      pureKey: alphaPureFp ? ('ab=' + calleeFn.id + '|a=' + alphaPureFp + '|p=' + pathKey + epKeyStr) : null,
      pureAnyPKey: alphaPureFp ? ('ab=' + calleeFn.id + '|a=' + alphaPureFp + '|p=*' + epKeyStr) : null,
      fpBaseKey: aFpBase,
      fpSiteKey: aFpBase + siteSfx,
      fpSiteKeyNoFk: aFpBase + siteSfxNoFk,
      fpAnyPBaseKey: aFpAnyP,
      fpAnyPSiteKey: aFpAnyP + siteSfx,
      fpAnyPSiteKeyNoFk: aFpAnyP + siteSfxNoFk,
      getNoFormKeys,
    };
  };
  let alphaCanon = undefined;
  const getAlphaCanon = () => {
    if (alphaCanon !== undefined) return alphaCanon;
    alphaCanon = buildAlphaCanonFor(
      null,
      !!(heapIndependentInputs && !extraArgsTag),
      epochKey
    );
    return alphaCanon;
  };
  return { buildAlphaCanonFor, getAlphaCanon };
}

module.exports = {
  rebindDynIdx,
  filterRebindableExitDynIdx,
  projectPathKeyForSyms,
  renameValFormulas,
  renamePatchFormulas,
  renameFieldPatchFormulas,
  createStructCanonGetter,
  createAlphaCanonBuilders,
};
