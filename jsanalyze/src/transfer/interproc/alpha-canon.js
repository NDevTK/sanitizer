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

function renamePatchFormulas(patch, symMap, typeDB) {
  if (!patch || !symMap || symMap.size === 0) return patch;
  let nextPatch = null;
  for (const [cid, cell] of patch) {
    if (!cell) continue;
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
    if (mapPatch) {
      if (!nextPatch) nextPatch = new Map(patch);
      nextPatch.set(cid, D.cellPatchMaps(cell, mapPatch));
    }
  }
  return nextPatch || patch;
}

function renameFieldPatchFormulas(fPatch, symMap, typeDB) {
  if (!fPatch || !symMap || symMap.size === 0) return fPatch;
  let nextFP = null;
  for (const [cid, delta] of fPatch) {
    if (!delta || !delta.entries) continue;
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

function createStructCanonGetter(args) {
  const { activeForInKey, cacheArgsFp, calleeFn, calleeInit, closureCaptures, eff, effectiveArgs, elemAliasTag, epochKey, heapIndependentInputs, instr, isArgDeadForRec, noThisSafe, pathKey, rawPreCallHeap, recFpParts, thisValue } = args;
  // Structural canonicalization for plain Object/Array/Function/RegExp/Arguments
  // receivers & arguments (`obj.m(...)`, `f({ a, b })` at distinct allocation
  // sites): alpha-rename non-captured, non-global `objId`s to `$A0:<kind>, ...`
  // so field-granular and mutator summaries hit across distinct object shapes
  // while preserving exact ECMA-262 §7.2.15 reference aliasing (`f(x, x)` vs `f(x, y)`).
  let structCanon = undefined;
  const getStructCanon = () => {
    if (structCanon !== undefined) return structCanon;
    structCanon = null;
    if (heapIndependentInputs || elemAliasTag || !rawPreCallHeap) return null;
    const capObjIds = new Set();
    if (closureCaptures && closureCaptures.length > 0) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || cap.innerReg == null) continue;
        const cv = D.getReg(calleeInit, cap.innerReg);
        if (!cv) continue;
        for (const vv of D.disjunctVariants(cv)) {
          if (vv && vv.kind === D.V.OBJECT && vv.objId) capObjIds.add(vv.objId);
        }
      }
    }
    const oidToCanon = new Map();
    const canonOids = [];
    const canonCells = [];
    const tryAddOid = (oid) => {
      if (typeof oid !== 'string' || oidToCanon.has(oid) || capObjIds.has(oid)) return;
      if (oid.startsWith('builtin:') || oid.startsWith('dom:') || oid.startsWith('env:')) return;
      const c = D.overlayGetRaw(rawPreCallHeap, oid);
      if (!c || (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array' &&
                 c.kind !== 'Function' && c.kind !== 'RegExp' && c.kind !== 'Arguments')) return;
      if (c.getters || c.setters || D.cellMeta(c, 'hasAccessor')) return;
      oidToCanon.set(oid, '$A' + canonOids.length);
      canonOids.push(oid);
      canonCells.push(c);
    };
    const scanArg = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      if (v.kind === D.V.OBJECT && v.objId) tryAddOid(v.objId);
    };
    const includeThis = !noThisSafe || !!(eff && eff.usesThis);
    if (includeThis && thisValue) scanArg(thisValue);
    if (effectiveArgs) {
      for (let ai = 0; ai < effectiveArgs.length; ai++) {
        if (isArgDeadForRec(ai)) continue;
        scanArg(effectiveArgs[ai]);
      }
    }
    if (canonOids.length === 0) return null;
    let stArgsFp = includeThis ? cacheArgsFp : recFpParts.noThis;
    const isDelim = (ch) => !ch || ch === ':' || ch === ',' || ch === '|' || ch === '=' || ch === '[' || ch === ']';
    const order = canonOids.map((_, i) => i).sort((a, b) => canonOids[b].length - canonOids[a].length);
    for (let oi = 0; oi < order.length; oi++) {
      const i = order[oi];
      const oid = canonOids[i];
      const tag = '$A' + i + ':' + canonCells[i].kind;
      let out = '';
      let pos = 0;
      let hit = stArgsFp.indexOf(oid, pos);
      if (hit < 0) continue;
      while (hit >= 0) {
        const before = hit > 0 ? stArgsFp[hit - 1] : '';
        const after = hit + oid.length < stArgsFp.length ? stArgsFp[hit + oid.length] : '';
        if (isDelim(before) && isDelim(after)) {
          out += stArgsFp.slice(pos, hit) + tag;
          pos = hit + oid.length;
        } else {
          out += stArgsFp.slice(pos, hit + oid.length);
          pos = hit + oid.length;
        }
        hit = stArgsFp.indexOf(oid, pos);
      }
      stArgsFp = out + stArgsFp.slice(pos);
    }
    const structKey = 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=' + pathKey + epochKey;
    const structAnyPKey = 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=*' + epochKey;
    const csPart = '|cs=' + (instr && instr._id != null ? instr._id : '');
    const structSiteKeyNoFk = structKey + csPart;
    const structSiteKey = activeForInKey ? (structSiteKeyNoFk + '|fk=' + activeForInKey) : structSiteKeyNoFk;
    const structAnyPSiteKeyNoFk = structAnyPKey + csPart;
    const structAnyPSiteKey = activeForInKey ? (structAnyPSiteKeyNoFk + '|fk=' + activeForInKey) : structAnyPSiteKeyNoFk;
    structCanon = {
      oidToCanon,
      canonOids,
      canonCells,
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
    return {
      symToIdx,
      idxToSym,
      symSet: new Set(symToIdx.keys()),
      pureKey: alphaPureFp ? ('ab=' + calleeFn.id + '|a=' + alphaPureFp + '|p=' + pathKey + epKeyStr) : null,
      pureAnyPKey: alphaPureFp ? ('ab=' + calleeFn.id + '|a=' + alphaPureFp + '|p=*' + epKeyStr) : null,
      fpBaseKey: aFpBase,
      fpSiteKey: aFpBase + siteSfx,
      fpSiteKeyNoFk: aFpBase + siteSfxNoFk,
      fpAnyPBaseKey: aFpAnyP,
      fpAnyPSiteKey: aFpAnyP + siteSfx,
      fpAnyPSiteKeyNoFk: aFpAnyP + siteSfxNoFk,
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
