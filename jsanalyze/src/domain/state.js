// domain/state.js — Abstract State construction, register/heap/throw/epoch
// mutators, path-condition SMT algebra, and state-level join/widen/leq.
//
// Pure functions; strictly iterative; zero catch clauses; zero cycles.

'use strict';

const {
  hashOverlayKey,
  trieGetDiffPairHashed,
  trieSize,
  trieForEachLeftDiff,
  overlayEmpty,
  overlayFreeze,
  overlayChild,
  flushMutableOverlayInPlace,
  overlayToTrie,
  overlayGetRaw,
  overlayWithReadLog,
  overlayWithoutReadLog,
  overlaySet,
  overlayMergeMap,
  overlayForEach,
  noteAuxMetaRead,
  AUX_META_IS_SUMMARY,
  AUX_META_LENGTH_SHRUNK,
} = require('./hamt.js');
const { V, unionAssumptionIdArrays } = require('./product.js');
const { CELL_VALUE_MAPS, cellMeta, cellProtos, joinObject, objectCellLeq } = require('./heap.js');
const SMT = require('../smt.js');
const { bottom, valueFingerprint } = require('./value-core.js');
const { leq } = require('./value-order.js');
const { join, widen } = require('./value.js');
const {
  dropOpaqueDynIdxMap,
  invalidateDynIdxForHeap,
  invalidateDynIdxForReg,
  joinDynIdx,
  dynIdxLeq,
} = require('./dyn-idx.js');
const {
  invalidateDenseRelForHeap,
  invalidateDenseRelForReg,
  setDensePrefixInRel,
  setDenseIncInRel,
  setDenseLenRegInRel,
  setDenseTailInRel,
  setDenseElemInRel,
  refineDenseRelElemVal,
  aliasDenseRelRegInRel,
  aliasDenseRelPhisInRel,
  joinDenseRel,
  denseRelLeq,
} = require('./dense-rel.js');

const EMPTY_EFFECTS = Object.freeze([]);
const EMPTY_ASSUMPTION_IDS = Object.freeze([]);
const EMPTY_CALL_STACK = Object.freeze([]);
const EMPTY_THROWS = Object.freeze({
  pending: null,
  definite: false,
  may: false,
});
const { MAX_EPOCH_SET } = require('../bounds.js');
const EPOCH_TOP = '*';
const GATHER_OPTS = Object.freeze({ preferSymbolic: true });

// Monomorphic 13-field State class: gives V8 a single hidden class across
// mutable (`_frozen: false`), frozen (`_frozen: true`), and worklist-tagged
// (`_fromBlock`) states, eliminating C++ Object.freeze calls on hot state updates.
class State {
  constructor(
    regs,
    heap,
    path,
    effects,
    assumptionIds,
    callStack,
    throwsObj,
    mutationEpoch,
    dynIdx,
    denseRel,
    hasRefProps,
    frozen,
    fromBlock
  ) {
    this.regs = regs;
    this.heap = heap;
    this.path = path;
    this.effects = effects;
    this.assumptionIds = assumptionIds;
    this.callStack = callStack;
    this.throws = throwsObj;
    this.mutationEpoch = mutationEpoch;
    this.dynIdx = dynIdx;
    this.denseRel = denseRel;
    this._hasRefProps = hasRefProps;
    this._frozen = frozen;
    this._fromBlock = fromBlock;
  }
}

function withDenseRelValue(state, nextDr) {
  if ((state.denseRel || null) === (nextDr || null)) return state;
  if (!state._frozen) {
    state.denseRel = nextDr || null;
    return state;
  }
  return deriveState(state, { denseRel: nextDr || null });
}

function setDensePrefix(state, objId, reg) {
  if (!state || !objId || !reg) return state;
  return withDenseRelValue(state, setDensePrefixInRel(state.denseRel || null, objId, reg));
}

function setDenseInc(state, baseReg, incReg) {
  if (!state || !baseReg || !incReg) return state;
  return withDenseRelValue(state, setDenseIncInRel(state.denseRel || null, baseReg, incReg));
}

function setDenseLenReg(state, reg, objId, delta) {
  if (!state || !reg || !objId) return state;
  return withDenseRelValue(state, setDenseLenRegInRel(state.denseRel || null, reg, objId, delta));
}

function setDenseTail(state, tailKey, val, watchIds, watchRegs) {
  if (!state || !tailKey || !val) return state;
  return withDenseRelValue(state, setDenseTailInRel(state.denseRel || null, tailKey, val, watchIds, watchRegs));
}

function setDenseElem(state, elemKey, val, elemRegs, watchIds, isPrev) {
  if (!state || !elemKey || !val) return state;
  return withDenseRelValue(state, setDenseElemInRel(state.denseRel || null, elemKey, val, elemRegs, watchIds, isPrev));
}

function aliasDenseRelReg(state, srcReg, dstReg, preDr) {
  if (!state || !srcReg || !dstReg || srcReg === dstReg) return state;
  return withDenseRelValue(state, aliasDenseRelRegInRel(state.denseRel || null, srcReg, dstReg, preDr));
}

function aliasDenseRelPhis(state, preDr, pairs) {
  if (!state || !preDr || !pairs || pairs.length === 0) return state;
  return withDenseRelValue(state, aliasDenseRelPhisInRel(state.denseRel || null, preDr, pairs));
}

function dropOpaqueDynIdx(state, keepKey) {
  const di = state ? state.dynIdx : null;
  if (!di) return state;
  const finalDi = dropOpaqueDynIdxMap(di, keepKey);
  if (finalDi === di) return state;
  if (!state._frozen) {
    state.dynIdx = finalDi;
    return state;
  }
  return deriveState(state, { dynIdx: finalDi });
}

function setDynIdx(state, dynKey, entry) {
  if (!state || !dynKey || !entry) return state;
  const prev = state.dynIdx;
  const nextMap = Object.create(null);
  if (prev) {
    for (const k in prev) nextMap[k] = prev[k];
  }
  let normSameVal = null;
  if (Array.isArray(entry.sameValRegs) && entry.sameValRegs.length > 0) {
    const uniq = [];
    for (let i = 0; i < entry.sameValRegs.length; i++) {
      const r = entry.sameValRegs[i];
      if (r != null && uniq.indexOf(r) === -1) uniq.push(r);
    }
    if (uniq.length > 0) normSameVal = Object.freeze(uniq);
  }
  const built = {
    val: entry.specialOnly ? null : entry.val,
    objIds: Object.freeze(entry.objIds ? entry.objIds.slice() : []),
    coveredObjIds: Object.freeze(entry.specialOnly ? [] : (entry.coveredObjIds ? entry.coveredObjIds.slice() : [])),
    partial: entry.specialOnly ? true : !!entry.partial,
    regs: Object.freeze(entry.regs ? entry.regs.slice() : []),
    cells: Object.freeze(entry.cells ? entry.cells.slice() : []),
    aliasReg: entry.specialOnly ? null : (entry.aliasReg || null),
    sameValRegs: normSameVal,
  };
  if (entry.specialOnly) {
    built.specialOnly = true;
    built.protoStable = !!entry.protoStable;
    built.ctorStable = !!entry.ctorStable;
    if (Array.isArray(entry.stableProps) && entry.stableProps.length > 0) {
      built.stableProps = Object.isFrozen(entry.stableProps) ? entry.stableProps : Object.freeze(entry.stableProps.slice());
    }
  }
  nextMap[dynKey] = Object.freeze(built);
  const frozenMap = Object.freeze(nextMap);
  if (!state._frozen) {
    state.dynIdx = frozenMap;
    return state;
  }
  return new State(
    state.regs,
    state.heap,
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    frozenMap,
    state.denseRel || null,
    !!state._hasRefProps,
    true,
    undefined
  );
}

function addDynIdxSameValReg(state, dynKey, reg) {
  if (!state || !state.dynIdx || !dynKey || reg == null) return state;
  const e = state.dynIdx[dynKey];
  if (!e || (e.partial && !e.specialOnly)) return state;
  if ((!e.partial && e.aliasReg === reg) || (e.sameValRegs && e.sameValRegs.indexOf(reg) !== -1)) return state;
  const nextSame = e.sameValRegs ? e.sameValRegs.concat([reg]) : [reg];
  return setDynIdx(state, dynKey, Object.assign({}, e, { sameValRegs: nextSame }));
}

function propagateDynIdxSameVal(state, fromReg, toReg) {
  if (!state || !state.dynIdx || fromReg == null || toReg == null || fromReg === toReg) return state;
  let cur = state;
  const di = cur.dynIdx;
  for (const k in di) {
    const e = di[k];
    if (!e || (e.partial && !e.specialOnly)) continue;
    const matches = (!e.partial && e.aliasReg === fromReg) || (e.sameValRegs && e.sameValRegs.indexOf(fromReg) !== -1);
    if (!matches) continue;
    if ((!e.partial && e.aliasReg === toReg) || (e.sameValRegs && e.sameValRegs.indexOf(toReg) !== -1)) continue;
    const nextSame = e.sameValRegs ? e.sameValRegs.concat([toReg]) : [toReg];
    cur = setDynIdx(cur, k, Object.assign({}, e, { sameValRegs: nextSame }));
  }
  return cur;
}

// --- State construction & updates -----------------------------------------

function createState() {
  return new State(
    overlayEmpty(),
    overlayEmpty(),
    null,
    EMPTY_EFFECTS,
    EMPTY_ASSUMPTION_IDS,
    EMPTY_CALL_STACK,
    EMPTY_THROWS,
    null,
    null,
    null,
    false,
    true,
    undefined
  );
}

function withHeap(state, newHeap) {
  const nextHeap = overlayFreeze(newHeap);
  return new State(
    overlayFreeze(state.regs),
    nextHeap,
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    invalidateDynIdxForHeap(state.dynIdx, state.heap, nextHeap),
    invalidateDenseRelForHeap(state.denseRel, state.heap, nextHeap),
    !!state._hasRefProps,
    true,
    undefined
  );
}

function withPath(state, newPath) {
  const np = newPath || null;
  if (state._frozen && (state.path || null) === np) return state;
  return new State(
    overlayFreeze(state.regs),
    overlayFreeze(state.heap),
    np,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    state.dynIdx || null,
    state.denseRel || null,
    !!state._hasRefProps,
    true,
    undefined
  );
}

function pushCallStack(state, frame) {
  const next = state.callStack.concat([Object.freeze(frame)]);
  return new State(
    overlayFreeze(state.regs),
    overlayFreeze(state.heap),
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    Object.freeze(next),
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    state.dynIdx || null,
    state.denseRel || null,
    !!state._hasRefProps,
    true,
    undefined
  );
}

// Strictly finite 1-hop own-field type/site/closure discriminants for plain
// non-widened object arguments (`slot.field:kindTag`). Finite universe
// (`<= |params| * |staticFieldNames| * (8 + |Functions| + |AllocSites| + |TypeDB|)`)
// ensures Pigeonhole termination while distinguishing polymorphic tagged records
// allocated at a shared factory site (e.g. VNode/AST `type: Object` vs `type: String`).
const _frameFieldTagsMemo = new WeakMap();

function baseObjSiteForFieldTag(oid) {
  if (typeof oid !== 'string') return null;
  if (oid.startsWith('builtin:')) return oid;
  const m = /^O:[^:]+:(i\d+|u\d+)/.exec(oid);
  return m ? m[1] : null;
}

function finiteFieldKindTag(fv) {
  if (!fv || fv.kind === V.BOTTOM) return null;
  if (fv.kind === V.CONCRETE) {
    if (fv.value === null) return 'null';
    if (fv.value === undefined) return 'undefined';
    const t = typeof fv.value;
    if (t === 'boolean') return fv.value ? 'boolean:true' : 'boolean:false';
    if (t === 'number' || t === 'string' || t === 'bigint' || t === 'symbol') return t;
    return null;
  }
  if (fv.kind === V.ONE_OF) {
    if (fv.typeName === 'string' || fv.typeName === 'number' || fv.typeName === 'boolean') {
      return fv.typeName;
    }
    return null;
  }
  if (fv.kind === V.INTERVAL) return 'number';
  if (fv.kind === V.STR_PATTERN) return 'string';
  if (fv.kind === V.CLOSURE) return fv.functionId ? ('closure:' + fv.functionId) : 'closure';
  if (fv.kind === V.BOUND_METHOD) return 'bound';
  if (fv.kind === V.OBJECT) {
    const bs = baseObjSiteForFieldTag(fv.objId);
    return bs ? ('site:' + bs) : null;
  }
  if (fv.kind === V.OPAQUE) {
    if (fv.typeName === 'String') return 'string';
    if (fv.typeName === 'Number') return 'number';
    if (fv.typeName === 'Boolean') return 'boolean';
    if (fv.typeName === 'Symbol') return 'symbol';
    return 'opaque:' + (fv.typeName || '');
  }
  if (fv.kind === V.DISJUNCT && Array.isArray(fv.variants)) {
    let common = null;
    for (let i = 0; i < fv.variants.length; i++) {
      const vv = fv.variants[i];
      if (!vv || vv.kind === V.BOTTOM) continue;
      const t = finiteFieldKindTag(vv);
      if (t === null) return null;
      if (common === null) common = t;
      else if (common !== t) return null;
    }
    return common;
  }
  return null;
}

function collectSlotFieldTags(v, slotIdx, heap, out, objIdFilter) {
  if (!v || v.kind === V.BOTTOM || !heap) return;
  const vs = (v.kind === V.DISJUNCT && Array.isArray(v.variants)) ? v.variants : [v];
  for (let vi = 0; vi < vs.length; vi++) {
    const vv = vs[vi];
    if (!vv || vv.kind !== V.OBJECT || !vv.objId) continue;
    const c = overlayGetRaw(heap, vv.objId);
    if (!c) continue;
    if (c.kind === 'Array') {
      let isWidenedArr = !!(
        cellMeta(c, 'widened') || cellMeta(c, 'computedWrite') ||
        cellMeta(c, 'any') || cellMeta(c, 'opaqueSource') ||
        (c.maybeAbsentFields && c.maybeAbsentFields.size > 0)
      );
      if (!isWidenedArr) {
        noteAuxMetaRead(heap, vv.objId, AUX_META_LENGTH_SHRUNK);
        if (cellMeta(c, 'lengthShrunk')) {
          isWidenedArr = true;
        } else {
          noteAuxMetaRead(heap, vv.objId, AUX_META_IS_SUMMARY);
          if (c.isSummary) isWidenedArr = true;
        }
      }
      if (isWidenedArr) {
        out.add(slotIdx + '.@wArr');
      } else {
        const lenV = c.fields && c.fields.length;
        const isNonEmptyArr = !!(lenV && (
          (lenV.kind === V.CONCRETE && typeof lenV.value === 'number' && lenV.value > 0) ||
          (lenV.kind === V.INTERVAL && lenV.lo >= 1)
        ));
        if (isNonEmptyArr) out.add(slotIdx + '.@neArr');
      }
      continue;
    }
    if (objIdFilter && !objIdFilter(vv.objId)) continue;
    if ((c.kind !== 'Object' && c.kind !== 'object') || !c.fields ||
        cellMeta(c, 'widened') || cellMeta(c, 'computedWrite') ||
        cellMeta(c, 'any') || cellMeta(c, 'opaqueSource')) {
      continue;
    }
    noteAuxMetaRead(heap, vv.objId, AUX_META_IS_SUMMARY);
    if (c.isSummary) continue;
    for (const fk in c.fields) {
      if (/^\d+$/.test(fk)) continue;
      const tag = finiteFieldKindTag(c.fields[fk]);
      if (tag !== null) out.add(slotIdx + '.' + fk + ':' + tag);
    }
  }
}

function extractFrameFieldTags(frame, heap, objIdFilter) {
  if (!objIdFilter && frame.argFieldTags) return frame.argFieldTags;
  if (!objIdFilter) {
    const cached = _frameFieldTagsMemo.get(frame);
    if (cached !== undefined) return cached;
  }
  const h = heap || frame.rootHeap;
  if (!h) {
    if (!objIdFilter) _frameFieldTagsMemo.set(frame, null);
    return null;
  }
  const out = new Set();
  if (frame.usesThis && frame.thisVal) {
    collectSlotFieldTags(frame.thisVal, -1, h, out, objIdFilter);
  }
  if (Array.isArray(frame.argVals)) {
    for (let ai = 0; ai < frame.argVals.length; ai++) {
      collectSlotFieldTags(frame.argVals[ai], ai, h, out, objIdFilter);
    }
  }
  const res = out.size > 0 ? out : null;
  if (!objIdFilter) _frameFieldTagsMemo.set(frame, res);
  return res;
}

const _frameStructFpsCache = new WeakMap();

// WeakMap-cached formula-free structural fingerprints `{ full, noCaps }` of a
// recursion frame (`sf.recFp` and `sf.recParamsFp` with SMT formula symbols
// erased). Used for sound demand-driven ancestor frame signatures in `passCache`
// so unconstrained JSON child symbol names do not defeat cache reuse unless
// `callStackContains` actually depended on exact formula-level `recFp` equality.
function frameStructFps(sf) {
  if (!sf) return { full: '', noCaps: '' };
  const cached = _frameStructFpsCache.get(sf);
  if (cached) return cached;
  const rawFull = sf.recFp || sf.argsFp || '';
  const rawNoCaps = sf.recParamsFp || '';
  if (!sf._structFpInputs ||
      (rawFull.indexOf(':F[') < 0 && rawFull.indexOf(':WF[') < 0 && rawFull.indexOf('#H:') < 0 &&
       rawNoCaps.indexOf(':F[') < 0 && rawNoCaps.indexOf(':WF[') < 0 && rawNoCaps.indexOf('#H:') < 0)) {
    const res = { full: rawFull, noCaps: rawNoCaps };
    _frameStructFpsCache.set(sf, res);
    return res;
  }
  const { paramVals, extraArgs, capVals, thisVal } = sf._structFpInputs;
  let base = '';
  if (paramVals) {
    const p = ['p='];
    for (let i = 0; i < paramVals.length; i++) {
      const pv = paramVals[i];
      p.push(pv === false ? '*' : valueFingerprint(pv, true, true), ',');
    }
    base = p.join('');
  }
  if (extraArgs && extraArgs.length > 0) {
    const ea = ['|ea='];
    for (let i = 0; i < extraArgs.length; i++) {
      ea.push(valueFingerprint(extraArgs[i], true, true), ',');
    }
    base += ea.join('');
  }
  let caps = '';
  if (capVals && capVals.length > 0) {
    const cp = ['|c='];
    for (let i = 0; i < capVals.length; i++) {
      cp.push(valueFingerprint(capVals[i], true, true), ',');
    }
    caps = cp.join('');
  }
  const thisPart = thisVal ? ('|t=' + valueFingerprint(thisVal, true, true)) : '';
  const res = { full: base + caps + thisPart, noCaps: base + thisPart };
  _frameStructFpsCache.set(sf, res);
  return res;
}

const _rootFrameReachMemo = new WeakMap();

const _rootFrameCellRefsMemo = new WeakMap();

function getRootFrameCellDirectRefs(cell) {
  const hit = _rootFrameCellRefsMemo.get(cell);
  if (hit !== undefined) return hit;
  let refs = null;
  let refSet = null;
  const pushRef = (id) => {
    if (typeof id !== 'string') return;
    if (!refs) { refs = [id]; return; }
    if (!refSet) {
      if (refs.indexOf(id) !== -1) return;
      if (refs.length >= 8) {
        refSet = new Set(refs);
        refSet.add(id);
      }
      refs.push(id);
      return;
    }
    if (!refSet.has(id)) {
      refSet.add(id);
      refs.push(id);
    }
  };
  const ps = cellProtos(cell);
  for (let pi = 0; pi < ps.length; pi++) pushRef(ps[pi]);
  let valSeen = null;
  const scanVal = (root) => {
    if (!root || typeof root !== 'object') return;
    const rk = root.kind;
    if (rk !== V.OBJECT && rk !== V.KEY_LIST && rk !== V.CLOSURE && rk !== V.DISJUNCT &&
        !root.resolutionValue && !root.rejectionValue && !root.boundCall) {
      return;
    }
    if (!valSeen) valSeen = new Set();
    if (valSeen.has(root)) return;
    const stk = [root];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || typeof cur !== 'object' || valSeen.has(cur)) continue;
      valSeen.add(cur);
      const ck = cur.kind;
      if (ck === V.BOTTOM) continue;
      if ((ck === V.OBJECT || ck === V.KEY_LIST) && cur.objId) {
        pushRef(cur.objId);
      } else if (ck === V.CLOSURE) {
        if (cur.fnCell) pushRef(cur.fnCell);
        if (Array.isArray(cur.captures)) {
          for (let ci = 0; ci < cur.captures.length; ci++) {
            const cap = cur.captures[ci];
            if (!cap) continue;
            if (cap.envCellId) pushRef(cap.envCellId);
            if (cap.value) stk.push(cap.value);
          }
        }
      } else if (ck === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let vi = 0; vi < cur.variants.length; vi++) stk.push(cur.variants[vi]);
      }
      if (cur.resolutionValue) stk.push(cur.resolutionValue);
      if (cur.rejectionValue) stk.push(cur.rejectionValue);
      if (cur.boundCall) {
        if (cur.boundCall.target) stk.push(cur.boundCall.target);
        if (cur.boundCall.thisArg) stk.push(cur.boundCall.thisArg);
        if (cur.boundCall.boundThis) stk.push(cur.boundCall.boundThis);
        const ba = cur.boundCall.boundArgs || cur.boundCall.args;
        if (Array.isArray(ba)) {
          for (let bi = 0; bi < ba.length; bi++) stk.push(ba[bi]);
        }
      }
    }
  };
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const cm = cell[CELL_VALUE_MAPS[mi]];
    if (!cm) continue;
    for (const fk in cm) scanVal(cm[fk]);
  }
  const out = refs ? Object.freeze(refs) : null;
  if (Object.isFrozen(cell)) _rootFrameCellRefsMemo.set(cell, out);
  return out;
}

function getRootFrameReachable(rootFrame) {
  if (!rootFrame || !rootFrame.rootHeap) return null;
  const cached = _rootFrameReachMemo.get(rootFrame);
  if (cached !== undefined) return cached;
  const heap = rootFrame.rootHeap;
  const reach = new Set();
  const work = [];
  const valSeen = new Set();
  const scanVal = (root) => {
    if (!root || typeof root !== 'object') return;
    if (valSeen.has(root)) return;
    const stk = [root];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || typeof cur !== 'object' || valSeen.has(cur)) continue;
      valSeen.add(cur);
      const ck = cur.kind;
      if (ck === V.BOTTOM) continue;
      if ((ck === V.OBJECT || ck === V.KEY_LIST) && cur.objId) {
        if (!reach.has(cur.objId)) {
          reach.add(cur.objId);
          work.push(cur.objId);
        }
      } else if (ck === V.CLOSURE) {
        if (cur.fnCell && !reach.has(cur.fnCell)) {
          reach.add(cur.fnCell);
          work.push(cur.fnCell);
        }
        if (Array.isArray(cur.captures)) {
          for (let ci = 0; ci < cur.captures.length; ci++) {
            const cap = cur.captures[ci];
            if (!cap) continue;
            if (cap.envCellId && !reach.has(cap.envCellId)) {
              reach.add(cap.envCellId);
              work.push(cap.envCellId);
            }
            if (cap.value) stk.push(cap.value);
          }
        }
      } else if (ck === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let vi = 0; vi < cur.variants.length; vi++) stk.push(cur.variants[vi]);
      }
      if (cur.resolutionValue) stk.push(cur.resolutionValue);
      if (cur.rejectionValue) stk.push(cur.rejectionValue);
      if (cur.boundCall) {
        if (cur.boundCall.target) stk.push(cur.boundCall.target);
        if (cur.boundCall.thisArg) stk.push(cur.boundCall.thisArg);
        if (cur.boundCall.boundThis) stk.push(cur.boundCall.boundThis);
        const ba = cur.boundCall.boundArgs || cur.boundCall.args;
        if (Array.isArray(ba)) {
          for (let bi = 0; bi < ba.length; bi++) stk.push(ba[bi]);
        }
      }
    }
  };
  if (rootFrame.usesThis && rootFrame.thisVal) scanVal(rootFrame.thisVal);
  if (Array.isArray(rootFrame.argVals)) {
    for (let ai = 0; ai < rootFrame.argVals.length; ai++) scanVal(rootFrame.argVals[ai]);
  }
  if (Array.isArray(rootFrame.capVals)) {
    for (let ci = 0; ci < rootFrame.capVals.length; ci++) scanVal(rootFrame.capVals[ci]);
  }
  while (work.length > 0) {
    const oid = work.pop();
    const cell = overlayGetRaw(heap, oid);
    if (!cell || cell.kind === 'Arguments') continue;
    const refs = getRootFrameCellDirectRefs(cell);
    if (!refs) continue;
    for (let ri = 0; ri < refs.length; ri++) {
      const refId = refs[ri];
      if (!reach.has(refId)) {
        reach.add(refId);
        work.push(refId);
      }
    }
  }
  _rootFrameReachMemo.set(rootFrame, reach);
  return reach;
}

// D7 recursion guard: true iff any frame on the call stack cycles on
// `(funcId, recFp/argsFp)`, widened recursive params, opaque call-site, or
// heap-graph allocation-site cycle.
function callStackContains(state, frame, outFlags) {
  if (!state.callStack || state.callStack.length === 0) return false;
  const fRec = frame.recFp || frame.argsFp;
  let seenSameFn = false;
  let seenRecursiveSameFn = false;
  let ancestorHasOpaqueArg = false;
  let ancestorHadZeroObjIds = false;
  let ancestorHadCallableArg = false;
  let ancestorHadNonCallableArg = false;
  let ancestorHasUnboundedContainer = false;
  let sameRecFp = false;
  let widenedParamsMatch = false;
  let callSiteMatch = false;
  let ancestorObjIds = null;
  let ancestorObjSites = null;
  let ancestorNonEmptyObjSites = null;
  let ancestorIntrinsicIds = null;
  let ancestorPrimSlots = null;
  let ancestorArrSlots = null;
  let ancestorScalars = null;
  let ancestorCapFnIds = null;
  let ancestorArgFnIds = null;
  let ancestorFieldTags = null;
  let rootHeap = null;
  let rootFrame = null;
  let sameFnAncestors = null;
  for (let idx = 0; idx < state.callStack.length; idx++) {
    const f = state.callStack[idx];
    if (f.funcId !== frame.funcId) continue;
    if (frame.isConstruct && !f.isConstruct) continue;
    if (!seenSameFn && f.rootHeap) {
      rootHeap = f.rootHeap;
      rootFrame = f;
    }
    seenSameFn = true;
    if (!sameFnAncestors) sameFnAncestors = [f];
    else sameFnAncestors.push(f);
    if (f.isRecursive) seenRecursiveSameFn = true;
    if (f.hasOpaqueArg) ancestorHasOpaqueArg = true;
    if (!f.argObjIds || f.argObjIds.size === 0) ancestorHadZeroObjIds = true;
    if (f.argHasCallable) ancestorHadCallableArg = true;
    else ancestorHadNonCallableArg = true;
    if (f.argObjIds && f.argObjIds.size > 0 && f.nonEmptyArgObjSites && f.nonEmptyArgObjSites.size === 0) {
      ancestorHasUnboundedContainer = true;
    }
    if ((f.recFp || f.argsFp) === fRec) sameRecFp = true;
    if (frame.widenedRec && f.widenedRec &&
        frame.recParamsFp != null && f.recParamsFp === frame.recParamsFp) {
      widenedParamsMatch = true;
    }
    if (frame.callSiteId != null && f.callSiteId === frame.callSiteId &&
        frame.hasOpaqueArg && f.hasOpaqueArg &&
        frame.concreteArgsKey === f.concreteArgsKey) {
      callSiteMatch = true;
    }
    if (f.argObjIds) {
      if (!ancestorObjIds) ancestorObjIds = new Set();
      for (const id of f.argObjIds) ancestorObjIds.add(id);
    }
    if (f.argObjSites) {
      if (!ancestorObjSites) ancestorObjSites = new Set();
      for (const s of f.argObjSites) ancestorObjSites.add(s);
    }
    if (f.nonEmptyArgObjSites) {
      if (!ancestorNonEmptyObjSites) ancestorNonEmptyObjSites = new Set();
      for (const s of f.nonEmptyArgObjSites) ancestorNonEmptyObjSites.add(s);
    }
    if (f.argIntrinsicIds) {
      if (!ancestorIntrinsicIds) ancestorIntrinsicIds = new Set();
      for (const id of f.argIntrinsicIds) ancestorIntrinsicIds.add(id);
    }
    if (Array.isArray(f.argPrimArrRoles)) {
      for (let ri = 0; ri < f.argPrimArrRoles.length; ri++) {
        if (f.argPrimArrRoles[ri] === 1 || f.argPrimArrRoles[ri] === 3) {
          if (!ancestorPrimSlots) ancestorPrimSlots = new Set();
          ancestorPrimSlots.add(ri);
        } else if (f.argPrimArrRoles[ri] === 2) {
          if (!ancestorArrSlots) ancestorArrSlots = new Set();
          ancestorArrSlots.add(ri);
        }
      }
    }
    if (f.argScalars) {
      if (!ancestorScalars) ancestorScalars = new Set();
      for (const s of f.argScalars) ancestorScalars.add(s);
    }
    if (f.capFnIds) {
      if (!ancestorCapFnIds) ancestorCapFnIds = new Set();
      for (const id of f.capFnIds) ancestorCapFnIds.add(id);
    }
    if (f.argFnIds) {
      if (!ancestorArgFnIds) ancestorArgFnIds = new Set();
      for (const id of f.argFnIds) ancestorArgFnIds.add(id);
    }
  }
  let hasFreshFieldTag = false;
  let freshFieldTag = null;
  if (seenSameFn && !sameRecFp && !widenedParamsMatch &&
      frame.argObjIds && frame.argObjIds.size > 0 && sameFnAncestors) {
    let fieldTagObjFilter = null;
    let strictNewObjTags = false;
    let rootReachTags = null;
    if ((seenRecursiveSameFn || (frame.hasOpaqueArg && ancestorHasOpaqueArg)) && rootHeap) {
      rootReachTags = rootFrame ? getRootFrameReachable(rootFrame) : null;
      if (outFlags) outFlags.usedRootHeap = true;
      strictNewObjTags = true;
      fieldTagObjFilter = (oid) => {
        if (overlayGetRaw(rootHeap, oid) && (!rootReachTags || rootReachTags.has(oid))) return true;
        if (ancestorObjSites) {
          const bs = baseObjSiteForFieldTag(oid);
          if (bs && ancestorObjSites.has(bs)) return true;
        }
        if (outFlags) {
          const c = overlayGetRaw(state.heap, oid);
          if (c && !c.isSummary && (c.kind === 'Object' || c.kind === 'object') && c.fields &&
              !cellMeta(c, 'widened') && !cellMeta(c, 'computedWrite') &&
              !cellMeta(c, 'any') && !cellMeta(c, 'opaqueSource')) {
            outFlags.usedNonMonotoneFieldTag = true;
          }
        }
        return false;
      };
    }
    const frameFieldTags = extractFrameFieldTags(frame, state.heap, fieldTagObjFilter);
    if (frameFieldTags && frameFieldTags.size > 0) {
      let anyAncRootHeap = false;
      for (let ai = 0; ai < sameFnAncestors.length; ai++) {
        if (sameFnAncestors[ai].rootHeap || sameFnAncestors[ai].argFieldTags) anyAncRootHeap = true;
        const fTags = extractFrameFieldTags(sameFnAncestors[ai], sameFnAncestors[ai].rootHeap);
        if (fTags) {
          if (!ancestorFieldTags) ancestorFieldTags = new Set();
          for (const t of fTags) ancestorFieldTags.add(t);
        }
      }
      if (ancestorFieldTags) {
        if (outFlags && anyAncRootHeap) outFlags.usedRootHeap = true;
        let rootOnlyTags = null;
        let ancFieldPrefixes = null;
        if (strictNewObjTags) {
          rootOnlyTags = extractFrameFieldTags(
            frame,
            state.heap,
            (oid) => !!(overlayGetRaw(rootHeap, oid) && (!rootReachTags || rootReachTags.has(oid)))
          );
          ancFieldPrefixes = new Set();
          for (const at of ancestorFieldTags) {
            const ci = at.indexOf(':');
            if (ci > 0) ancFieldPrefixes.add(at.slice(0, ci + 1));
          }
        }
        for (const t of frameFieldTags) {
          if (ancestorFieldTags.has(t)) continue;
          if (t.endsWith('.@neArr')) continue;
          if (t.endsWith('.@wArr')) {
            if (outFlags) outFlags.usedNonMonotoneFieldTag = true;
            const slotPrefix = t.slice(0, t.length - 6);
            if (!ancestorFieldTags.has(slotPrefix + '.@neArr')) continue;
            hasFreshFieldTag = true;
            freshFieldTag = t;
            break;
          }
          const firstColon = t.indexOf(':');
          if (firstColon > 0) {
            const prefix = t.slice(0, firstColon + 1);
            const tagKind = t.slice(firstColon + 1);
            if (ancestorFieldTags.has(prefix + 'opaque:')) continue;
            if ((tagKind === 'boolean:true' || tagKind === 'boolean:false') &&
                ancestorFieldTags.has(prefix + 'boolean')) {
              continue;
            }
            if (strictNewObjTags && !(rootOnlyTags && rootOnlyTags.has(t)) &&
                !(ancFieldPrefixes && ancFieldPrefixes.has(prefix))) {
              if (outFlags) outFlags.usedNonMonotoneFieldTag = true;
              continue;
            }
          }
          hasFreshFieldTag = true;
          freshFieldTag = t;
          break;
        }
      }
    }
  }
  let hasFreshIntrinsic = false;
  let freshIntrinsicId = null;
  if (frame.argIntrinsicIds && frame.argIntrinsicIds.size > 0) {
    const CTOR_SUF = 'type:GlobalObjectCtor';
    for (const id of frame.argIntrinsicIds) {
      if (id.endsWith(CTOR_SUF)) {
        const protoPeer = id.slice(0, id.length - CTOR_SUF.length) + 'builtin:Object.prototype';
        if ((ancestorIntrinsicIds && ancestorIntrinsicIds.has(protoPeer)) ||
            (id === CTOR_SUF && ancestorObjSites && ancestorObjSites.has('builtin:Object.prototype'))) {
          continue;
        }
      }
      if (!ancestorIntrinsicIds || !ancestorIntrinsicIds.has(id)) {
        hasFreshIntrinsic = true;
        freshIntrinsicId = id;
        break;
      }
    }
  }
  const hasFreshCapScalar = !!frame.hasFreshCapScalar;
  const hasFreshWidenedScalar = !!frame.hasFreshWidenedScalar;
  const hasFreshThisProgress = !!frame.hasFreshThisProgress;
  let hasDecreasingArrMeasure = false;
  let decreasingArrReason = null;
  if (seenSameFn && frame.argArrMeasures && frame.argArrMeasures.size > 0 &&
      sameFnAncestors && sameFnAncestors.length > 0 &&
      !(frame.hasOpaqueArg && ancestorHasOpaqueArg)) {
    for (const [slotIdx, curM] of frame.argArrMeasures) {
      let minAncLen = Infinity;
      let minAncElem0Len = Infinity;
      let ancElem0Strs = null;
      for (let ai = 0; ai < sameFnAncestors.length; ai++) {
        const af = sameFnAncestors[ai];
        const am = af && af.argArrMeasures ? af.argArrMeasures.get(slotIdx) : null;
        if (!am) continue;
        if (typeof am.len === 'number' && am.len < minAncLen) minAncLen = am.len;
        if (am.elem0Strs && am.elem0MaxLen < minAncElem0Len) minAncElem0Len = am.elem0MaxLen;
        if (am.elem0Strs) {
          if (!ancElem0Strs) ancElem0Strs = [];
          for (let si = 0; si < am.elem0Strs.length; si++) ancElem0Strs.push(am.elem0Strs[si]);
        }
      }
      if (typeof curM.len === 'number' && minAncLen !== Infinity && curM.len < minAncLen) {
        hasDecreasingArrMeasure = true;
        decreasingArrReason = 'decreasingArrLen:' + slotIdx + ':' + curM.len + '<' + minAncLen;
        break;
      }
      if (curM.elem0Strs && curM.elem0Strs.length > 0 && minAncElem0Len !== Infinity &&
          curM.elem0MaxLen < minAncElem0Len && ancElem0Strs && ancElem0Strs.length > 0) {
        let allSubstr = true;
        for (let ci = 0; ci < curM.elem0Strs.length; ci++) {
          const cs = curM.elem0Strs[ci];
          let matched = false;
          for (let ai = 0; ai < ancElem0Strs.length; ai++) {
            const as = ancElem0Strs[ai];
            if (cs.length < as.length && as.indexOf(cs) !== -1) { matched = true; break; }
          }
          if (!matched) { allSubstr = false; break; }
        }
        if (allSubstr) {
          hasDecreasingArrMeasure = true;
          decreasingArrReason = 'decreasingArrElem0:' + slotIdx;
          break;
        }
      }
    }
  }
  if (sameRecFp && !hasFreshIntrinsic && !hasFreshCapScalar && !hasFreshWidenedScalar && !hasFreshThisProgress && !hasDecreasingArrMeasure) {
    if (outFlags) outFlags.usedRecFp = true;
    return true;
  }
  let hasScalarToArrayNorm = false;
  if (seenSameFn && !seenRecursiveSameFn && ancestorPrimSlots && Array.isArray(frame.argPrimArrRoles)) {
    for (let ri = 0; ri < frame.argPrimArrRoles.length; ri++) {
      if (frame.argPrimArrRoles[ri] === 2 && ancestorPrimSlots.has(ri) &&
          (!ancestorArrSlots || !ancestorArrSlots.has(ri))) {
        hasScalarToArrayNorm = true;
        break;
      }
    }
  }
  const hasObjToNonObjDrop = !!(seenSameFn && !ancestorHadZeroObjIds &&
    ancestorObjIds && ancestorObjIds.size > 0 &&
    (!frame.argObjIds || frame.argObjIds.size === 0));
  const hasCallableToNonCallableDrop = !!(seenSameFn && !ancestorHadNonCallableArg &&
    ancestorHadCallableArg && !frame.argHasCallable);
  if (callSiteMatch && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasObjToNonObjDrop && !hasCallableToNonCallableDrop && !hasFreshCapScalar && !hasFreshWidenedScalar && !hasFreshThisProgress && !hasFreshFieldTag && !hasDecreasingArrMeasure) {
    if ((sameRecFp || widenedParamsMatch) && outFlags) outFlags.usedRecFp = true;
    return true;
  }
  let hasFreshCapFn = false;
  let freshCapFnId = null;
  if (frame.capFnIds && frame.capFnIds.size > 0) {
    for (const id of frame.capFnIds) {
      if (!ancestorCapFnIds || !ancestorCapFnIds.has(id)) {
        hasFreshCapFn = true;
        freshCapFnId = id;
        break;
      }
    }
  }
  if (widenedParamsMatch && !hasFreshCapFn && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasObjToNonObjDrop && !hasCallableToNonCallableDrop && !hasFreshCapScalar && !hasFreshWidenedScalar && !hasFreshThisProgress && !hasDecreasingArrMeasure) {
    if (outFlags) outFlags.usedRecFp = true;
    return true;
  }
  if (seenSameFn && ((frame.hasOpaqueArg && ancestorHasOpaqueArg) ||
      (ancestorHasOpaqueArg && (!frame.argObjIds || frame.argObjIds.size === 0)) ||
      (frame.argObjIds && frame.argObjIds.size > 0 && ancestorObjIds))) {
    let hasFreshObj = false;
    let freshObjId = null;
    let hasFreshPreExistingObj = false;
    let freshPreObjId = null;
    if (frame.argObjIds && frame.argObjIds.size > 0) {
      const baseObjSiteOfId = (oid) => {
        if (typeof oid !== 'string') return null;
        if (oid.startsWith('builtin:')) return oid;
        const m = /^O:[^:]+:(i\d+|u\d+)/.exec(oid);
        return m ? m[1] : null;
      };
      const cellRefersToAncestorOrOpaque = (startId, startCell) => {
        if (!startCell) return false;
        const seen = new Set([startId]);
        const work = [startCell];
        const scanVal = (fv) => {
          if (!fv || fv.kind === V.BOTTOM) return false;
          const vs = fv.kind === V.DISJUNCT && Array.isArray(fv.variants) ? fv.variants : [fv];
          for (let vi = 0; vi < vs.length; vi++) {
            const vv = vs[vi];
            if (!vv) continue;
            if (vv.kind === V.OPAQUE || vv.kind === V.TOP) return true;
            if (vv.kind === V.OBJECT && vv.objId) {
              if (ancestorObjIds && ancestorObjIds.has(vv.objId)) return true;
              if (!seen.has(vv.objId)) {
                seen.add(vv.objId);
                const nc = overlayGetRaw(rootHeap, vv.objId);
                if (nc) work.push(nc);
              }
            }
          }
          return false;
        };
        while (work.length > 0) {
          const c = work.pop();
          if (!c) continue;
          if (cellMeta(c, 'computedWrite') || cellMeta(c, 'any') || cellMeta(c, 'widened')) return true;
          if (c.kind === 'Proxy') {
            const pt = cellMeta(c, 'proxyTarget');
            if (scanVal(pt)) return true;
          }
          if (!c.fields) continue;
          for (const fk in c.fields) {
            if (scanVal(c.fields[fk])) return true;
          }
        }
        return false;
      };
      let rootReach = undefined;
      const getRootReach = () => {
        if (rootReach === undefined) {
          rootReach = rootFrame ? getRootFrameReachable(rootFrame) : null;
        }
        return rootReach;
      };
      for (const id of frame.argObjIds) {
        if (!ancestorObjIds || !ancestorObjIds.has(id)) {
          const baseSite = baseObjSiteOfId(id);
          const sameAncSiteClone = !!(baseSite && ancestorObjSites && ancestorObjSites.has(baseSite));
          if (sameAncSiteClone && rootHeap) {
            if (outFlags) { outFlags.usedRootHeap = true; outFlags.usedRootHeapFull = true; }
            const rcCheck = overlayGetRaw(rootHeap, id);
            const rr = getRootReach();
            if (!rcCheck || (rr && !rr.has(id)) || cellRefersToAncestorOrOpaque(id, rcCheck)) {
              continue;
            }
          }
          hasFreshObj = true;
          if (!freshObjId) freshObjId = id;
          if (rootHeap && !(frame.hasOpaqueArg && ancestorHasOpaqueArg) && !(frame.nonEmptyArgObjSites && frame.nonEmptyArgObjSites.size === 0)) {
            if (outFlags) { outFlags.usedRootHeap = true; outFlags.usedRootHeapFull = true; }
            const rc = overlayGetRaw(rootHeap, id);
            const rr = getRootReach();
            const rcLen = rc && rc.kind === 'Array' && rc.fields ? rc.fields.length : null;
            const rcUnboundedArr = !!(rcLen && (
              (rcLen.kind === V.CONCRETE && rcLen.value === 0) ||
              (rcLen.kind === V.INTERVAL && !Number.isFinite(rcLen.hi)) ||
              rcLen.kind === V.OPAQUE || rcLen.kind === V.TOP
            ));
            if (rc && rc.kind !== 'TypedArray' && rc.kind !== 'Arguments' &&
                (!rr || rr.has(id)) && !rcUnboundedArr && !cellMeta(rc, 'widened') &&
                !cellMeta(rc, 'computedWrite') && !cellMeta(rc, 'any') && !cellMeta(rc, 'opaqueSource') &&
                rc.fields && Object.keys(rc.fields).length > 0) {
              if (state && state.heap) noteAuxMetaRead(state.heap, id, AUX_META_IS_SUMMARY);
              if (!rc.isSummary) {
                hasFreshPreExistingObj = true;
                if (!freshPreObjId) freshPreObjId = id;
              }
            }
          }
        }
      }
      let ancestorIsSummaryPool = false;
      if (hasFreshPreExistingObj && rootHeap && ancestorObjIds) {
        for (const aid of ancestorObjIds) {
          const ac = overlayGetRaw(rootHeap, aid);
          if (ac && (cellMeta(ac, 'computedWrite') || cellMeta(ac, 'widened')) &&
              (!ac.fields || Object.keys(ac.fields).length === 0)) {
            ancestorIsSummaryPool = true;
            break;
          }
        }
      }
      const preExistingTreeStep = hasFreshPreExistingObj && !ancestorIsSummaryPool && !(frame.hasOpaqueArg && ancestorHasOpaqueArg);
      let freshSiteId = null;
      if (hasFreshObj && !preExistingTreeStep && (seenRecursiveSameFn || (frame.hasOpaqueArg && ancestorHasOpaqueArg) ||
          (ancestorHasUnboundedContainer && frame.nonEmptyArgObjSites && frame.nonEmptyArgObjSites.size === 0))) {
        // Once already inside a recursive activation of `funcId` (or re-entering
        // with opaque input alongside an opaque ancestor), only a *non-empty*
        // non-widened object argument from a genuinely new allocation site
        // represents new input structure to traverse; freshly allocated empty
        // output accumulators (`[]` / `{}` passed by mutually recursive parser
        // productions) carry no new input data and would otherwise explore all
        // K! grammar-rule permutations.
        const sites = frame.nonEmptyArgObjSites || frame.argObjSites;
        const ancSites = ancestorObjSites;
        if (sites) {
          let hasFreshSite = false;
          for (const s of sites) {
            if (!ancSites || !ancSites.has(s)) { hasFreshSite = true; freshSiteId = s; break; }
          }
          if (!hasFreshSite) hasFreshObj = false;
        }
      }
      if (hasFreshObj && outFlags && outFlags.recordReason) {
        outFlags.nonCutoffReason = preExistingTreeStep
          ? ('freshPreObj:' + freshPreObjId)
          : (freshSiteId ? ('freshSite:' + freshSiteId) : ('freshObj:' + freshObjId));
      }
    }
    if (!hasFreshObj) {
      let hasFreshScalar = false;
      let freshScalarVal = null;
      if (frame.argScalars && frame.argScalars.size > 0) {
        const isStrictProperSubstrOfAnc = (strVal) => {
          if (!ancestorScalars || ancestorScalars.size === 0) return false;
          for (const as of ancestorScalars) {
            if (as.startsWith('string:')) {
              const aStr = as.slice(7);
              if (strVal.length < aStr.length && aStr.indexOf(strVal) !== -1) return true;
            }
          }
          return false;
        };
        for (const s of frame.argScalars) {
          if (ancestorScalars && ancestorScalars.has(s)) continue;
          if (seenRecursiveSameFn && (ancestorHasOpaqueArg || frame.hasOpaqueArg || ancestorHasUnboundedContainer)) {
            if (s.startsWith('boolean:')) continue;
            if (s.startsWith('string:') && !isStrictProperSubstrOfAnc(s.slice(7))) continue;
          }
          hasFreshScalar = true;
          freshScalarVal = s;
          break;
        }
      }
      let hasFreshArgFn = false;
      let freshArgFnId = null;
      if (!hasFreshScalar && !hasFreshCapFn &&
          frame.argFnIds && frame.argFnIds.size > 0) {
        for (const id of frame.argFnIds) {
          if (!ancestorArgFnIds || !ancestorArgFnIds.has(id)) { hasFreshArgFn = true; freshArgFnId = id; break; }
        }
      }
      if (!hasFreshScalar && !hasFreshCapFn && !hasFreshArgFn && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasObjToNonObjDrop && !hasCallableToNonCallableDrop && !hasFreshCapScalar && !hasFreshWidenedScalar && !hasFreshThisProgress && !hasFreshFieldTag && !hasDecreasingArrMeasure) {
        if ((sameRecFp || widenedParamsMatch) && outFlags) outFlags.usedRecFp = true;
        return true;
      }
      if (outFlags && outFlags.recordReason) {
        outFlags.nonCutoffReason = hasFreshIntrinsic ? ('freshIntrinsic:' + freshIntrinsicId)
          : hasFreshScalar ? ('freshScalar:' + freshScalarVal)
          : hasFreshCapFn ? ('freshCapFn:' + freshCapFnId)
          : hasFreshArgFn ? ('freshArgFn:' + freshArgFnId)
          : hasFreshFieldTag ? ('freshFieldTag:' + freshFieldTag)
          : hasDecreasingArrMeasure ? decreasingArrReason
          : hasScalarToArrayNorm ? 'scalarToArrayNorm'
          : hasObjToNonObjDrop ? 'objToNonObjDrop'
          : hasCallableToNonCallableDrop ? 'callableToNonCallableDrop'
          : hasFreshThisProgress ? 'freshThisProgress'
          : hasFreshWidenedScalar ? 'freshWidenedScalar'
          : 'freshCapScalar';
      }
    }
  } else if (seenSameFn && outFlags && outFlags.recordReason) {
    outFlags.nonCutoffReason = hasFreshIntrinsic ? ('freshIntrinsic:' + freshIntrinsicId)
      : hasFreshCapScalar ? 'freshCapScalar'
      : hasFreshWidenedScalar ? 'freshWidenedScalar'
      : hasFreshThisProgress ? 'freshThisProgress'
      : hasFreshFieldTag ? ('freshFieldTag:' + freshFieldTag)
      : hasDecreasingArrMeasure ? decreasingArrReason
      : hasScalarToArrayNorm ? 'scalarToArrayNorm'
      : hasObjToNonObjDrop ? 'objToNonObjDrop'
      : hasCallableToNonCallableDrop ? 'callableToNonCallableDrop'
      : hasFreshCapFn ? ('freshCapFn:' + freshCapFnId)
      : 'distinctConcreteArgs';
  }
  if (outFlags && seenSameFn) {
    if (sameRecFp || widenedParamsMatch) {
      outFlags.usedRecFp = true;
    } else {
      const curStruct = frameStructFps(frame);
      outFlags.nonCutoffStructFull = curStruct.full;
      if (frame.widenedRec && frame.recParamsFp != null) {
        outFlags.nonCutoffStructNoCaps = curStruct.noCaps;
      }
      if (!outFlags.usedRecFp && sameFnAncestors) {
        for (let ai = 0; ai < sameFnAncestors.length; ai++) {
          const af = sameFnAncestors[ai];
          const ancStruct = frameStructFps(af);
          if (ancStruct.full === curStruct.full ||
              (frame.widenedRec && af.widenedRec && frame.recParamsFp != null &&
               ancStruct.noCaps === curStruct.noCaps)) {
            outFlags.usedRecFp = true;
            break;
          }
        }
      }
    }
  }
  return false;
}

// Produce a fresh callee state whose `regs` are empty and whose `heap`
// shares the caller's persistent HAMT root.
function createStateSharingHeap(callerState) {
  const sharedHeap = (callerState && callerState.heap)
    ? flushMutableOverlayInPlace(callerState.heap)
    : overlayEmpty();
  return new State(
    overlayEmpty(),
    sharedHeap,
    null,
    EMPTY_EFFECTS,
    EMPTY_ASSUMPTION_IDS,
    (callerState && callerState.callStack) || EMPTY_CALL_STACK,
    EMPTY_THROWS,
    null,
    null,
    null,
    false,
    true,
    undefined
  );
}

function setReg(state, register, value) {
  if (!register) return state;
  if (!state._frozen) {
    let own = state.regs.own;
    if (!own) { own = new Map(); state.regs.own = own; }
    own.set(register, value);
    if (value && value.refinedProps) state._hasRefProps = true;
    if (state.dynIdx) state.dynIdx = invalidateDynIdxForReg(state.dynIdx, register);
    if (state.denseRel) state.denseRel = invalidateDenseRelForReg(state.denseRel, register);
    return state;
  }
  const newRegs = overlaySet(state.regs, register, value);
  const nextDyn = invalidateDynIdxForReg(state.dynIdx, register);
  const nextDr = invalidateDenseRelForReg(state.denseRel, register);
  const nextHasRef = !!(state._hasRefProps || (value && value.refinedProps));
  if (newRegs === state.regs && nextDyn === (state.dynIdx || null) &&
      nextDr === (state.denseRel || null) && nextHasRef === !!state._hasRefProps) {
    return state;
  }
  return new State(
    newRegs,
    state.heap,
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    nextDyn,
    nextDr,
    nextHasRef,
    true,
    undefined
  );
}

function setRegsBatch(state, regMap, anyRefProps) {
  if (!regMap || regMap.size === 0) return state;
  if (!state._frozen) {
    let own = state.regs.own;
    if (!own) { own = new Map(); state.regs.own = own; }
    for (const [k, v] of regMap) {
      own.set(k, v);
      if (v && v.refinedProps) state._hasRefProps = true;
      if (state.dynIdx) state.dynIdx = invalidateDynIdxForReg(state.dynIdx, k);
      if (state.denseRel) state.denseRel = invalidateDenseRelForReg(state.denseRel, k);
    }
    return state;
  }
  const newRegs = overlayMergeMap(state.regs, regMap);
  let nextDyn = state.dynIdx || null;
  let nextDr = state.denseRel || null;
  let hasRef = !!(state._hasRefProps || anyRefProps);
  for (const [k, v] of regMap) {
    if (!hasRef && v && v.refinedProps) hasRef = true;
    if (nextDyn) nextDyn = invalidateDynIdxForReg(nextDyn, k);
    if (nextDr) nextDr = invalidateDenseRelForReg(nextDr, k);
  }
  if (newRegs === state.regs && nextDyn === (state.dynIdx || null) &&
      nextDr === (state.denseRel || null) && hasRef === !!state._hasRefProps) {
    return state;
  }
  return new State(
    newRegs,
    state.heap,
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    nextDyn,
    nextDr,
    hasRef,
    true,
    undefined
  );
}

// Narrow an existing register's abstract value on a branch guard (e.g.
// `e != "__proto__"`, `typeof x === "object"`). Because branch refinement adds
// a predicate about the *same* runtime value rather than reassigning the
// register, `state.dynIdx` entries referencing `register` remain sound.
function refineReg(state, register, value) {
  if (!register) return state;
  const nextDr = (state.denseRel && (state.denseRel.elem || state.denseRel.prevElem))
    ? refineDenseRelElemVal(state.denseRel, register, value)
    : (state.denseRel || null);
  if (!state._frozen) {
    let own = state.regs.own;
    if (!own) { own = new Map(); state.regs.own = own; }
    own.set(register, value);
    if (value && value.refinedProps) state._hasRefProps = true;
    if (nextDr !== (state.denseRel || null)) state.denseRel = nextDr;
    return state;
  }
  const newRegs = overlaySet(state.regs, register, value);
  const nextHasRef = !!(state._hasRefProps || (value && value.refinedProps));
  if (newRegs === state.regs && nextDr === (state.denseRel || null) && nextHasRef === !!state._hasRefProps) {
    return state;
  }
  return new State(
    newRegs,
    state.heap,
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    state.dynIdx || null,
    nextDr,
    nextHasRef,
    true,
    undefined
  );
}

function getReg(state, register) {
  if (!register) return bottom();
  return overlayGetRaw(state.regs, register) || bottom();
}

// --- First-class exception & mutation-epoch state fields ------------------

function getThrows(state) {
  return (state && state.throws) || EMPTY_THROWS;
}

function pendingThrown(state) {
  const p = state && state.throws ? state.throws.pending : null;
  return (p && p.kind !== V.BOTTOM) ? p : null;
}

function isDefiniteThrow(state) {
  return !!(state && state.throws && state.throws.definite);
}

function mayThrow(state) {
  return !!(state && state.throws && state.throws.may);
}

function withThrows(state, nextThrows) {
  const t = nextThrows || EMPTY_THROWS;
  if ((state.throws || EMPTY_THROWS) === t) return state;
  if (!state._frozen) {
    state.throws = t;
    return state;
  }
  return new State(
    state.regs,
    state.heap,
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    t,
    state.mutationEpoch || null,
    state.dynIdx || null,
    state.denseRel || null,
    !!state._hasRefProps,
    true,
    undefined
  );
}

function clearThrows(state) {
  return withThrows(state, EMPTY_THROWS);
}

function addPendingThrown(state, errVal, db) {
  if (!errVal || errVal.kind === V.BOTTOM) return state;
  const cur = getThrows(state);
  const nextPending = cur.pending ? join(cur.pending, errVal, db) : errVal;
  if (nextPending === cur.pending) return state;
  return withThrows(state, Object.freeze({
    pending: nextPending,
    definite: cur.definite,
    may: cur.may,
  }));
}

function setDefiniteThrow(state, flag) {
  const b = !!flag;
  const cur = getThrows(state);
  if (cur.definite === b) return state;
  if (!b && !cur.pending && !cur.may) return withThrows(state, EMPTY_THROWS);
  return withThrows(state, Object.freeze({
    pending: cur.pending,
    definite: b,
    may: cur.may,
  }));
}

function setMayThrow(state, flag) {
  const b = !!flag;
  const cur = getThrows(state);
  if (cur.may === b) return state;
  if (!b && !cur.pending && !cur.definite) return withThrows(state, EMPTY_THROWS);
  return withThrows(state, Object.freeze({
    pending: cur.pending,
    definite: cur.definite,
    may: b,
  }));
}

function withMutationEpoch(state, epoch) {
  const next = epoch == null ? null : String(epoch);
  if ((state.mutationEpoch || null) === next) return state;
  if (!state._frozen) {
    state.mutationEpoch = next;
    return state;
  }
  return new State(
    state.regs,
    state.heap,
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    next,
    state.dynIdx || null,
    state.denseRel || null,
    !!state._hasRefProps,
    true,
    undefined
  );
}

// Create a mutable working copy of `state`. Intra-block writes land in small
// mutable `own` Maps layered over the frozen HAMT roots and flush on `freezeState`.
function unfreezeState(state) {
  return new State(
    overlayChild(state.regs),
    overlayChild(state.heap),
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    state.dynIdx || null,
    state.denseRel || null,
    !!state._hasRefProps,
    false,
    undefined
  );
}

function freezeState(state) {
  if (state._frozen) return state;
  return new State(
    overlayFreeze(state.regs),
    overlayFreeze(state.heap),
    state.path || null,
    state.effects || EMPTY_EFFECTS,
    state.assumptionIds,
    state.callStack,
    state.throws || EMPTY_THROWS,
    state.mutationEpoch || null,
    state.dynIdx || null,
    state.denseRel || null,
    !!state._hasRefProps,
    true,
    undefined
  );
}

// Derive a frozen State preserving all canonical fields with selective overrides
// (and optional `_fromBlock` worklist tag).
function deriveState(state, patch) {
  const nextHeap = patch && patch.heap !== undefined ? overlayFreeze(patch.heap) : overlayFreeze(state.heap);
  const nextDynIdx = patch && patch.dynIdx !== undefined
    ? (patch.dynIdx || null)
    : (patch && patch.heap !== undefined
      ? invalidateDynIdxForHeap(state.dynIdx, state.heap, nextHeap)
      : (state.dynIdx || null));
  const nextDenseRel = patch && patch.denseRel !== undefined
    ? (patch.denseRel || null)
    : (patch && patch.heap !== undefined
      ? invalidateDenseRelForHeap(state.denseRel, state.heap, nextHeap)
      : (state.denseRel || null));
  const nextHasRefProps = (patch && Object.prototype.hasOwnProperty.call(patch, '_hasRefProps'))
    ? !!patch._hasRefProps
    : (patch && patch.regs !== undefined ? true : !!state._hasRefProps);
  const nextFromBlock = (patch && Object.prototype.hasOwnProperty.call(patch, '_fromBlock'))
    ? patch._fromBlock
    : state._fromBlock;
  return new State(
    patch && patch.regs !== undefined ? overlayFreeze(patch.regs) : overlayFreeze(state.regs),
    nextHeap,
    patch && patch.path !== undefined ? (patch.path || null) : (state.path || null),
    patch && patch.effects !== undefined ? patch.effects : (state.effects || EMPTY_EFFECTS),
    patch && patch.assumptionIds !== undefined ? patch.assumptionIds : state.assumptionIds,
    patch && patch.callStack !== undefined ? patch.callStack : state.callStack,
    patch && patch.throws !== undefined ? (patch.throws || EMPTY_THROWS) : (state.throws || EMPTY_THROWS),
    patch && patch.mutationEpoch !== undefined ? (patch.mutationEpoch || null) : (state.mutationEpoch || null),
    nextDynIdx,
    nextDenseRel,
    nextHasRefProps,
    true,
    nextFromBlock
  );
}

// --- Path-condition SMT algebra -------------------------------------------

// Iteratively collect top-level `(and ...)` conjunct AST nodes without
// serializing or re-parsing SMT-LIB strings.
function collectTopConjunctsAst(ast) {
  const result = [];
  if (!ast) return result;
  const stack = [ast];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.op === 'and' && Array.isArray(cur.args) && cur.args.length >= 2) {
      for (let i = cur.args.length - 1; i >= 0; i--) stack.push(cur.args[i]);
    } else {
      result.push(cur);
    }
  }
  return result;
}

function collectAstSymsInto(ast, set) {
  if (!ast) return;
  const stack = [ast];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    if (n.sym !== undefined) {
      set.add(n.sym);
      continue;
    }
    const args = n.args;
    if (Array.isArray(args)) {
      for (let i = args.length - 1; i >= 0; i--) stack.push(args[i]);
    }
  }
}

function filterSortsForAst(sourceSorts, ast) {
  const out = Object.create(null);
  if (!sourceSorts || !ast) return out;
  const used = new Set();
  collectAstSymsInto(ast, used);
  for (const k in sourceSorts) {
    if (used.has(k)) out[k] = sourceSorts[k];
  }
  return out;
}

function buildConjunctionAst(conjuncts, sourceSorts, witnessOnly) {
  if (conjuncts.length === 0) return null;
  let ast = conjuncts[0];
  for (let i = 1; i < conjuncts.length; i++) {
    ast = { op: 'and', args: [ast, conjuncts[i]] };
  }
  return SMT._internals.mkFormula(ast, filterSortsForAst(sourceSorts, ast), true, witnessOnly ? { witnessOnly: true } : undefined);
}

function buildAstHashBucket(nodes) {
  const map = new Map();
  for (let i = 0; i < nodes.length; i++) {
    const h = SMT.astHash(nodes[i]);
    let b = map.get(h);
    if (!b) { b = []; map.set(h, b); }
    b.push(nodes[i]);
  }
  return map;
}

function astBucketHas(bucketMap, node) {
  const b = bucketMap.get(SMT.astHash(node));
  if (!b) return false;
  for (let i = 0; i < b.length; i++) {
    if (SMT.astEquals(b[i], node)) return true;
  }
  return false;
}

function isFalsePath(p) {
  return !!(p && p.value && p.value.kind === 'bool' && p.value.val === false);
}

function joinPaths(a, b) {
  if (a == null || b == null) return null;
  if (a === b) return a;
  if (isFalsePath(a)) return isFalsePath(b) ? (a.witnessOnly ? b : a) : b;
  if (isFalsePath(b)) return a;
  const astA = SMT.astOf(a);
  const astB = SMT.astOf(b);
  if (astA && astB && SMT.astEquals(astA, astB)) return a;
  if (!a.incompatible && !b.incompatible && astA && astB) {
    const ca = collectTopConjunctsAst(astA);
    const cb = collectTopConjunctsAst(astB);
    const cbMap = buildAstHashBucket(cb);
    let aSubB = true;
    for (let i = 0; i < ca.length; i++) {
      if (!astBucketHas(cbMap, ca[i])) { aSubB = false; break; }
    }
    if (aSubB) return a;
    const caMap = buildAstHashBucket(ca);
    let bSubA = true;
    for (let i = 0; i < cb.length; i++) {
      if (!astBucketHas(caMap, cb[i])) { bSubA = false; break; }
    }
    if (bSubA) return b;

    const common = [];
    const seenCommon = new Map();
    for (let i = 0; i < ca.length; i++) {
      const ci = ca[i];
      if (astBucketHas(cbMap, ci) && !astBucketHas(seenCommon, ci)) {
        const h = SMT.astHash(ci);
        let bk = seenCommon.get(h);
        if (!bk) { bk = []; seenCommon.set(h, bk); }
        bk.push(ci);
        common.push(ci);
      }
    }
    if (common.length > 0) {
      const remA = [];
      for (let i = 0; i < ca.length; i++) {
        if (!astBucketHas(seenCommon, ca[i])) remA.push(ca[i]);
      }
      const remB = [];
      for (let i = 0; i < cb.length; i++) {
        if (!astBucketHas(seenCommon, cb[i])) remB.push(cb[i]);
      }
      const witnessOnly = !!(a.witnessOnly && b.witnessOnly);
      const commonF = buildConjunctionAst(common, a.sorts, witnessOnly);
      if (remA.length === 0 || remB.length === 0) return commonF;
      const fa = buildConjunctionAst(remA, a.sorts, !!a.witnessOnly);
      const fb = buildConjunctionAst(remB, b.sorts, !!b.witnessOnly);
      const dis = SMT.mkOr(fa, fb);
      if (dis && dis.value && dis.value.kind === 'bool' && dis.value.val === true) {
        return commonF;
      }
      return SMT.mkAnd(commonF, dis);
    }
  }
  const joined = SMT.mkOr(a, b);
  if (joined && joined.value && joined.value.kind === 'bool' && joined.value.val === true) {
    return null;
  }
  return joined;
}

// Structural path-condition widening for loop back-edges: intersect the
// top-level conjuncts of `a` and `b`. Strictly decreasing conjunct count
// guarantees finite height while preserving enclosing outer guards.
function widenPaths(a, b) {
  if (a == null || b == null) return null;
  if (a === b) return a;
  if (isFalsePath(a)) return isFalsePath(b) ? (a.witnessOnly ? b : a) : b;
  if (isFalsePath(b)) return a;
  const astA = SMT.astOf(a);
  const astB = SMT.astOf(b);
  if (astA && astB && SMT.astEquals(astA, astB)) return a;
  if (a.incompatible || b.incompatible || !astA || !astB) return null;
  const ca = collectTopConjunctsAst(astA);
  const cb = collectTopConjunctsAst(astB);
  const cbMap = buildAstHashBucket(cb);
  const seen = new Map();
  const common = [];
  for (let i = 0; i < ca.length; i++) {
    const c = ca[i];
    if (astBucketHas(cbMap, c) && !astBucketHas(seen, c)) {
      const h = SMT.astHash(c);
      let bk = seen.get(h);
      if (!bk) { bk = []; seen.set(h, bk); }
      bk.push(c);
      common.push(c);
    }
  }
  if (common.length === 0) return null;
  if (common.length === ca.length) return a;
  if (common.length === cb.length) return b;
  return buildConjunctionAst(common, a.sorts, !!(a.witnessOnly && b.witnessOnly));
}

// --- State-level join / widen / leq ---------------------------------------

function joinEpochs(a, b) {
  if (a === b) return a || null;
  if (!a) return b;
  if (!b) return a;
  if (a === EPOCH_TOP || b === EPOCH_TOP) return EPOCH_TOP;
  const set = new Set();
  if (typeof a === 'string') set.add(a);
  else if (Array.isArray(a)) for (let i = 0; i < a.length; i++) set.add(a[i]);
  if (typeof b === 'string') set.add(b);
  else if (Array.isArray(b)) for (let i = 0; i < b.length; i++) set.add(b[i]);
  if (set.size > MAX_EPOCH_SET) return EPOCH_TOP;
  if (set.size === 1) {
    for (const x of set) return x;
  }
  const arr = Array.from(set).sort();
  if (Array.isArray(a) && a.length === arr.length) {
    let same = true;
    for (let i = 0; i < arr.length; i++) if (a[i] !== arr[i]) { same = false; break; }
    if (same) return a;
  }
  return Object.freeze(arr);
}

function epochLeq(a, b) {
  if (a === b || !a || b === EPOCH_TOP) return true;
  if (!b || a === EPOCH_TOP) return false;
  if (typeof a === 'string') {
    if (typeof b === 'string') return a === b;
    return Array.isArray(b) && b.indexOf(a) !== -1;
  }
  if (Array.isArray(a)) {
    if (!Array.isArray(b) || a.length > b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (b.indexOf(a[i]) === -1) return false;
    }
    return true;
  }
  return false;
}

function epochEquals(a, b) {
  return epochLeq(a, b) && epochLeq(b, a);
}

function joinThrows(a, b, combine, db) {
  const ta = a || EMPTY_THROWS;
  const tb = b || EMPTY_THROWS;
  if (ta === tb) return ta;
  const pending = !ta.pending
    ? tb.pending
    : (!tb.pending ? ta.pending : combine(ta.pending, tb.pending, db));
  // `definite` is a must-throw property (true ⊑ false): only true when BOTH
  // paths definitely throw. Joining a definitely-throwing path with a normal
  // path yields a may-throw state (`definite: false, may: true`) so normal
  // continuations are never spuriously killed.
  const definite = !!(ta.definite && tb.definite);
  const may = !!(ta.may || tb.may || (ta.definite !== tb.definite));
  if (pending === ta.pending && definite === ta.definite && may === ta.may) return ta;
  if (pending === tb.pending && definite === tb.definite && may === tb.may) return tb;
  if (!pending && !definite && !may) return EMPTY_THROWS;
  return Object.freeze({ pending, definite, may });
}

function throwsLeq(a, b, db) {
  const ta = a || EMPTY_THROWS;
  const tb = b || EMPTY_THROWS;
  if (ta === tb) return true;
  if (!ta.definite && tb.definite) return false;
  const taMay = !!(ta.may || ta.definite);
  const tbMay = !!(tb.may || tb.definite);
  if (taMay && !tbMay) return false;
  if (ta.pending && ta.pending.kind !== V.BOTTOM) {
    if (!tb.pending || tb.pending.kind === V.BOTTOM) return false;
    if (!leq(ta.pending, tb.pending, db)) return false;
  }
  return true;
}

const _joinDiffPair = [undefined, undefined];

function joinStatesCore(a, b, combine, opts) {
  const isWidening = combine === widen;
  const db = (opts && (opts.typeDB || opts.db)) || null;

  const liveRegs = opts && opts.liveRegs ? opts.liveRegs : null;
  const liveRegsHashed = opts && opts.liveRegsHashed ? opts.liveRegsHashed : null;
  const thresholdsByReg = (isWidening && opts && opts.thresholdsByReg) ? opts.thresholdsByReg : null;
  let newRegs = overlayFreeze(a.regs);
  if (a.regs !== b.regs) {
    let newRegsOwn = null;
    if (liveRegs) {
      const ta = overlayToTrie(a.regs);
      const tb = overlayToTrie(b.regs);
      if (ta !== tb) {
        if (liveRegs.size > 12 && liveRegs.size * 2 > Math.max(trieSize(ta), trieSize(tb))) {
          trieForEachLeftDiff(tb, ta, (name, rawB, rawA) => {
            if (!liveRegs.has(name)) return true;
            const va = rawA || bottom();
            const vb = rawB || bottom();
            if (va === vb) return true;
            const ts = thresholdsByReg ? thresholdsByReg.get(name) : null;
            const joined = isWidening ? widen(va, vb, db, null, ts) : combine(va, vb, db);
            if (joined !== va) {
              if (!newRegsOwn) newRegsOwn = new Map();
              newRegsOwn.set(name, joined);
            }
            return true;
          });
        } else if (liveRegsHashed) {
          const keys = liveRegsHashed.keys;
          const hashes = liveRegsHashed.hashes;
          const pair = _joinDiffPair;
          for (let i = 0; i < keys.length; i++) {
            const name = keys[i];
            if (!trieGetDiffPairHashed(ta, tb, name, hashes[i], pair)) continue;
            const va = pair[0] || bottom();
            const vb = pair[1] || bottom();
            if (va === vb) continue;
            const ts = thresholdsByReg ? thresholdsByReg.get(name) : null;
            const joined = isWidening ? widen(va, vb, db, null, ts) : combine(va, vb, db);
            if (joined !== va) {
              if (!newRegsOwn) newRegsOwn = new Map();
              newRegsOwn.set(name, joined);
            }
          }
          pair[0] = undefined;
          pair[1] = undefined;
        } else {
          const pair = _joinDiffPair;
          for (const name of liveRegs) {
            if (!trieGetDiffPairHashed(ta, tb, name, hashOverlayKey(name), pair)) continue;
            const va = pair[0] || bottom();
            const vb = pair[1] || bottom();
            if (va === vb) continue;
            const ts = thresholdsByReg ? thresholdsByReg.get(name) : null;
            const joined = isWidening ? widen(va, vb, db, null, ts) : combine(va, vb, db);
            if (joined !== va) {
              if (!newRegsOwn) newRegsOwn = new Map();
              newRegsOwn.set(name, joined);
            }
          }
          pair[0] = undefined;
          pair[1] = undefined;
        }
      }
    } else {
      const ta = overlayToTrie(a.regs);
      const tb = overlayToTrie(b.regs);
      if (ta !== tb) {
        trieForEachLeftDiff(tb, ta, (name, rawB, rawA) => {
          const va = rawA || bottom();
          const vb = rawB || bottom();
          if (va === vb) return true;
          const ts = thresholdsByReg ? thresholdsByReg.get(name) : null;
          const joined = isWidening ? widen(va, vb, db, null, ts) : combine(va, vb, db);
          if (joined !== va) {
            if (!newRegsOwn) newRegsOwn = new Map();
            newRegsOwn.set(name, joined);
          }
          return true;
        });
      }
    }
    if (newRegsOwn) newRegs = overlayMergeMap(newRegs, newRegsOwn);
  }

  let newHeap = overlayFreeze(a.heap);
  if (a.heap !== b.heap) {
    const ha = overlayToTrie(a.heap);
    const hb = overlayToTrie(b.heap);
    if (ha !== hb) {
      let newHeapOwn = null;
      trieForEachLeftDiff(hb, ha, (id, ob, oa) => {
        const joined = !oa ? ob : joinObject(oa, ob, a.path, b.path, opts, combine);
        if (joined !== oa) {
          if (!newHeapOwn) newHeapOwn = new Map();
          newHeapOwn.set(id, joined);
        }
        return true;
      });
      if (newHeapOwn) newHeap = overlayMergeMap(newHeap, newHeapOwn);
    }
    if (newHeap._readLog === undefined && b.heap && b.heap._readLog !== undefined) {
      newHeap = overlayWithReadLog(newHeap, b.heap._readLog);
    }
  }

  const ids = unionAssumptionIdArrays(a.assumptionIds, b.assumptionIds) || EMPTY_ASSUMPTION_IDS;
  let joinedEffects;
  if (a.effects === b.effects) {
    joinedEffects = a.effects;
  } else {
    const effSeen = new Set(a.effects);
    const effMerged = a.effects.slice();
    for (let i = 0; i < b.effects.length; i++) {
      const e = b.effects[i];
      if (!effSeen.has(e)) { effSeen.add(e); effMerged.push(e); }
    }
    joinedEffects = Object.freeze(effMerged);
  }

  const joinedPath = isWidening
    ? widenPaths(a.path, b.path)
    : joinPaths(a.path, b.path);
  const joinedThrows = joinThrows(a.throws, b.throws, combine, db);
  const joinedEpoch = joinEpochs(a.mutationEpoch, b.mutationEpoch);
  const joinedDynIdx = joinDynIdx(a.dynIdx, b.dynIdx, combine, db);
  const joinedDenseRel = joinDenseRel(a.denseRel, b.denseRel, a, b, combine, db);
  return new State(
    newRegs,
    newHeap,
    joinedPath,
    joinedEffects,
    ids,
    a.callStack,
    joinedThrows,
    joinedEpoch,
    joinedDynIdx,
    joinedDenseRel,
    !!(a._hasRefProps || b._hasRefProps),
    true,
    undefined
  );
}

function joinHeaps(heapA, heapB, db) {
  if (heapA === heapB) return overlayFreeze(heapA);
  if (!heapA) return overlayFreeze(heapB);
  if (!heapB) return overlayFreeze(heapA);
  let newHeap = overlayFreeze(heapA);
  const ha = overlayToTrie(heapA);
  const hb = overlayToTrie(heapB);
  if (ha !== hb) {
    const opts = db ? { typeDB: db } : undefined;
    let newHeapOwn = null;
    trieForEachLeftDiff(hb, ha, (id, ob, oa) => {
      const joined = !oa ? ob : joinObject(oa, ob, null, null, opts, join);
      if (joined !== oa) {
        if (!newHeapOwn) newHeapOwn = new Map();
        newHeapOwn.set(id, joined);
      }
      return true;
    });
    if (newHeapOwn) newHeap = overlayMergeMap(newHeap, newHeapOwn);
  }
  if (newHeap._readLog === undefined && heapB._readLog !== undefined) {
    newHeap = overlayWithReadLog(newHeap, heapB._readLog);
  }
  return newHeap;
}

function widenStates(a, b, opts) {
  return joinStatesCore(a, b, widen, opts);
}

function joinStates(a, b, db, liveRegs, liveRegsHashed) {
  if (liveRegs) return joinStatesCore(a, b, join, { typeDB: db || null, liveRegs, liveRegsHashed });
  return joinStatesCore(a, b, join, db ? { typeDB: db } : undefined);
}

function gatherStates(a, b, db) {
  return joinStatesCore(a, b, join, db ? { preferSymbolic: true, typeDB: db } : GATHER_OPTS);
}

function gatherWidenStates(a, b, db) {
  return joinStatesCore(a, b, widen, db ? { preferSymbolic: true, typeDB: db } : GATHER_OPTS);
}

function stateLeq(a, b, db) {
  if (!throwsLeq(a.throws, b.throws, db)) return false;
  if (!epochLeq(a.mutationEpoch, b.mutationEpoch)) return false;
  if (!dynIdxLeq(a.dynIdx, b.dynIdx, db, false, a)) return false;
  if (!denseRelLeq(a.denseRel, b.denseRel, a, db)) return false;
  if (a.regs === b.regs && a.heap === b.heap) return true;
  if (a.regs !== b.regs) {
    const ta = overlayToTrie(a.regs);
    const tb = overlayToTrie(b.regs);
    if (ta !== tb) {
      let ok = true;
      trieForEachLeftDiff(ta, tb, (_k, rawA, rawB) => {
        const va = rawA || bottom();
        const vb = rawB || bottom();
        if (!leq(va, vb, db)) { ok = false; return false; }
        return true;
      });
      if (!ok) return false;
    }
  }
  if (a.heap !== b.heap) {
    const ha = overlayToTrie(a.heap);
    const hb = overlayToTrie(b.heap);
    if (ha !== hb) {
      let ok = true;
      trieForEachLeftDiff(ha, hb, (_k, ca, cb) => {
        if (!ca) return true;
        if (!cb || !objectCellLeq(ca, cb, db)) { ok = false; return false; }
        return true;
      });
      if (!ok) return false;
    }
  }
  return true;
}

function stateEquals(a, b) {
  return stateLeq(a, b) && stateLeq(b, a);
}

function stripKeyFreshFromValue(v) {
  if (!v || v.kind === V.BOTTOM) return v;
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = !!v.keyFresh;
    const vs = v.variants;
    let mapped = null;
    for (let i = 0; i < vs.length; i++) {
      const sv = stripKeyFreshFromValue(vs[i]);
      if (sv !== vs[i]) {
        if (!mapped) mapped = vs.slice();
        mapped[i] = sv;
        changed = true;
      }
    }
    if (!changed) return v;
    const copy = Object.assign({}, v);
    if (mapped) copy.variants = Object.freeze(mapped);
    delete copy.keyFresh;
    return Object.freeze(copy);
  }
  if (!v.keyFresh) return v;
  const copy = Object.assign({}, v);
  delete copy.keyFresh;
  return Object.freeze(copy);
}

function stripKeyFreshFromCell(cell) {
  if (!cell) return cell;
  let newFields = null;
  if (cell.fields) {
    for (const k in cell.fields) {
      const fv = cell.fields[k];
      const sv = stripKeyFreshFromValue(fv);
      if (sv !== fv) {
        if (!newFields) newFields = Object.assign(Object.create(null), cell.fields);
        newFields[k] = sv;
      }
    }
  }
  let newSymFields = null;
  if (cell.symbolFields) {
    for (const k in cell.symbolFields) {
      const fv = cell.symbolFields[k];
      const sv = stripKeyFreshFromValue(fv);
      if (sv !== fv) {
        if (!newSymFields) newSymFields = Object.assign(Object.create(null), cell.symbolFields);
        newSymFields[k] = sv;
      }
    }
  }
  let newMeta = null;
  if (cell.meta) {
    for (const mk in cell.meta) {
      const mv = cell.meta[mk];
      if (mv && typeof mv === 'object' && mv.kind !== undefined) {
        const sv = stripKeyFreshFromValue(mv);
        if (sv !== mv) {
          if (!newMeta) newMeta = Object.assign(Object.create(null), cell.meta);
          newMeta[mk] = sv;
        }
      }
    }
  }
  let newEntries = null;
  if (cell.entries) {
    for (const ek in cell.entries) {
      const ent = cell.entries[ek];
      if (!ent) continue;
      const sk = stripKeyFreshFromValue(ent.key);
      const sv = stripKeyFreshFromValue(ent.val);
      if (sk !== ent.key || sv !== ent.val) {
        if (!newEntries) newEntries = Object.assign(Object.create(null), cell.entries);
        newEntries[ek] = Object.freeze({ key: sk, val: sv });
      }
    }
  }
  if (!newFields && !newSymFields && !newMeta && !newEntries) return cell;
  const copy = Object.assign({}, cell);
  if (newFields) copy.fields = Object.freeze(newFields);
  if (newSymFields) copy.symbolFields = Object.freeze(newSymFields);
  if (newMeta) copy.meta = Object.freeze(newMeta);
  if (newEntries) copy.entries = Object.freeze(newEntries);
  return Object.freeze(copy);
}

// Invalidate `keyFresh` on every live enumerated-key snapshot in `state.regs`
// (and, when `includeHeap` is true, in `state.heap`) after an opaque-JSON
// property deletion. Pure and zero-alloc when no value carries `keyFresh`.
function stripKeyFreshFromState(state, includeHeap) {
  if (!state) return state;
  let regPatch = null;
  if (state.regs) {
    overlayForEach(state.regs, (val, rk) => {
      const sv = stripKeyFreshFromValue(val);
      if (sv !== val) {
        if (!regPatch) regPatch = new Map();
        regPatch.set(rk, sv);
      }
    });
  }
  let heapPatch = null;
  if (includeHeap && state.heap) {
    overlayForEach(overlayWithoutReadLog(state.heap), (cell, hk) => {
      const sc = stripKeyFreshFromCell(cell);
      if (sc !== cell) {
        if (!heapPatch) heapPatch = new Map();
        heapPatch.set(hk, sc);
      }
    });
  }
  if (!regPatch && !heapPatch) return state;
  const patch = {};
  if (regPatch) patch.regs = overlayMergeMap(state.regs, regPatch);
  if (heapPatch) patch.heap = overlayMergeMap(state.heap, heapPatch);
  return deriveState(state, patch);
}

// --- Variant merging & live-state subsumption -----------------------------

module.exports = {
  EMPTY_THROWS,
  createState,
  createStateSharingHeap,
  withHeap,
  withPath,
  pushCallStack,
  callStackContains,
  extractFrameFieldTags,
  getRootFrameReachable,
  frameStructFps,
  setReg,
  setRegsBatch,
  refineReg,
  getReg,
  getThrows,
  pendingThrown,
  isDefiniteThrow,
  mayThrow,
  withThrows,
  clearThrows,
  addPendingThrown,
  setDefiniteThrow,
  setMayThrow,
  withMutationEpoch,
  setDynIdx,
  addDynIdxSameValReg,
  propagateDynIdxSameVal,
  dropOpaqueDynIdx,
  setDensePrefix,
  setDenseInc,
  setDenseLenReg,
  setDenseTail,
  setDenseElem,
  aliasDenseRelReg,
  aliasDenseRelPhis,
  stripKeyFreshFromValue,
  stripKeyFreshFromState,
  unfreezeState,
  freezeState,
  deriveState,
  collectTopConjunctsAst,
  buildAstHashBucket,
  astBucketHas,
  joinPaths,
  widenPaths,
  joinEpochs,
  epochLeq,
  epochEquals,
  joinThrows,
  throwsLeq,
  joinHeaps,
  joinStates,
  widenStates,
  gatherStates,
  gatherWidenStates,
  stateLeq,
  stateEquals,
};
