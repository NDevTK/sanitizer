// transfer/interproc/recursion-frame.js — recursion frame construction,
// argument/intrinsic identity collection, and enclosing SCC head lookup.
//
// Strictly iterative; zero catch clauses; zero circular requires.

'use strict';

const D = require('../../domain.js');
const BOUNDS = require('../../bounds.js');
const {
  findEnclosingSccHead,
  findOutermostRecFixpointFrame,
} = require('./recursion-helpers.js');
const { createRecPassObs } = require('./rec-obs-widen.js');
const { getRootFrameReachable, canParamBeMutatedAtCall } = require('./param-analysis.js');
const { effectSummaryOf } = require('../effects.js');
const { cwKeyCouldMatchProp } = require('../props/helpers.js');

const PRIM_WRAPPER_PROTOS = D.freezeSet([
  'builtin:Boolean.prototype',
  'builtin:Number.prototype',
  'builtin:String.prototype',
  'builtin:BigInt.prototype',
  'builtin:Symbol.prototype',
]);
const EMPTY_INTRINSIC_SET = D.freezeSet([]);
const _fieldsFnIdsCache = new WeakMap();

function collectDirectFnIds(v, out) {
  if (!v) return;
  if (v.boundCall && v.boundCall.callee) {
    collectDirectFnIds(v.boundCall.callee, out);
  }
  if (v.kind === D.V.CLOSURE && v.functionId) {
    out.add(v.functionId);
    return;
  }
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    for (let vi = 0; vi < v.variants.length; vi++) {
      collectDirectFnIds(v.variants[vi], out);
    }
  }
}

function directFnIdsOfValue(v) {
  if (!v) return null;
  if (v.kind === D.V.CLOSURE && v.functionId && !(v.boundCall && v.boundCall.callee)) {
    return [v.functionId];
  }
  if (v.kind !== D.V.DISJUNCT && !(v.boundCall && v.boundCall.callee)) return null;
  const s = new Set();
  collectDirectFnIds(v, s);
  return s.size > 0 ? Array.from(s) : null;
}

function getFieldsFnIds(fields) {
  if (!fields) return null;
  const cached = _fieldsFnIdsCache.get(fields);
  if (cached !== undefined) return cached;
  // Walk up to 16 single-key parent links from `cellWithMap` / single-entry
  // delta patches to inherit an already-cached ancestor's fnId list in O(1)
  // whenever no existing fnId-bearing field was overwritten.
  let cur = fields;
  let chain = null;
  let ancIds = undefined;
  for (let hops = 0; hops < 16; hops++) {
    const p = D.getCellFieldParent(cur);
    if (!p) break;
    const prevHadKey = Object.prototype.hasOwnProperty.call(p.prev, p.key);
    if (prevHadKey && directFnIdsOfValue(p.prev[p.key]) !== null) break;
    if (!chain) chain = [];
    chain.push({ map: cur, key: p.key });
    const hit = _fieldsFnIdsCache.get(p.prev);
    if (hit !== undefined) {
      ancIds = hit;
      break;
    }
    cur = p.prev;
  }
  if (ancIds !== undefined && chain) {
    let acc = ancIds;
    for (let i = chain.length - 1; i >= 0; i--) {
      const step = chain[i];
      const added = Object.prototype.hasOwnProperty.call(step.map, step.key)
        ? directFnIdsOfValue(step.map[step.key])
        : null;
      if (added) {
        if (!acc) {
          acc = Object.freeze(added);
        } else {
          let next = null;
          for (let j = 0; j < added.length; j++) {
            const id = added[j];
            if (acc.indexOf(id) === -1) {
              if (!next) next = acc.slice();
              next.push(id);
            }
          }
          if (next) acc = Object.freeze(next);
        }
      }
      if (Object.isFrozen(step.map)) _fieldsFnIdsCache.set(step.map, acc);
    }
    return acc;
  }
  const s = new Set();
  for (const fk in fields) {
    collectDirectFnIds(fields[fk], s);
  }
  const res = s.size > 0 ? Object.freeze(Array.from(s)) : null;
  if (Object.isFrozen(fields)) _fieldsFnIdsCache.set(fields, res);
  return res;
}

function mayContributeIntrinsicId(v) {
  if (!v) return false;
  const k = v.kind;
  return k === D.V.OBJECT || k === D.V.CLOSURE || k === D.V.DISJUNCT ||
    (k === D.V.OPAQUE && v.typeName === 'GlobalObjectCtor');
}

// Compute `argIntrinsicIds` lazily on non-recursive call frames (only when a
// later recursive re-entry actually inspects ancestor frames' `argIntrinsicIds`).
// Because `!isRecursive`, `intrinsicAtFixpoint`, `activeRecursiveSameFn`, and
// `isSynthesizedProtoInDisj` are all identically false, producing bit-for-bit
// identical output against the frozen call-entry heap snapshot.
function computeNonRecArgIntrinsicIds(entryHeap, thisVal, liveArgs, capSlots) {
  const argIntrinsicIds = new Set();
  const seenIntrinsicVals = new Map();
  const seenIntrinsicCells = new Set();
  const walk = (v, allowClosureCell, closureDepth, prefix) => {
    if (!v) return;
    const pfx = prefix || '';
    if (v.kind === D.V.OBJECT && typeof v.objId === 'string') {
      if (v.objId.startsWith('builtin:')) {
        argIntrinsicIds.add(pfx + v.objId);
        return;
      }
      if (entryHeap) {
        const cell = D.overlayGetRaw(entryHeap, v.objId);
        if (cell && !cell.nullProto &&
            (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array')) {
          argIntrinsicIds.add('proto:Object.prototype');
        }
        if (allowClosureCell && cell && cell.kind === 'ClosureCell' && cell.fields && cell.fields.v) {
          const ck = pfx + '\0' + v.objId;
          if (!seenIntrinsicCells.has(ck)) {
            seenIntrinsicCells.add(ck);
            walk(cell.fields.v, true, closureDepth, pfx);
          }
        }
      }
    } else if (v.kind === D.V.OPAQUE && v.typeName === 'GlobalObjectCtor') {
      argIntrinsicIds.add(pfx + 'type:GlobalObjectCtor');
    } else if (closureDepth > 0 && v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      const vk = pfx + '\0' + (v.functionId || '') + '\0' + (v.fnCell || '');
      if (seenIntrinsicCells.has(vk)) return;
      seenIntrinsicCells.add(vk);
      for (let ci = 0; ci < v.captures.length; ci++) {
        const cap = v.captures[ci];
        if (!cap) continue;
        let cv = cap.value || null;
        if (cap.envCellId && cap.slotKey && entryHeap) {
          const ec = D.overlayGetRaw(entryHeap, cap.envCellId);
          if (ec && ec.fields && ec.fields[cap.slotKey] && ec.fields[cap.slotKey].kind !== D.V.BOTTOM) {
            cv = ec.fields[cap.slotKey];
          }
        }
        if (cv) {
          const slotTok = cap.slotKey ? ('cap[' + cap.slotKey + ']:') : ('cap[' + ci + ']:');
          walk(cv, true, closureDepth - 1, pfx + slotTok);
        }
      }
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      let seenSet = seenIntrinsicVals.get(pfx);
      if (!seenSet) { seenSet = new Set(); seenIntrinsicVals.set(pfx, seenSet); }
      if (seenSet.has(v)) return;
      seenSet.add(v);
      for (let vi = 0; vi < v.variants.length; vi++) {
        walk(v.variants[vi], allowClosureCell, closureDepth, pfx);
      }
    }
  };
  if (thisVal) walk(thisVal, false, 1, '');
  if (liveArgs) {
    for (let i = 0; i < liveArgs.length; i++) walk(liveArgs[i], false, 1, '');
  }
  if (capSlots) {
    for (let i = 0; i < capSlots.length; i += 2) {
      walk(capSlots[i + 1], true, 1, capSlots[i]);
    }
  }
  return argIntrinsicIds;
}

function buildRecursionFrame(args) {
  const { buildArgsFingerprintParts, calleeFn, calleeInit, calleeVariant, capScalarMap, closureCaptures, collectReachableHeapTaint, ctx, effArgsForCall, finiteTableKey, hasFreshCapScalar, hasFreshWidenedScalar, instr, isArgDeadForRec, isRecursive, parentRootHeapUsedFns, precomputedForInKey, precomputedRecFpParts, prevRecFrame, state, staticUsedParams, thisValue } = args;
  const recFpParts = precomputedRecFpParts || buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effArgsForCall, true, staticUsedParams);
  const recFp = recFpParts.full;
  const recParamsFp = recFpParts.noCaps;
  const calleeEff = effectSummaryOf(ctx, calleeFn);
  let hasOpaqueArg = false;
  const concParts = [];
  const isKnownSymbolVal = (v) => !!(v && v.kind === D.V.OPAQUE && v.typeName === 'Symbol' &&
    typeof v.symbolName === 'string' && v.symbolName.length > 0 && v.symbolName !== 'any');
  // ECMA-262 §6.1.2 / WHATWG HTML §7.1: pure Opaque('Boolean') has cardinality 2
  // ({false, true}) and realm-global DOM singletons (`dom:global:document`,
  // `dom:global:window`, etc.) have cardinality 1 — neither is unbounded.
  const isFiniteBoolTop = (v) => !!(v && v.kind === D.V.OPAQUE && v.typeName === 'Boolean' &&
    !(v.typeNames && v.typeNames.size > 1));
  const isDomRealmSingleton = (v) => !!(v && v.kind === D.V.OPAQUE &&
    typeof v.domCell === 'string' && v.domCell.startsWith('dom:global:') &&
    !(v.typeNames && v.typeNames.size > 1));
  const isUnboundedRecArg = (v) => !!(v && !isKnownSymbolVal(v) && !isFiniteBoolTop(v) && !isDomRealmSingleton(v) && (
    v.kind === D.V.OPAQUE || v.kind === D.V.TOP || v.kind === D.V.STR_PATTERN ||
    (v.kind === D.V.INTERVAL && (!Number.isFinite(v.lo) || !Number.isFinite(v.hi)))
  ));
  const isUnboundedRecCell = (objId) => {
    if (!objId || !state || !state.heap) return false;
    const c = D.overlayGetRaw(state.heap, objId);
    if (!c) return false;
    if (D.cellMeta(c, 'widened') || D.cellMeta(c, 'opaqueSource')) return true;
    const cw = D.cellMeta(c, 'computedWrite');
    if (cw && D.disjunctVariants(cw).some(isUnboundedRecArg)) return true;
    const any = D.cellMeta(c, 'any');
    if (any && D.disjunctVariants(any).some(isUnboundedRecArg)) return true;
    if (c.kind === 'Array' && c.fields && c.fields.length) {
      const lv = c.fields.length;
      if (lv.kind === D.V.OPAQUE || lv.kind === D.V.TOP ||
          (lv.kind === D.V.INTERVAL && !Number.isFinite(lv.hi))) {
        return true;
      }
    }
    return false;
  };
  const inspectArgForRec = (v) => {
    if (!v) return;
    if (isKnownSymbolVal(v)) {
      concParts.push('symbol:' + v.symbolName);
    } else if (isUnboundedRecArg(v) || (v.kind === D.V.OBJECT && isUnboundedRecCell(v.objId))) {
      hasOpaqueArg = true;
    } else if (v.kind === D.V.CONCRETE) {
      concParts.push(typeof v.value + ':' + String(v.value));
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let vi = 0; vi < v.variants.length; vi++) {
        const vv = v.variants[vi];
        if (isUnboundedRecArg(vv) || (vv && vv.kind === D.V.OBJECT && isUnboundedRecCell(vv.objId))) {
          hasOpaqueArg = true;
        }
      }
    }
  };
  if (effArgsForCall) {
    for (let ai = 0; ai < effArgsForCall.length; ai++) {
      if (isArgDeadForRec(ai)) continue;
      inspectArgForRec(effArgsForCall[ai]);
    }
  }
  const baseObjSite = (objId) => {
    if (typeof objId !== 'string') return null;
    if (objId.startsWith('builtin:')) return objId;
    const m = /^O:[^:]+:(i\d+|u\d+)/.exec(objId);
    return m ? m[1] : null;
  };
  const calleeUsesThis = !!(calleeEff.usesThis ||
    calleeFn.thisReg != null || calleeFn.hasDirectEval || calleeFn.hasExplicitSuper);
  let objCtx = null;
  if (calleeUsesThis && thisValue && thisValue.kind === D.V.OBJECT && thisValue.objId) {
    objCtx = baseObjSite(thisValue.objId);
  }
  if (!objCtx && effArgsForCall && effArgsForCall.length > 0) {
    for (let ai = effArgsForCall.length - 1; ai >= 0; ai--) {
      if (isArgDeadForRec(ai)) continue;
      const av = effArgsForCall[ai];
      if (av && av.kind === D.V.OBJECT && av.objId) {
        objCtx = baseObjSite(av.objId);
        if (objCtx) break;
      } else if (av && av.kind === D.V.DISJUNCT && Array.isArray(av.variants)) {
        for (let vi = 0; vi < av.variants.length; vi++) {
          const vv = av.variants[vi];
          if (vv && vv.kind === D.V.OBJECT && vv.objId) {
            objCtx = baseObjSite(vv.objId);
            if (objCtx) break;
          }
        }
        if (objCtx) break;
      }
    }
  }
  const argObjIds = new Set();
  const argObjSites = new Set();
  const nonEmptyArgObjSites = new Set();
  const argScalars = new Set();
  const argFnIds = new Set();
  const capFnIds = new Set();
  const collectFnIdsFromValue = (v, outSet, allowOneHopObj) => {
    if (!v) return;
    if (v.boundCall && v.boundCall.callee) {
      collectFnIdsFromValue(v.boundCall.callee, outSet, false);
    }
    if (v.kind === D.V.CLOSURE && v.functionId) {
      outSet.add(v.functionId);
      return;
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let vi = 0; vi < v.variants.length; vi++) {
        collectFnIdsFromValue(v.variants[vi], outSet, allowOneHopObj);
      }
      return;
    }
    if (allowOneHopObj && v.kind === D.V.OBJECT && v.objId && state && state.heap) {
      const cell = D.overlayGetRaw(state.heap, v.objId);
      if (!cell || D.cellMeta(cell, 'widened')) return;
      if (cell.kind === 'ClosureCell') {
        if (cell.fields && cell.fields.v) {
          collectFnIdsFromValue(cell.fields.v, outSet, false);
        }
        return;
      }
      if ((cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') && cell.fields) {
        const fids = getFieldsFnIds(cell.fields);
        if (fids) {
          for (let fi = 0; fi < fids.length; fi++) outSet.add(fids[fi]);
        }
      }
    }
  };
  let argHasCallable = false;
  const valueHasCallableVariant = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(v);
    for (let vi = 0; vi < vs.length; vi++) {
      const x = vs[vi];
      if (!x) continue;
      if (x.kind === D.V.CLOSURE || x.kind === D.V.BOUND_METHOD || x.kind === D.V.TOP) return true;
      if (x.kind === D.V.OPAQUE && (x.typeName === 'Function' ||
          (x.typeNames && x.typeNames.has('Function')) ||
          (!x.typeName && !(x.typeNames && x.typeNames.size > 0) && !x.jsonDecoded))) {
        return true;
      }
    }
    return false;
  };
  if (calleeUsesThis && thisValue && valueHasCallableVariant(thisValue)) argHasCallable = true;
  if (!argHasCallable && effArgsForCall) {
    for (let ai = 0; ai < effArgsForCall.length; ai++) {
      if (isArgDeadForRec(ai)) continue;
      if (valueHasCallableVariant(effArgsForCall[ai])) { argHasCallable = true; break; }
    }
  }
  let activeRootFrame = null;
  let activeRootHeap = null;
  let activeRecursiveSameFn = false;
  let activeHasOpaqueArg = false;
  if (state && state.callStack && state.callStack.length > 0) {
    for (let si = 0; si < state.callStack.length; si++) {
      const sf = state.callStack[si];
      if (!sf || sf.funcId !== calleeFn.id) continue;
      if (!activeRootHeap && sf.rootHeap) {
        activeRootFrame = sf;
        activeRootHeap = sf.rootHeap;
      }
      if (sf.isRecursive) activeRecursiveSameFn = true;
      if (sf.hasOpaqueArg) activeHasOpaqueArg = true;
    }
  }
  const isDynSummaryPoolCell = (cell) => {
    if (!cell || (cell.kind !== 'Object' && cell.kind !== 'object')) return false;
    if (!(D.cellMeta(cell, 'computedWrite') || D.cellMeta(cell, 'any'))) return false;
    if (D.cellMeta(cell, 'opaqueSource') && !cell.isSummary) return false;
    if (cell.fields) { for (const _k in cell.fields) return false; }
    if (cell.getters) { for (const _k in cell.getters) return false; }
    return true;
  };
  const isEmptyOrWidenedContainer = (objId) => {
    if (!state || !state.heap || !objId) return false;
    if (typeof objId === 'string' && objId.startsWith('builtin:')) return false;
    const c = D.overlayGetRaw(state.heap, objId);
    if (!c || c.kind === 'Proxy') return false;
    // Already-widened containers (e.g. output arrays widened by an earlier
    // recursion cutoff or loop widening) cannot serve as a finite decreasing
    // structural-recursion witness.
    if (D.cellMeta(c, 'widened')) return true;
    // An object created inside an already-recursive or opaque-input activation
    // (unreachable from `activeRootFrame`'s entry inputs/captures/builtins in
    // `rootHeap`, even if a dead leftover cell from a finished prior call
    // occupied the same allocation site) represents recursively constructed
    // state/output (e.g. `new Stack()`, `{}`, `[]`), never a finite decreasing
    // pre-existing input tree node.
    let rcAtRoot = null;
    if ((activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg)) && activeRootFrame && activeRootHeap) {
      if (parentRootHeapUsedFns) parentRootHeapUsedFns.add(calleeFn.id);
      rcAtRoot = D.overlayGetRaw(activeRootHeap, objId);
      if (!rcAtRoot || !getRootFrameReachable(activeRootFrame).has(objId)) {
        return true;
      }
    }
    if (c.kind === 'Array') {
      const lv = c.fields && c.fields.length;
      if (lv && lv.kind === D.V.CONCRETE && lv.value === 0) return true;
      if (lv && ((lv.kind === D.V.INTERVAL && !Number.isFinite(lv.hi)) || lv.kind === D.V.OPAQUE || lv.kind === D.V.TOP)) return true;
      return false;
    }
    // Dynamically-keyed summary pools (zero static fields/getters, only
    // dynamic `computedWrite`/`any`, e.g. cloned/merged objects populated
    // via opaque keys — either in the current heap or already as a summary
    // pool in `activeRootHeap`) represent unbounded graphs rather than finite
    // decreasing structural-recursion trees.
    if ((activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg)) &&
        (isDynSummaryPoolCell(c) || (rcAtRoot && isDynSummaryPoolCell(rcAtRoot)))) {
      return true;
    }
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'computedWrite')) return false;
    if (c.kind === 'Object' || c.kind === 'object') {
      if (c.fields) {
        for (const _k in c.fields) return false;
      }
      if (c.getters) {
        for (const _k in c.getters) return false;
      }
      return true;
    }
    return false;
  };
  let _recArgTaintInfo = undefined;
  const getRecArgTaintInfo = () => {
    if (_recArgTaintInfo !== undefined) return _recArgTaintInfo;
    const roots = effArgsForCall ? effArgsForCall.slice() : [];
    if (thisValue) roots.push(thisValue);
    let hasOpaqueCap = false;
    if (closureCaptures && closureCaptures.length > 0) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap) continue;
        const cv = cap.innerReg != null ? D.getReg(calleeInit, cap.innerReg) : cap.value;
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        roots.push(cv);
        if (!hasOpaqueCap) {
          const cvs = D.disjunctVariants(cv);
          for (let vi = 0; vi < cvs.length; vi++) {
            const u = cvs[vi];
            if (isUnboundedRecArg(u)) { hasOpaqueCap = true; break; }
            if (u && u.kind === D.V.OBJECT && u.objId && state && state.heap) {
              const uc = D.overlayGetRaw(state.heap, u.objId);
              if (uc && uc.kind === 'Array') {
                const ul = uc.fields && uc.fields.length;
                if (D.cellMeta(uc, 'any') || (ul && (ul.kind === D.V.OPAQUE || ul.kind === D.V.TOP || (ul.kind === D.V.INTERVAL && !Number.isFinite(ul.hi))))) {
                  hasOpaqueCap = true; break;
                }
              } else if (uc && uc.kind === 'ClosureCell' && uc.fields && uc.fields.v) {
                if (D.disjunctVariants(uc.fields.v).some(isUnboundedRecArg)) { hasOpaqueCap = true; break; }
              }
            }
          }
        }
      }
    }
    const needLabels = collectReachableHeapTaint(state, roots).labels;
    // Intersect `sanitizedFor` across every tainted variant reachable from `roots`:
    // any exclusion token (e.g. `!str:""` from `val || ""`) present on EVERY
    // reachable tainted input cannot be cleared by re-entering this call.
    let commonSan = null;
    if (needLabels && needLabels.size > 0) {
      const valStk = roots.slice();
      const seenV = new Set();
      const seenC = new Set();
      while (valStk.length > 0 && (commonSan === null || commonSan.size > 0)) {
        const cur = valStk.pop();
        if (!cur || cur.kind === D.V.BOTTOM || seenV.has(cur)) continue;
        seenV.add(cur);
        if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
          for (let vi = 0; vi < cur.variants.length; vi++) valStk.push(cur.variants[vi]);
          continue;
        }
        if (cur.kind === D.V.OBJECT && cur.objId && state && state.heap && !seenC.has(cur.objId)) {
          seenC.add(cur.objId);
          const c = D.overlayGetRaw(state.heap, cur.objId);
          if (c) {
            if (c.fields) for (const fk in c.fields) valStk.push(c.fields[fk]);
            if (c.meta) {
              if (c.meta.any) valStk.push(c.meta.any);
              if (c.meta.computedWrite) valStk.push(c.meta.computedWrite);
              if (c.meta.opaqueSource) valStk.push(c.meta.opaqueSource);
            }
          }
        } else if (cur.kind === D.V.CLOSURE && Array.isArray(cur.captures)) {
          for (let ci = 0; ci < cur.captures.length; ci++) {
            const cc = cur.captures[ci];
            if (cc && cc.value) valStk.push(cc.value);
          }
        }
        if (cur.labels && cur.labels.size > 0 && cur.kind !== D.V.OBJECT && cur.kind !== D.V.CLOSURE) {
          const vs = cur.sanitizedFor;
          if (!vs || vs.size === 0) {
            commonSan = new Set();
          } else if (commonSan === null) {
            commonSan = new Set(vs);
          } else {
            for (const tk of commonSan) {
              if (!vs.has(tk)) commonSan.delete(tk);
            }
          }
        }
      }
    }
    _recArgTaintInfo = { needLabels, commonSan, hasOpaqueCap };
    return _recArgTaintInfo;
  };
  const intrinsicAtFixpoint = (objId) => {
    if (!isRecursive || !state || !state.heap) return false;
    const cell = D.overlayGetRaw(state.heap, objId);
    const cw = cell && cell.meta && cell.meta.computedWrite;
    if (!cw || cw.kind === D.V.BOTTOM) return false;
    const cwk = cell.meta.computedWriteKey;
    if (cwk && cwk.kind !== D.V.BOTTOM) {
      let keyCoversArbitrary = false;
      const kVars = D.disjunctVariants(cwk);
      for (let ki = 0; ki < kVars.length; ki++) {
        const kv = kVars[ki];
        if (!kv) continue;
        if (kv.kind === D.V.TOP || (kv.kind === D.V.OPAQUE &&
            (!kv.typeName || kv.typeName === 'String' || (kv.typeNames && kv.typeNames.has('String'))) &&
            !kv.strPattern)) {
          keyCoversArbitrary = true;
          break;
        }
      }
      if (!keyCoversArbitrary) return false;
    }
    const info = getRecArgTaintInfo();
    if (!hasOpaqueArg && !info.hasOpaqueCap) return false;
    const needLabels = info.needLabels;
    const commonSan = info.commonSan;
    const vars = D.disjunctVariants(cw);
    let hasCoveringOpaque = false;
    let hasObjectOrUntyped = false;
    for (let vi = 0; vi < vars.length; vi++) {
      const vv = vars[vi];
      if (!vv) continue;
      if (vv.kind === D.V.OBJECT ||
          (vv.kind === D.V.OPAQUE && (
            !vv.typeName || vv.typeName === 'Object' || vv.typeName === 'Array' ||
            (vv.typeNames && (vv.typeNames.has('Object') || vv.typeNames.has('Array')))
          ))) {
        hasObjectOrUntyped = true;
      }
      const coversStr = vv.kind === D.V.TOP || (vv.kind === D.V.OPAQUE && (
        !vv.typeName || vv.typeName === 'String' || (vv.typeNames && vv.typeNames.has('String'))
      ));
      if (!coversStr) continue;
      if (vv.sanitizedFor && vv.sanitizedFor.size > 0) {
        let sanCovered = !!(commonSan && commonSan.size >= vv.sanitizedFor.size);
        if (sanCovered) {
          for (const tk of vv.sanitizedFor) {
            if (!commonSan.has(tk)) { sanCovered = false; break; }
          }
        }
        if (!sanCovered) continue;
      }
      if (!needLabels || needLabels.size === 0) {
        hasCoveringOpaque = true;
        if (vv.kind === D.V.TOP || !vv.typeName) hasObjectOrUntyped = true;
        continue;
      }
      if (!vv.labels || vv.labels.size < needLabels.size) continue;
      let covers = true;
      for (const l of needLabels) if (!vv.labels.has(l)) { covers = false; break; }
      if (covers) {
        hasCoveringOpaque = true;
        if (vv.kind === D.V.TOP || !vv.typeName) hasObjectOrUntyped = true;
      }
    }
    return hasCoveringOpaque && hasObjectOrUntyped;
  };
  const isIntrinsicSiteAtFixpoint = (objId) =>
    typeof objId === 'string' && objId.startsWith('builtin:') && intrinsicAtFixpoint(objId);
  const scalarCoveredBySameFnAncestor = (slotIdx, cv) => {
    if (!isRecursive || !state || !state.callStack || !cv) return false;
    const isSym = isKnownSymbolVal(cv);
    if (!isSym && cv.kind !== D.V.CONCRETE) return false;
    const val = isSym ? null : cv.value;
    const t = isSym ? 'symbol' : typeof val;
    const capT = isSym ? 'Symbol' : (t === 'number' ? 'Number' : (t === 'string' ? 'String' : (t === 'boolean' ? 'Boolean' : null)));
    for (let si = 0; si < state.callStack.length; si++) {
      const sf = state.callStack[si];
      if (!sf || sf.funcId !== calleeFn.id) continue;
      const av = slotIdx === -1 ? sf.thisVal : (sf.argVals && slotIdx < sf.argVals.length ? sf.argVals[slotIdx] : null);
      if (!av || av.kind === D.V.BOTTOM) continue;
      const avs = D.disjunctVariants(av);
      for (let vi = 0; vi < avs.length; vi++) {
        const u = avs[vi];
        if (!u) continue;
        if (u.kind === D.V.TOP) return true;
        if (u.kind === D.V.OPAQUE) {
          if (isSym) {
            if (isKnownSymbolVal(u) && u.symbolName === cv.symbolName) return true;
            if ((!u.typeName && (!u.typeNames || u.typeNames.size === 0)) ||
                (!isKnownSymbolVal(u) && (u.typeName === 'Symbol' || (u.typeNames && u.typeNames.has('Symbol'))))) {
              return true;
            }
          } else if ((!u.typeName && (!u.typeNames || u.typeNames.size === 0)) ||
              (capT && (u.typeName === capT || (u.typeNames && u.typeNames.has(capT))))) {
            if (capT === 'String' && typeof val === 'string' && !cwKeyCouldMatchProp(u, val)) {
              continue;
            }
            return true;
          }
        } else if (!isSym && u.kind === D.V.INTERVAL && t === 'number' && !Number.isNaN(val) &&
            u.lo <= val && val <= u.hi && (!u.isInt || Number.isInteger(val))) {
          return true;
        } else if (!isSym && u.kind === D.V.ONE_OF && Array.isArray(u.values)) {
          for (let ki = 0; ki < u.values.length; ki++) {
            if (Object.is(u.values[ki], val)) return true;
          }
        }
      }
    }
    return false;
  };
  let calleeReadOnlyOnInputs = !!(calleeEff && !calleeEff.mutatesNonLocalHeap);
  if (calleeReadOnlyOnInputs && calleeEff.checkedReadonlyMethods && calleeEff.checkedReadonlyMethods.size > 0 &&
      ctx && ctx.tamper && ctx.tamper.methodNames && ctx.tamper.methodNames.size > 0) {
    for (const mn of calleeEff.checkedReadonlyMethods) {
      if (ctx.tamper.methodNames.has(mn)) { calleeReadOnlyOnInputs = false; break; }
    }
  }
  const _slotReadOnlyCache = new Map();
  const isSlotReadOnly = (slotIdx) => {
    if (calleeReadOnlyOnInputs) return true;
    if (typeof slotIdx !== 'number' || slotIdx < 0) return false;
    if (_slotReadOnlyCache.has(slotIdx)) return _slotReadOnlyCache.get(slotIdx);
    const ro = !canParamBeMutatedAtCall(ctx, state, calleeFn, calleeVariant || null, slotIdx, effArgsForCall);
    _slotReadOnlyCache.set(slotIdx, ro);
    return ro;
  };
  const isCleanBuiltinCell = (objId) => {
    if (typeof objId !== 'string' || (!objId.startsWith('builtin:') && !objId.startsWith('dom:global:'))) return false;
    if (!state || !state.heap) return true;
    const c = D.overlayGetRaw(state.heap, objId);
    if (!c) return true;
    if (c.protoUnknown || D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') ||
        D.cellMeta(c, 'widened') || D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'hasAccessor')) {
      return false;
    }
    if ((c.getters && Object.keys(c.getters).length > 0) ||
        (c.setters && Object.keys(c.setters).length > 0)) return false;
    if (c.fields) {
      for (const fk in c.fields) {
        if (fk !== 'constructor') return false;
      }
    }
    return true;
  };
  const isUntypedOpaque = (u) => !!(u && (u.kind === D.V.TOP || (u.kind === D.V.OPAQUE && !u.typeName)));
  const isSynthesizedProtoInDisj = (objId, hasOpaquePrim, hasUntypedOpq, slotIdx) => {
    if (!(activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg))) return false;
    if (typeof objId === 'string' && objId.startsWith('builtin:') && isCleanBuiltinCell(objId)) {
      if (calleeReadOnlyOnInputs) return true;
      if (objId === 'builtin:Function.prototype' && activeRecursiveSameFn && hasOpaqueArg && activeHasOpaqueArg) {
        return true;
      }
      if (hasOpaquePrim && objId !== 'builtin:Object.prototype' && isSlotReadOnly(slotIdx)) {
        return true;
      }
    }
    if (hasOpaquePrim && PRIM_WRAPPER_PROTOS.has(objId)) return true;
    if (hasUntypedOpq && typeof objId === 'string' && objId.startsWith('builtin:') &&
        objId.endsWith('.prototype') && objId !== 'builtin:Object.prototype' &&
        objId !== 'builtin:Array.prototype' &&
        (objId === 'builtin:Function.prototype' || isCleanBuiltinCell(objId))) {
      return true;
    }
    return false;
  };
  const isSameFnAncestorThisField = (objId) => {
    if (!objId || !state || !state.heap || !state.callStack || state.callStack.length === 0) return false;
    if (!(activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg))) return false;
    for (let si = state.callStack.length - 1; si >= 0; si--) {
      const sf = state.callStack[si];
      if (!sf || sf.funcId !== calleeFn.id || !sf.thisVal) continue;
      const tvs = D.disjunctVariants(sf.thisVal);
      for (let ti = 0; ti < tvs.length; ti++) {
        const tv = tvs[ti];
        if (!tv || tv.kind !== D.V.OBJECT || !tv.objId) continue;
        const tc = D.overlayGetRaw(state.heap, tv.objId);
        if (!tc || !tc.fields) continue;
        for (const fk in tc.fields) {
          const fv = tc.fields[fk];
          if (!fv || fv.kind === D.V.BOTTOM) continue;
          if (fv.kind === D.V.OBJECT && fv.objId === objId) return true;
          if (fv.kind === D.V.DISJUNCT && Array.isArray(fv.variants)) {
            for (let vi = 0; vi < fv.variants.length; vi++) {
              const vv = fv.variants[vi];
              if (vv && vv.kind === D.V.OBJECT && vv.objId === objId) return true;
            }
          }
        }
      }
    }
    return false;
  };
  const collectArgIdentity = (v, slotIdx) => {
    if (!v) return;
    collectFnIdsFromValue(v, argFnIds, false);
    if (v.kind === D.V.OBJECT && v.objId) {
      argObjIds.add(v.objId);
      const bs = baseObjSite(v.objId);
      if (bs) {
        argObjSites.add(bs);
        if (!isSynthesizedProtoInDisj(v.objId, false, false, slotIdx) &&
            !isSameFnAncestorThisField(v.objId) &&
            !isEmptyOrWidenedContainer(v.objId) && !isIntrinsicSiteAtFixpoint(v.objId)) nonEmptyArgObjSites.add(bs);
      }
    } else if (isKnownSymbolVal(v)) {
      if (!scalarCoveredBySameFnAncestor(slotIdx, v)) {
        argScalars.add('symbol:' + v.symbolName);
      }
    } else if (v.kind === D.V.CONCRETE && v.value !== undefined && v.value !== null) {
      if (!scalarCoveredBySameFnAncestor(slotIdx, v)) {
        argScalars.add(typeof v.value + ':' + String(v.value));
      }
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      let hasOpaquePrim = false;
      let hasUntypedOpq = false;
      for (let vi = 0; vi < v.variants.length; vi++) {
        const vv = v.variants[vi];
        if (vv && !isKnownSymbolVal(vv) && !isFiniteBoolTop(vv) && (vv.kind === D.V.TOP || vv.kind === D.V.OPAQUE)) {
          hasOpaquePrim = true;
          if (isUntypedOpaque(vv)) hasUntypedOpq = true;
        }
      }
      for (let vi = 0; vi < v.variants.length; vi++) {
        const vv = v.variants[vi];
        if (vv && vv.kind === D.V.OBJECT && vv.objId) {
          argObjIds.add(vv.objId);
          const bs = baseObjSite(vv.objId);
          if (bs) {
            argObjSites.add(bs);
            if (!isSynthesizedProtoInDisj(vv.objId, hasOpaquePrim, hasUntypedOpq, slotIdx) &&
                !isSameFnAncestorThisField(vv.objId) &&
                !isEmptyOrWidenedContainer(vv.objId) && !isIntrinsicSiteAtFixpoint(vv.objId)) {
              nonEmptyArgObjSites.add(bs);
            }
          }
        } else if (!hasOpaquePrim && isKnownSymbolVal(vv)) {
          if (!scalarCoveredBySameFnAncestor(slotIdx, vv)) {
            argScalars.add('symbol:' + vv.symbolName);
          }
        } else if (!hasOpaquePrim && vv && vv.kind === D.V.CONCRETE && vv.value !== undefined && vv.value !== null) {
          if (!scalarCoveredBySameFnAncestor(slotIdx, vv)) {
            argScalars.add(typeof vv.value + ':' + String(vv.value));
          }
        }
      }
    }
  };
  let argIntrinsicIds = null;
  let lazyIntrinsicThis = null;
  let lazyIntrinsicArgs = null;
  let lazyIntrinsicCaps = null;
  let collectIntrinsicIds = null;
  if (isRecursive) {
    argIntrinsicIds = new Set();
    const seenIntrinsicVals = new Map();
    const seenIntrinsicCells = new Set();
    collectIntrinsicIds = (v, allowClosureCell, closureDepth, prefix, inOpaqueDisj, inUntypedDisj, inObjProtoDisj, slotIdx) => {
      if (!v) return;
      const pfx = prefix || '';
      if (v.kind === D.V.OBJECT && typeof v.objId === 'string') {
        if (v.objId.startsWith('builtin:')) {
          if (!isSynthesizedProtoInDisj(v.objId, inOpaqueDisj, inUntypedDisj, slotIdx) && !intrinsicAtFixpoint(v.objId)) {
            argIntrinsicIds.add(pfx + v.objId);
          }
          return;
        }
        if (state && state.heap) {
          const cell = D.overlayGetRaw(state.heap, v.objId);
          if (cell && !cell.nullProto &&
              (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') &&
              !(calleeReadOnlyOnInputs && (activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg)) &&
                isCleanBuiltinCell('builtin:Object.prototype'))) {
            argIntrinsicIds.add('proto:Object.prototype');
          }
          if (allowClosureCell && cell && cell.kind === 'ClosureCell' && cell.fields && cell.fields.v) {
            const ck = pfx + '\0' + v.objId;
            if (!seenIntrinsicCells.has(ck)) {
              seenIntrinsicCells.add(ck);
              collectIntrinsicIds(cell.fields.v, true, closureDepth, pfx, inOpaqueDisj, inUntypedDisj, inObjProtoDisj, slotIdx);
            }
          }
        }
      } else if (v.kind === D.V.OPAQUE && v.typeName === 'GlobalObjectCtor') {
        const objProtoDone = intrinsicAtFixpoint('builtin:Object.prototype');
        const roCleanObjCtor = !!(calleeReadOnlyOnInputs &&
          (activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg)) &&
          isCleanBuiltinCell('builtin:Object.prototype') && isCleanBuiltinCell('dom:global:Object'));
        if (!roCleanObjCtor && !(objProtoDone && (inObjProtoDisj || isCleanBuiltinCell('dom:global:Object') || intrinsicAtFixpoint('dom:global:Object')))) {
          argIntrinsicIds.add(pfx + 'type:GlobalObjectCtor');
        }
      } else if (closureDepth > 0 && v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
        const vk = pfx + '\0' + (v.functionId || '') + '\0' + (v.fnCell || '');
        if (seenIntrinsicCells.has(vk)) return;
        seenIntrinsicCells.add(vk);
        for (let ci = 0; ci < v.captures.length; ci++) {
          const cap = v.captures[ci];
          if (!cap) continue;
          let cv = cap.value || null;
          if (cap.envCellId && cap.slotKey && state && state.heap) {
            const ec = D.overlayGetRaw(state.heap, cap.envCellId);
            if (ec && ec.fields && ec.fields[cap.slotKey] && ec.fields[cap.slotKey].kind !== D.V.BOTTOM) {
              cv = ec.fields[cap.slotKey];
            }
          }
          if (cv) {
            const slotTok = cap.slotKey ? ('cap[' + cap.slotKey + ']:') : ('cap[' + ci + ']:');
            collectIntrinsicIds(cv, true, closureDepth - 1, pfx + slotTok, false, false, false, -1);
          }
        }
      } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        const seenKey = pfx + '\0' + (slotIdx == null ? '' : slotIdx);
        let seenSet = seenIntrinsicVals.get(seenKey);
        if (!seenSet) { seenSet = new Set(); seenIntrinsicVals.set(seenKey, seenSet); }
        if (seenSet.has(v)) return;
        seenSet.add(v);
        let hasOpq = !!inOpaqueDisj;
        let hasUnt = !!inUntypedDisj;
        let hasObjProto = !!inObjProtoDisj;
        for (let vi = 0; vi < v.variants.length; vi++) {
          const vv = v.variants[vi];
          if (!vv) continue;
          if (vv.kind === D.V.TOP || (vv.kind === D.V.OPAQUE && !isFiniteBoolTop(vv))) {
            hasOpq = true;
            if (isUntypedOpaque(vv)) hasUnt = true;
          } else if (vv.kind === D.V.OBJECT && vv.objId === 'builtin:Object.prototype') {
            hasObjProto = true;
          }
        }
        for (let vi = 0; vi < v.variants.length; vi++) {
          collectIntrinsicIds(v.variants[vi], allowClosureCell, closureDepth, pfx, hasOpq, hasUnt, hasObjProto, slotIdx);
        }
      }
    };
  }
  if (calleeUsesThis && thisValue) {
    collectArgIdentity(thisValue, -1);
    if (collectIntrinsicIds) collectIntrinsicIds(thisValue, false, 1, '', false, false, false, -1);
    else if (mayContributeIntrinsicId(thisValue)) lazyIntrinsicThis = thisValue;
  }
  if (effArgsForCall) {
    for (let ai = 0; ai < effArgsForCall.length; ai++) {
      if (isArgDeadForRec(ai)) continue;
      const av = effArgsForCall[ai];
      collectArgIdentity(av, ai);
      if (collectIntrinsicIds) collectIntrinsicIds(av, false, 1, '', false, false, false, ai);
      else if (mayContributeIntrinsicId(av)) {
        if (!lazyIntrinsicArgs) lazyIntrinsicArgs = [];
        lazyIntrinsicArgs.push(av);
      }
    }
  }
  let capVals = null;
  if (closureCaptures && closureCaptures.length > 0) {
    for (let ci = 0; ci < closureCaptures.length; ci++) {
      const cap = closureCaptures[ci];
      if (!cap || cap.innerReg == null) continue;
      const capVal = D.getReg(calleeInit, cap.innerReg);
      if (capVal && capVal.kind !== D.V.BOTTOM) {
        if (!capVals) capVals = [];
        capVals.push(capVal);
      }
      collectFnIdsFromValue(capVal, capFnIds, true);
      if (collectIntrinsicIds) {
        const slotTok = cap.slotKey ? ('cap[' + cap.slotKey + ']:') : ('cap[' + ci + ']:');
        collectIntrinsicIds(capVal, true, 1, slotTok);
      } else if (mayContributeIntrinsicId(capVal)) {
        if (!lazyIntrinsicCaps) lazyIntrinsicCaps = [];
        const slotTok = cap.slotKey ? ('cap[' + cap.slotKey + ']:') : ('cap[' + ci + ']:');
        lazyIntrinsicCaps.push(slotTok, capVal);
      }
    }
  }
  let activeForInKey;
  if (precomputedForInKey !== undefined) {
    activeForInKey = (typeof precomputedForInKey === 'string' && !precomputedForInKey.startsWith('cs:'))
      ? precomputedForInKey
      : null;
  } else {
    const rawFk = (ctx && ctx.frame && typeof ctx.frame.activeForInKey === 'string') ? ctx.frame.activeForInKey : null;
    activeForInKey = (rawFk && !rawFk.startsWith('cs:')) ? rawFk : null;
    if (activeForInKey === null && state && state.callStack && state.callStack.length > 0) {
      const topFrame = state.callStack[state.callStack.length - 1];
      if (topFrame && typeof topFrame.forInKey === 'string' && !topFrame.forInKey.startsWith('cs:')) {
        activeForInKey = topFrame.forInKey;
      }
    }
  }
  const primOrArrRole = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return 0;
    const singleRole = (u) => {
      if (!u || u.kind === D.V.BOTTOM) return 0;
      if (u.kind === D.V.CONCRETE) {
        return (typeof u.value === 'string' || typeof u.value === 'number') ? 1 : 0;
      }
      if (u.kind === D.V.INTERVAL || u.kind === D.V.STR_PATTERN) return 1;
      if (u.kind === D.V.ONE_OF) return (u.typeName === 'string' || u.typeName === 'number') ? 1 : 0;
      if (u.kind === D.V.OBJECT && u.objId) {
        const c = D.overlayGetRaw(state.heap, u.objId);
        if (c && c.kind === 'Array') {
          if (D.cellMeta(c, 'widened')) return 0;
          const lv = c.fields && c.fields.length;
          if (lv && lv.kind === D.V.CONCRETE && lv.value === 0 &&
              !D.cellMeta(c, 'any') && !D.cellMeta(c, 'computedWrite')) {
            return 0;
          }
          return 2;
        }
        return 3;
      }
      if (u.kind === D.V.OPAQUE) {
        if (u.typeNames && u.typeNames.size > 1) {
          let allPrim = true;
          for (const tn of u.typeNames) {
            if (tn !== 'String' && tn !== 'Number') { allPrim = false; break; }
          }
          return allPrim ? 1 : 0;
        }
        if (u.typeName === 'String' || u.typeName === 'Number') return 1;
        if (u.typeName === 'Array' && !u.jsonDecoded && !u.jsonOrProto) {
          const recIds = ctx && ctx.alloc && ctx.alloc.recCutoffAssumptionIds;
          if (recIds && recIds.size > 0 && Array.isArray(u.assumptionIds) &&
              u.assumptionIds.some(aid => recIds.has(aid))) {
            return 0;
          }
          return 2;
        }
      }
      return 0;
    };
    if (v.kind !== D.V.DISJUNCT || !Array.isArray(v.variants)) return singleRole(v);
    let sawArr = false;
    let sawPrim = false;
    let sawObj = false;
    let sawOther = false;
    for (let vi = 0; vi < v.variants.length; vi++) {
      const r = singleRole(v.variants[vi]);
      if (r === 2) sawArr = true;
      else if (r === 1) sawPrim = true;
      else if (r === 3) sawObj = true;
      else sawOther = true;
    }
    if (sawArr) return 2;
    if (sawObj && !sawPrim && !sawOther) return 3;
    if (sawPrim && !sawObj && !sawOther) return 1;
    return 0;
  };
  const argPrimArrRoles = effArgsForCall ? effArgsForCall.map((v, ai) => isArgDeadForRec(ai) ? 0 : primOrArrRole(v)) : null;
  // Well-founded concrete receiver-state progress across recursive method calls
  // (e.g. `lexer.lex()` mutating `this._input` or `this.conditionStack` before
  // tail-recursing `this.lex()` with zero arguments):
  //   1. Strict decrease below the minimum across all same-fn ancestor frames
  //      of a concrete string field length or non-negative integer field (well-founded in N);
  //   2. A concrete scalar or array-top field on `this` taking a value unseen in
  //      any same-fn ancestor that is an own key of a frozen finite table on `this`
  //      in `activeRootHeap` (finite by Pigeonhole Principle);
  //   3. Single-step concrete scalar/array-top change on the first recursive
  //      re-entry (`!activeRecursiveSameFn`, exact OO dual of `capScalarMap`).
  let hasFreshThisProgress = false;
  let thisProgressKey = null;
  let hasCurThisSnap = false;
  const thisEntryHeap = (calleeUsesThis && thisValue && thisValue.kind === D.V.OBJECT &&
      thisValue.objId && !hasOpaqueArg && state && state.heap)
    ? D.overlayFreeze(D.overlayWithoutReadLog(state.heap))
    : null;
  if (isRecursive && thisEntryHeap) {
    const thisOid = thisValue.objId;
    const extractConcreteThisState = (h) => {
      const c = D.overlayGetRaw(h, thisOid);
      if (!c || c.kind === 'Proxy' || !c.fields ||
          D.cellMeta(c, 'widened') || D.cellMeta(c, 'computedWrite') ||
          D.cellMeta(c, 'any') || D.cellMeta(c, 'opaqueSource')) {
        return null;
      }
      const scalars = new Map();
      const arrTops = new Map();
      for (const fk in c.fields) {
        const fv = c.fields[fk];
        if (!fv) continue;
        if (fv.kind === D.V.CONCRETE &&
            (typeof fv.value === 'string' || typeof fv.value === 'number' || typeof fv.value === 'boolean')) {
          scalars.set(fk, fv.value);
        } else if (fv.kind === D.V.OBJECT && fv.objId) {
          const ac = D.overlayGetRaw(h, fv.objId);
          if (ac && ac.kind === 'Array' && ac.fields &&
              !D.cellMeta(ac, 'widened') && !D.cellMeta(ac, 'computedWrite') && !D.cellMeta(ac, 'any')) {
            const lv = ac.fields.length;
            if (lv && lv.kind === D.V.CONCRETE && typeof lv.value === 'number' &&
                Number.isInteger(lv.value) && lv.value >= 1) {
              const tv = ac.fields[String(lv.value - 1)];
              if (tv && tv.kind === D.V.CONCRETE &&
                  (typeof tv.value === 'string' || typeof tv.value === 'number')) {
                arrTops.set(fk, tv.value);
              }
            }
          }
        }
      }
      return { scalars, arrTops };
    };
    const ancSnaps = [];
    for (let si = 0; si < state.callStack.length; si++) {
      const sf = state.callStack[si];
      if (!sf || sf.funcId !== calleeFn.id) continue;
      if (!sf.thisVal || sf.thisVal.kind !== D.V.OBJECT || sf.thisVal.objId !== thisOid || !sf.thisEntryHeap) continue;
      const snap = extractConcreteThisState(sf.thisEntryHeap);
      if (snap) ancSnaps.push(snap);
    }
    const curSnap = ancSnaps.length > 0 ? extractConcreteThisState(thisEntryHeap) : null;
    if (curSnap) {
      hasCurThisSnap = curSnap.scalars.size > 0 || curSnap.arrTops.size > 0;
      // Rule 1: strict decrease below minimum ancestor string length or non-neg integer.
      for (const [fk, cv] of curSnap.scalars) {
        if (typeof cv === 'string') {
          let minLen = Infinity;
          for (let ai = 0; ai < ancSnaps.length; ai++) {
            const av = ancSnaps[ai].scalars.get(fk);
            if (typeof av === 'string' && av.length < minLen) minLen = av.length;
          }
          if (minLen < Infinity && cv.length < minLen) {
            hasFreshThisProgress = true;
            thisProgressKey = 'str:' + fk + ':' + cv.length;
            break;
          }
        } else if (typeof cv === 'number' && Number.isInteger(cv) && cv >= 0) {
          let minVal = Infinity;
          for (let ai = 0; ai < ancSnaps.length; ai++) {
            const av = ancSnaps[ai].scalars.get(fk);
            if (typeof av === 'number' && Number.isInteger(av) && av >= 0 && av < minVal) minVal = av;
          }
          if (minVal < Infinity && cv < minVal) {
            hasFreshThisProgress = true;
            thisProgressKey = 'num:' + fk + ':' + cv;
            break;
          }
        }
      }
      // Rule 2: fresh key of a frozen finite table on `this` in `activeRootHeap`.
      if (!hasFreshThisProgress && activeRootHeap) {
        const rootCell = D.overlayGetRaw(activeRootHeap, thisOid);
        let finiteTableKeySet = null;
        if (rootCell && rootCell.fields) {
          for (const tfk in rootCell.fields) {
            const tfv = rootCell.fields[tfk];
            if (!tfv || tfv.kind !== D.V.OBJECT || !tfv.objId) continue;
            const tc = D.overlayGetRaw(activeRootHeap, tfv.objId);
            if (!tc || (tc.kind !== 'Object' && tc.kind !== 'object') || !tc.fields ||
                D.cellMeta(tc, 'widened') || D.cellMeta(tc, 'computedWrite') ||
                D.cellMeta(tc, 'any') || D.cellMeta(tc, 'opaqueSource')) continue;
            for (const tk in tc.fields) {
              if (!finiteTableKeySet) finiteTableKeySet = new Set();
              finiteTableKeySet.add(tk);
            }
          }
        }
        if (finiteTableKeySet && finiteTableKeySet.size > 0) {
          const checkMap = (mapKey, curMap, pickAnc) => {
            for (const [fk, cv] of curMap) {
              if (typeof cv !== 'string' && typeof cv !== 'number') continue;
              const ks = String(cv);
              if (!finiteTableKeySet.has(ks)) continue;
              let seenInAnc = false;
              for (let ai = 0; ai < ancSnaps.length; ai++) {
                if (Object.is(pickAnc(ancSnaps[ai]).get(fk), cv)) { seenInAnc = true; break; }
              }
              if (!seenInAnc) {
                if (parentRootHeapUsedFns) {
                  parentRootHeapUsedFns.add(calleeFn.id);
                  parentRootHeapUsedFns.add('full:' + calleeFn.id);
                }
                hasFreshThisProgress = true;
                thisProgressKey = mapKey + ':' + fk + ':' + ks;
                return true;
              }
            }
            return false;
          };
          checkMap('atbl', curSnap.arrTops, s => s.arrTops) ||
            checkMap('stbl', curSnap.scalars, s => s.scalars);
        }
      }
      // Rule 3: first recursive re-entry single-step concrete scalar/array-top change.
      if (!hasFreshThisProgress && !activeRecursiveSameFn) {
        const prevSnap = ancSnaps[ancSnaps.length - 1];
        for (const [fk, cv] of curSnap.arrTops) {
          if (prevSnap.arrTops.has(fk) && !Object.is(prevSnap.arrTops.get(fk), cv)) {
            hasFreshThisProgress = true;
            thisProgressKey = 'a1:' + fk + ':' + String(cv);
            break;
          }
        }
        if (!hasFreshThisProgress) {
          for (const [fk, cv] of curSnap.scalars) {
            if (prevSnap.scalars.has(fk) && !Object.is(prevSnap.scalars.get(fk), cv)) {
              hasFreshThisProgress = true;
              thisProgressKey = 's1:' + fk + ':' + typeof cv + ':' + String(cv);
              break;
            }
          }
        }
      }
    }
  }
  const argFnPart = argFnIds.size > 0 ? Array.from(argFnIds).sort().join(',') : '';
  const capFnPart = capFnIds.size > 0 ? Array.from(capFnIds).sort().join(',') : '';
  const argFnKey = capFnPart ? (argFnPart + '|c:' + capFnPart) : argFnPart;
  let argBoolKey = '';
  if (effArgsForCall && effArgsForCall.length > 0) {
    const bParts = [];
    const lim = calleeFn.params ? Math.min(effArgsForCall.length, calleeFn.params.length) : effArgsForCall.length;
    for (let i = 0; i < lim; i++) {
      if (isArgDeadForRec(i)) continue;
      const av = effArgsForCall[i];
      if (av && av.kind === D.V.CONCRETE && typeof av.value === 'boolean') {
        bParts.push(i + '=' + (av.value ? '1' : '0'));
      }
    }
    if (bParts.length > 0) argBoolKey = bParts.join(',');
  }
  const recMemberKey = argBoolKey
    ? (calleeFn.id + '|' + argFnKey + '|b:' + argBoolKey)
    : (calleeFn.id + '|' + argFnKey);
  const existingRecRoot = isRecursive
    ? findOutermostRecFixpointFrame(state.callStack, calleeFn.id, argFnIds, argFnKey, capFnIds, argBoolKey, false)
    : null;
  const cutoffRecRoot = isRecursive
    ? (existingRecRoot || findOutermostRecFixpointFrame(state.callStack, calleeFn.id, argFnIds, argFnKey, capFnIds, argBoolKey, true))
    : null;
  const enclosingSccHead = !existingRecRoot ? findEnclosingSccHead(state.callStack, recMemberKey) : null;
  const entryHeapSnap = (!isRecursive && state && state.heap) ? D.overlayFreeze(state.heap) : null;
  const hasLazyIntrinsicInputs = !isRecursive && !!(lazyIntrinsicThis || lazyIntrinsicArgs || lazyIntrinsicCaps);
  let structFpInputs = null;
  if ((recFp && (recFp.indexOf(':F[') >= 0 || recFp.indexOf(':WF[') >= 0 || recFp.indexOf('#H:') >= 0)) ||
      (recParamsFp && (recParamsFp.indexOf(':F[') >= 0 || recParamsFp.indexOf(':WF[') >= 0 || recParamsFp.indexOf('#H:') >= 0))) {
    const paramCount = calleeFn.params ? calleeFn.params.length : 0;
    let sfParamVals = null;
    if (calleeFn.params) {
      sfParamVals = new Array(paramCount);
      for (let i = 0; i < paramCount; i++) {
        sfParamVals[i] = (staticUsedParams && i < staticUsedParams.length && !staticUsedParams[i])
          ? false
          : D.getReg(calleeInit, calleeFn.params[i]);
      }
    }
    const usesExtraArgs = !!(calleeFn && (calleeFn.usesArguments || calleeFn.hasDirectEval || calleeFn.restParamIndex != null));
    const sfExtraArgs = (usesExtraArgs && effArgsForCall && effArgsForCall.length > paramCount)
      ? effArgsForCall.slice(paramCount)
      : null;
    let sfCapVals = null;
    if (closureCaptures && closureCaptures.length > 0) {
      sfCapVals = [];
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const c = closureCaptures[ci];
        if (!c) continue;
        sfCapVals.push(c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : null);
      }
    }
    structFpInputs = {
      paramVals: sfParamVals,
      extraArgs: sfExtraArgs,
      capVals: sfCapVals,
      thisVal: thisValue || null,
    };
  }
  const fluentReturnThis = !!(
    calleeEff.returnsOnlyThis && !calleeEff.observesThis &&
    !calleeFn.hasDirectEval && !calleeFn.isArrow && !calleeFn.isAsync && !calleeFn.isGenerator &&
    calleeFn.thisReg == null && !calleeFn.hasExplicitSuper
  );
  const effUsesThis = !!(calleeEff.usesThis && !fluentReturnThis);
  let argArrMeasures = null;
  if (effArgsForCall && effArgsForCall.length > 0 && state && state.heap) {
    for (let ai = 0; ai < effArgsForCall.length; ai++) {
      if (isArgDeadForRec(ai)) continue;
      const av = effArgsForCall[ai];
      if (!av || av.kind !== D.V.OBJECT || !av.objId) continue;
      const ac = D.overlayGetRaw(state.heap, av.objId);
      if (!ac || ac.kind !== 'Array' || !ac.fields) continue;
      if (D.cellMeta(ac, 'widened') || D.cellMeta(ac, 'any') ||
          D.cellMeta(ac, 'computedWrite') || D.cellMeta(ac, 'opaqueSource')) {
        continue;
      }
      const lv = ac.fields.length;
      const len = (lv && lv.kind === D.V.CONCRETE && typeof lv.value === 'number' &&
          Number.isInteger(lv.value) && lv.value >= 0 && lv.value <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS)
        ? lv.value : null;
      let elem0Strs = null;
      let elem0MaxLen = 0;
      const e0 = ac.fields['0'];
      if (e0 && e0.kind === D.V.CONCRETE && typeof e0.value === 'string' &&
          e0.value.length <= BOUNDS.CONCRETE_STRING_FOLD_LIMIT) {
        elem0Strs = [e0.value];
        elem0MaxLen = e0.value.length;
      } else if (e0 && e0.kind === D.V.ONE_OF && e0.typeName === 'string' &&
          Array.isArray(e0.values) && e0.values.length > 0) {
        let ok = true;
        let ml = 0;
        for (let ei = 0; ei < e0.values.length; ei++) {
          const sv = e0.values[ei];
          if (typeof sv !== 'string' || sv.length > BOUNDS.CONCRETE_STRING_FOLD_LIMIT) { ok = false; break; }
          if (sv.length > ml) ml = sv.length;
        }
        if (ok) { elem0Strs = e0.values; elem0MaxLen = ml; }
      }
      if (len !== null || elem0Strs !== null) {
        if (!argArrMeasures) argArrMeasures = new Map();
        argArrMeasures.set(ai, { len, elem0Strs, elem0MaxLen });
      }
    }
  }
  const recursionFrame = {
    _frameId: (ctx.epochs.recFrameId = (ctx.epochs.recFrameId || 0) + 1),
    funcId: calleeFn.id,
    argsFp: recFp,
    recFp,
    recParamsFp,
    _structFpInputs: structFpInputs,
    isRecursive,
    inLoop: !!(ctx && ctx.step.inLoopBlock) ||
      (state.callStack.length > 0 && !!state.callStack[state.callStack.length - 1].inLoop),
    widenedRec: prevRecFrame !== null,
    callSiteId: instr._id,
    forInKey: activeForInKey,
    finiteTableKey: finiteTableKey || null,
    objCtx,
    hasOpaqueArg,
    concreteArgsKey: concParts.join(','),
    argPrimArrRoles,
    argObjIds,
    argObjSites,
    nonEmptyArgObjSites,
    argArrMeasures,
    argIntrinsicIds: isRecursive ? argIntrinsicIds : (hasLazyIntrinsicInputs ? null : EMPTY_INTRINSIC_SET),
    argScalars,
    argFnIds,
    argHasCallable,
    argFnKey,
    argBoolKey,
    capFnIds,
    capScalarMap,
    hasFreshCapScalar,
    hasFreshWidenedScalar: !!hasFreshWidenedScalar,
    hasFreshThisProgress,
    multiAncSensitive: !!(hasCurThisSnap || (capScalarMap && capScalarMap.size > 0) || argArrMeasures),
    thisProgressKey,
    thisEntryHeap,
    argVals: effArgsForCall ? effArgsForCall.slice() : [],
    thisVal: thisValue || null,
    capVals,
    usesThis: effUsesThis,
    argFieldTags: (isRecursive && argObjIds.size > 0 && state && state.heap)
      ? D.extractFrameFieldTags({
          usesThis: effUsesThis,
          thisVal: thisValue || null,
          argVals: effArgsForCall || [],
        }, state.heap)
      : null,
    rootHeap: entryHeapSnap,
    recFixpoint: (!existingRecRoot && !enclosingSccHead && !calleeFn.isAsync && !calleeFn.isGenerator) ? {
      pass: 1,
      topFallback: false,
      widenState: { keyGrownOids: new Set(), symKeyGrownParams: new Set() },
      sccWidenStates: null,
      cutoffHit: false,
      cutoffCount: 0,
      obsCount: 0,
      cutoffUsedRet: false,
      cutoffUsedArgObj: false,
      summary: null,
      obs: createRecPassObs(),
      passCache: new Map(),
      promotableEntries: null,
      sccMembers: null,
      sccSummaries: null,
      sccObs: null,
      sccMemberAddedThisPass: false,
      delegatedTo: null,
      delegatedMemberKey: null,
      passCutoffSubsumeOk: true,
      passCutoffMutatedKeys: null,
      headFrame: null,
    } : null,
  };
  if (hasLazyIntrinsicInputs) {
    let cachedIntrinsicIds = null;
    Object.defineProperty(recursionFrame, 'argIntrinsicIds', {
      enumerable: true,
      configurable: false,
      get() {
        if (cachedIntrinsicIds === null) {
          cachedIntrinsicIds = computeNonRecArgIntrinsicIds(
            entryHeapSnap, lazyIntrinsicThis, lazyIntrinsicArgs, lazyIntrinsicCaps
          );
        }
        return cachedIntrinsicIds;
      },
    });
  }
  if (recursionFrame.recFixpoint) recursionFrame.recFixpoint.headFrame = recursionFrame;
  return { activeForInKey, argObjIds, cutoffRecRoot, enclosingSccHead, existingRecRoot, recFp, recFpParts, recMemberKey, recursionFrame };
}

module.exports = { buildRecursionFrame };
