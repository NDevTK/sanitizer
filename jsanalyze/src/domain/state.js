// domain/state.js — Abstract State construction, path-condition SMT algebra,
// state-level join/widen/leq, variant merging, and live-state subsumption.
//
// Pure functions; strictly iterative; zero catch clauses.

'use strict';

const {
  trieGet,
  trieForEachDiff,
  overlayEmpty,
  overlayFreeze,
  overlayChild,
  flushMutableOverlayInPlace,
  overlayToTrie,
  overlayGet,
  overlayGetRaw,
  overlayWithReadLog,
  overlaySet,
  overlayMergeMap,
  overlaysDelta,
} = require('./hamt.js');

const {
  V,
  labelsEqual,
  formulaHasSym,
  allTypeNames,
} = require('./product.js');

const {
  CELL_VALUE_MAPS,
  cellProtosEqual,
  isDomCellKey,
  cloneHeapCell,
  joinObject,
  objectCellLeq,
  valueEquivalentForMerge,
  valueMapEquivalentForMerge,
} = require('./heap.js');

const SMT = require('../smt.js');
const { bottom, join, widen, leq } = require('./value.js');

const EMPTY_EFFECTS = Object.freeze([]);
const EMPTY_ASSUMPTION_IDS = Object.freeze([]);
const EMPTY_CALL_STACK = Object.freeze([]);
const EMPTY_THROWS = Object.freeze({
  pending: null,
  definite: false,
  may: false,
});
const EPOCH_TOP = '*';
const MAX_EPOCH_SET = 16;
const GATHER_OPTS = Object.freeze({ preferSymbolic: true });

// --- State construction & updates -----------------------------------------

function createState() {
  return Object.freeze({
    regs: overlayEmpty(),
    heap: overlayEmpty(),
    path: null,
    effects: EMPTY_EFFECTS,
    assumptionIds: EMPTY_ASSUMPTION_IDS,
    callStack: EMPTY_CALL_STACK,
    throws: EMPTY_THROWS,
    mutationEpoch: null,
    _frozen: true,
  });
}

function withHeap(state, newHeap) {
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: overlayFreeze(newHeap),
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    _frozen: true,
  });
}

function withPath(state, newPath) {
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: overlayFreeze(state.heap),
    path: newPath || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    _frozen: true,
  });
}

function pushCallStack(state, frame) {
  const next = state.callStack.concat([Object.freeze(frame)]);
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: overlayFreeze(state.heap),
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: Object.freeze(next),
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    _frozen: true,
  });
}

// D7 recursion guard: true iff any frame on the call stack cycles on
// `(funcId, recFp/argsFp)`, widened recursive params, opaque call-site, or
// heap-graph allocation-site cycle.
function callStackContains(state, frame) {
  if (!state.callStack || state.callStack.length === 0) return false;
  const fRec = frame.recFp || frame.argsFp;
  let seenSameFn = false;
  let seenRecursiveSameFn = false;
  let ancestorObjIds = null;
  let ancestorObjSites = null;
  let ancestorScalars = null;
  for (let idx = 0; idx < state.callStack.length; idx++) {
    const f = state.callStack[idx];
    if (f.funcId !== frame.funcId) continue;
    seenSameFn = true;
    if (f.isRecursive) seenRecursiveSameFn = true;
    if ((f.recFp || f.argsFp) === fRec) return true;
    if (frame.widenedRec && f.widenedRec &&
        frame.recParamsFp != null && f.recParamsFp === frame.recParamsFp) {
      return true;
    }
    if (frame.callSiteId != null && f.callSiteId === frame.callSiteId &&
        frame.hasOpaqueArg && f.hasOpaqueArg &&
        frame.concreteArgsKey === f.concreteArgsKey) {
      return true;
    }
    if (f.argObjIds) {
      if (!ancestorObjIds) ancestorObjIds = new Set();
      for (const id of f.argObjIds) ancestorObjIds.add(id);
    }
    if (f.argObjSites) {
      if (!ancestorObjSites) ancestorObjSites = new Set();
      for (const s of f.argObjSites) ancestorObjSites.add(s);
    }
    if (f.argScalars) {
      if (!ancestorScalars) ancestorScalars = new Set();
      for (const s of f.argScalars) ancestorScalars.add(s);
    }
  }
  if (seenSameFn && frame.argObjIds && frame.argObjIds.size > 0 && ancestorObjIds) {
    let hasFreshObj = false;
    for (const id of frame.argObjIds) {
      if (!ancestorObjIds.has(id)) { hasFreshObj = true; break; }
    }
    if (hasFreshObj && seenRecursiveSameFn && frame.argObjSites && frame.argObjSites.size > 0 && ancestorObjSites) {
      let hasFreshSite = false;
      for (const s of frame.argObjSites) {
        if (!ancestorObjSites.has(s)) { hasFreshSite = true; break; }
      }
      if (!hasFreshSite) hasFreshObj = false;
    }
    if (!hasFreshObj) {
      let hasFreshScalar = false;
      if (frame.argScalars && frame.argScalars.size > 0) {
        for (const s of frame.argScalars) {
          if (!ancestorScalars || !ancestorScalars.has(s)) { hasFreshScalar = true; break; }
        }
      }
      if (!hasFreshScalar) return true;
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
  return Object.freeze({
    regs: overlayEmpty(),
    heap: sharedHeap,
    path: null,
    effects: EMPTY_EFFECTS,
    assumptionIds: EMPTY_ASSUMPTION_IDS,
    callStack: (callerState && callerState.callStack) || EMPTY_CALL_STACK,
    throws: EMPTY_THROWS,
    mutationEpoch: null,
    _frozen: true,
  });
}

function setReg(state, register, value) {
  if (!register) return state;
  if (!state._frozen) {
    state.regs.own.set(register, value);
    return state;
  }
  const newRegs = overlaySet(state.regs, register, value);
  return Object.freeze({
    regs: newRegs,
    heap: state.heap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    _frozen: true,
  });
}

function getReg(state, register) {
  if (!register) return bottom();
  return overlayGet(state.regs, register) || bottom();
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
  return Object.freeze({
    regs: state.regs,
    heap: state.heap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: t,
    mutationEpoch: state.mutationEpoch || null,
    _frozen: true,
  });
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
  return Object.freeze({
    regs: state.regs,
    heap: state.heap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: next,
    _frozen: true,
  });
}

// Create a mutable working copy of `state`. Intra-block writes land in small
// mutable `own` Maps layered over the frozen HAMT roots and flush on `freezeState`.
function unfreezeState(state) {
  return {
    regs: overlayChild(state.regs),
    heap: overlayChild(state.heap),
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    _frozen: false,
  };
}

function freezeState(state) {
  if (state._frozen) return state;
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: overlayFreeze(state.heap),
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    _frozen: true,
  });
}

// Derive a frozen State preserving all canonical fields with selective overrides
// (and optional `_fromBlock` worklist tag).
function deriveState(state, patch) {
  const out = {
    regs: patch && patch.regs !== undefined ? overlayFreeze(patch.regs) : overlayFreeze(state.regs),
    heap: patch && patch.heap !== undefined ? overlayFreeze(patch.heap) : overlayFreeze(state.heap),
    path: patch && patch.path !== undefined ? (patch.path || null) : (state.path || null),
    effects: patch && patch.effects !== undefined ? patch.effects : (state.effects || EMPTY_EFFECTS),
    assumptionIds: patch && patch.assumptionIds !== undefined ? patch.assumptionIds : state.assumptionIds,
    callStack: patch && patch.callStack !== undefined ? patch.callStack : state.callStack,
    throws: patch && patch.throws !== undefined ? (patch.throws || EMPTY_THROWS) : (state.throws || EMPTY_THROWS),
    mutationEpoch: patch && patch.mutationEpoch !== undefined ? (patch.mutationEpoch || null) : (state.mutationEpoch || null),
    _frozen: true,
  };
  if (patch && Object.prototype.hasOwnProperty.call(patch, '_fromBlock')) {
    out._fromBlock = patch._fromBlock;
  } else if (Object.prototype.hasOwnProperty.call(state, '_fromBlock')) {
    out._fromBlock = state._fromBlock;
  }
  return Object.freeze(out);
}

// --- Path-condition SMT algebra -------------------------------------------

// Iteratively decompose a Bool SMT s-expression into its top-level conjuncts
// (flattening `(and A B)`). Respects string literals and pipe-quoted symbols.
function splitTopConjuncts(expr) {
  const result = [];
  const stack = [expr];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || !cur.startsWith('(and ') || cur[cur.length - 1] !== ')') {
      result.push(cur);
      continue;
    }
    const parts = [];
    let i = 5;
    const end = cur.length - 1;
    while (i < end) {
      while (i < end && cur[i] === ' ') i++;
      if (i >= end) break;
      const start = i;
      if (cur[i] === '(') {
        let depth = 0;
        let inStr = false;
        let inPipe = false;
        while (i < end) {
          const ch = cur[i];
          if (inStr) {
            if (ch === '"') {
              if (i + 1 < end && cur[i + 1] === '"') { i += 2; continue; }
              inStr = false;
            }
          } else if (inPipe) {
            if (ch === '|') inPipe = false;
          } else if (ch === '"') {
            inStr = true;
          } else if (ch === '|') {
            inPipe = true;
          } else if (ch === '(') {
            depth++;
          } else if (ch === ')') {
            depth--;
            if (depth === 0) { i++; break; }
          }
          i++;
        }
      } else {
        while (i < end && cur[i] !== ' ') i++;
      }
      parts.push(cur.slice(start, i));
    }
    if (parts.length < 2) {
      result.push(cur);
    } else {
      for (let p = parts.length - 1; p >= 0; p--) stack.push(parts[p]);
    }
  }
  return result;
}

function filterSortsForExpr(sourceSorts, expr) {
  const out = Object.create(null);
  if (!sourceSorts) return out;
  for (const k in sourceSorts) {
    if (expr.indexOf(SMT._internals.quoteName(k)) !== -1) {
      out[k] = sourceSorts[k];
    }
  }
  return out;
}

function buildConjunction(conjuncts, sourceSorts) {
  if (conjuncts.length === 0) return null;
  let expr = conjuncts[0];
  for (let i = 1; i < conjuncts.length; i++) {
    expr = '(and ' + expr + ' ' + conjuncts[i] + ')';
  }
  return {
    expr,
    sorts: filterSortsForExpr(sourceSorts, expr),
    isBool: true,
  };
}

function joinPaths(a, b) {
  if (a == null || b == null) return null;
  if (a === b || a.expr === b.expr) return a;
  if (!a.incompatible && !b.incompatible) {
    const ca = splitTopConjuncts(a.expr);
    const cb = splitTopConjuncts(b.expr);
    const cbSet = new Set(cb);
    if (ca.every(c => cbSet.has(c))) return a;
    const caSet = new Set(ca);
    if (cb.every(c => caSet.has(c))) return b;

    const common = [];
    const seenCommon = new Set();
    for (let i = 0; i < ca.length; i++) {
      if (cbSet.has(ca[i]) && !seenCommon.has(ca[i])) {
        seenCommon.add(ca[i]);
        common.push(ca[i]);
      }
    }
    if (common.length > 0) {
      const remA = ca.filter(c => !seenCommon.has(c));
      const remB = cb.filter(c => !seenCommon.has(c));
      const commonF = buildConjunction(common, a.sorts);
      if (remA.length === 0 || remB.length === 0) return commonF;
      const fa = buildConjunction(remA, a.sorts);
      const fb = buildConjunction(remB, b.sorts);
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
  if (a === b || a.expr === b.expr) return a;
  if (a.incompatible || b.incompatible) return null;
  const ca = splitTopConjuncts(a.expr);
  const cb = splitTopConjuncts(b.expr);
  const cbSet = new Set(cb);
  const seen = new Set();
  const common = [];
  for (let i = 0; i < ca.length; i++) {
    const c = ca[i];
    if (cbSet.has(c) && !seen.has(c)) {
      seen.add(c);
      common.push(c);
    }
  }
  if (common.length === 0) return null;
  let expr = common[0];
  for (let i = 1; i < common.length; i++) {
    expr = '(and ' + expr + ' ' + common[i] + ')';
  }
  if (expr === a.expr) return a;
  if (expr === b.expr) return b;
  return {
    expr,
    sorts: filterSortsForExpr(a.sorts, expr),
    isBool: true,
  };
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
  const definite = !!(ta.definite || tb.definite);
  const may = !!(ta.may || tb.may);
  if (pending === ta.pending && definite === ta.definite && may === ta.may) return ta;
  if (pending === tb.pending && definite === tb.definite && may === tb.may) return tb;
  if (!pending && !definite && !may) return EMPTY_THROWS;
  return Object.freeze({ pending, definite, may });
}

function throwsLeq(a, b, db) {
  const ta = a || EMPTY_THROWS;
  const tb = b || EMPTY_THROWS;
  if (ta === tb) return true;
  if (ta.definite && !tb.definite) return false;
  if (ta.may && !tb.may) return false;
  if (ta.pending && ta.pending.kind !== V.BOTTOM) {
    if (!tb.pending || tb.pending.kind === V.BOTTOM) return false;
    if (!leq(ta.pending, tb.pending, db)) return false;
  }
  return true;
}

function throwsSubsume(bigger, smaller, db) {
  const tb = bigger || EMPTY_THROWS;
  const ts = smaller || EMPTY_THROWS;
  if (ts === tb) return true;
  if (ts.definite && !tb.definite) return false;
  if (ts.may && !tb.may) return false;
  if (ts.pending && ts.pending.kind !== V.BOTTOM) {
    if (!tb.pending || tb.pending.kind === V.BOTTOM) return false;
    if (!leq(ts.pending, tb.pending, db)) return false;
    if (!valuePreservesOpaqueTypes(ts.pending, tb.pending)) return false;
    if (!valuePreservesSymFormula(ts.pending, tb.pending)) return false;
  }
  return true;
}

function joinStatesCore(a, b, combine, opts) {
  const isWidening = combine === widen;
  const db = (opts && (opts.typeDB || opts.db)) || null;

  const liveRegs = opts && opts.liveRegs ? opts.liveRegs : null;
  let newRegs = overlayFreeze(a.regs);
  if (a.regs !== b.regs) {
    let newRegsOwn = null;
    if (liveRegs) {
      const ta = overlayToTrie(a.regs);
      const tb = overlayToTrie(b.regs);
      if (ta !== tb) {
        if (liveRegs.size > 12) {
          trieForEachDiff(ta, tb, (name, rawA, rawB) => {
            if (!liveRegs.has(name)) return true;
            const va = rawA || bottom();
            const vb = rawB || bottom();
            if (va === vb) return true;
            const joined = isWidening ? widen(va, vb, db) : combine(va, vb, db);
            if (joined !== va) {
              if (!newRegsOwn) newRegsOwn = new Map();
              newRegsOwn.set(name, joined);
            }
            return true;
          });
        } else {
          for (const name of liveRegs) {
            const va = trieGet(ta, name) || bottom();
            const vb = trieGet(tb, name) || bottom();
            if (va === vb) continue;
            const joined = isWidening ? widen(va, vb, db) : combine(va, vb, db);
            if (joined !== va) {
              if (!newRegsOwn) newRegsOwn = new Map();
              newRegsOwn.set(name, joined);
            }
          }
        }
      }
    } else {
      const regsDelta = overlaysDelta(a.regs, b.regs);
      for (const name of regsDelta.keys) {
        const va = overlayGet(a.regs, name) || bottom();
        const vb = overlayGet(b.regs, name) || bottom();
        const joined = isWidening ? widen(va, vb, db) : combine(va, vb, db);
        if (joined !== va) {
          if (!newRegsOwn) newRegsOwn = new Map();
          newRegsOwn.set(name, joined);
        }
      }
    }
    if (newRegsOwn) newRegs = overlayMergeMap(newRegs, newRegsOwn);
  }

  let newHeap = overlayFreeze(a.heap);
  if (a.heap !== b.heap) {
    const heapDelta = overlaysDelta(a.heap, b.heap);
    let newHeapOwn = null;
    for (const id of heapDelta.keys) {
      const oa = overlayGetRaw(a.heap, id);
      const ob = overlayGetRaw(b.heap, id);
      let joined;
      if (!oa) joined = ob;
      else if (!ob) joined = oa;
      else joined = joinObject(oa, ob, a.path, b.path, opts, combine);
      if (joined !== oa) {
        if (!newHeapOwn) newHeapOwn = new Map();
        newHeapOwn.set(id, joined);
      }
    }
    if (newHeapOwn) newHeap = overlayMergeMap(newHeap, newHeapOwn);
    if (newHeap._readLog === undefined && b.heap && b.heap._readLog !== undefined) {
      newHeap = overlayWithReadLog(newHeap, b.heap._readLog);
    }
  }

  const seen = new Set(a.assumptionIds);
  const ids = a.assumptionIds.slice();
  for (let i = 0; i < b.assumptionIds.length; i++) {
    const id = b.assumptionIds[i];
    if (!seen.has(id)) { seen.add(id); ids.push(id); }
  }
  const effSeen = new Set(a.effects);
  const effMerged = a.effects.slice();
  for (let i = 0; i < b.effects.length; i++) {
    const e = b.effects[i];
    if (!effSeen.has(e)) { effSeen.add(e); effMerged.push(e); }
  }

  const joinedPath = isWidening
    ? widenPaths(a.path, b.path)
    : joinPaths(a.path, b.path);
  const joinedThrows = joinThrows(a.throws, b.throws, combine, db);
  const joinedEpoch = joinEpochs(a.mutationEpoch, b.mutationEpoch);
  return Object.freeze({
    regs: newRegs,
    heap: newHeap,
    path: joinedPath,
    effects: Object.freeze(effMerged),
    assumptionIds: Object.freeze(ids),
    callStack: a.callStack,
    throws: joinedThrows,
    mutationEpoch: joinedEpoch,
    _frozen: true,
  });
}

function widenStates(a, b, opts) {
  return joinStatesCore(a, b, widen, opts);
}

function joinStates(a, b, db) {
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
  if (a.regs === b.regs && a.heap === b.heap) return true;
  const regsDelta = overlaysDelta(a.regs, b.regs);
  for (const k of regsDelta.keys) {
    const va = overlayGet(a.regs, k) || bottom();
    const vb = overlayGet(b.regs, k) || bottom();
    if (!leq(va, vb, db)) return false;
  }
  const heapDelta = overlaysDelta(a.heap, b.heap);
  for (const k of heapDelta.keys) {
    const ca = overlayGetRaw(a.heap, k);
    if (!ca) continue;
    const cb = overlayGetRaw(b.heap, k);
    if (!cb || !objectCellLeq(ca, cb, db)) return false;
  }
  return true;
}

function stateEquals(a, b) {
  return stateLeq(a, b) && stateLeq(b, a);
}

// --- Variant merging & live-state subsumption -----------------------------

function hasFormulaRec(v) {
  if (!v) return false;
  const stack = [v];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (formulaHasSym(cur.formula)) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function hasObjectRefRec(v) {
  if (!v) return false;
  const stack = [v];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.kind === V.OBJECT) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function hasClosureRec(v) {
  if (!v) return false;
  const stack = [v];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.kind === V.CLOSURE) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function normPathKeyForMerge(p) {
  if (!p || !p.expr) return '';
  const ast = p.ast;
  if (ast && ast.op === 'or' && Array.isArray(ast.args) && ast.args.length === 2) {
    const a = ast.args[0], b = ast.args[1];
    const eq = SMT.astEquals;
    if (eq && ((a && a.op === 'not' && a.args && a.args.length === 1 && eq(a.args[0], b)) ||
               (b && b.op === 'not' && b.args && b.args.length === 1 && eq(b.args[0], a)))) {
      return '';
    }
  }
  return p.expr;
}

function tryMergeVariantStates(existing, incoming, liveRegs, keepDeadRegs, noMergeRegs, ctrlRegs, ctrlProps, singleUseReadRegs) {
  let diffReg = null;
  let diffField = null;
  let extraDiffRegs = null;
  let extraDiffFields = null;
  let totalDiffs = 0;
  let freshIncomingHeapKeys = null;
  let diffPending = false;
  let diffMetaScalar = false;
  const pcA = normPathKeyForMerge(existing.path);
  const pcB = normPathKeyForMerge(incoming.path);
  const canMultiMerge = !!(ctrlRegs && pcA === pcB);
  const canJoinNonRelational = (va, vb) =>
    !hasFormulaRec(va) && !hasFormulaRec(vb) &&
    !(hasObjectRefRec(va) && hasObjectRefRec(vb)) &&
    !(hasClosureRec(va) && hasClosureRec(vb)) &&
    labelsEqual(va, vb);

  if (existing.regs !== incoming.regs && liveRegs && liveRegs.size > 0) {
    const ta = overlayToTrie(existing.regs);
    const tb = overlayToTrie(incoming.regs);
    if (ta !== tb) {
      // Fast O(1) rejection: any differing register in `noMergeRegs` (such as
      // an exact-finite loop index `idx = 0..N`) forbids merging immediately.
      if (noMergeRegs && noMergeRegs.size > 0) {
        for (const k of noMergeRegs) {
          if (!liveRegs.has(k)) continue;
          const va = trieGet(ta, k) || bottom();
          const vb = trieGet(tb, k) || bottom();
          if (va !== vb && !valueEquivalentForMerge(va, vb)) return null;
        }
      }
      const checkLiveRegDiff = (k, va, vb) => {
        if (va === vb) return true;
        if (!valueEquivalentForMerge(va, vb)) {
          if (noMergeRegs && noMergeRegs.has(k)) return false;
          totalDiffs++;
          if (totalDiffs === 1) {
            diffReg = { key: k, va, vb };
          } else {
            if (!canMultiMerge) return false;
            if (totalDiffs === 2 && diffReg) {
              if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
                  ctrlRegs.has(diffReg.key) ||
                  !canJoinNonRelational(diffReg.va, diffReg.vb)) {
                return false;
              }
            }
            if (ctrlRegs.has(k) || !canJoinNonRelational(va, vb)) {
              return false;
            }
            if (!extraDiffRegs) extraDiffRegs = [];
            extraDiffRegs.push({ key: k, va, vb });
          }
        }
        return true;
      };
      if (liveRegs.size > 12) {
        const okRegs = trieForEachDiff(ta, tb, (k, rawA, rawB) => {
          if (!liveRegs.has(k)) return true;
          return checkLiveRegDiff(k, rawA || bottom(), rawB || bottom());
        });
        if (!okRegs) return null;
      } else {
        for (const k of liveRegs) {
          const va = trieGet(ta, k) || bottom();
          const vb = trieGet(tb, k) || bottom();
          if (!checkLiveRegDiff(k, va, vb)) return null;
        }
      }
    }
  }

  // Account for differences in first-class `throws` and `mutationEpoch` fields
  // under the exact same relational-diff guard as live registers.
  const exThrows = existing.throws || EMPTY_THROWS;
  const inThrows = incoming.throws || EMPTY_THROWS;
  const recordMetaDiff = (isPending, va, vb) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      if (pcA !== pcB) return false;
      if (isPending) {
        if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
        if (hasObjectRefRec(va) && hasObjectRefRec(vb)) return false;
        if (hasClosureRec(va) && hasClosureRec(vb)) return false;
        diffPending = true;
      } else {
        diffMetaScalar = true;
      }
      return true;
    }
    if (!canMultiMerge) return false;
    if (totalDiffs === 2 && diffReg) {
      if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
          ctrlRegs.has(diffReg.key) ||
          !canJoinNonRelational(diffReg.va, diffReg.vb)) {
        return false;
      }
    }
    if (isPending) {
      if (!canJoinNonRelational(va, vb)) return false;
      diffPending = true;
    } else {
      diffMetaScalar = true;
    }
    return true;
  };
  if (exThrows !== inThrows) {
    const pa = exThrows.pending || bottom();
    const pb = inThrows.pending || bottom();
    if (pa !== pb && !valueEquivalentForMerge(pa, pb)) {
      if (!recordMetaDiff(true, pa, pb)) return null;
    }
    if (exThrows.definite !== inThrows.definite) {
      if (!recordMetaDiff(false, null, null)) return null;
    }
    if (exThrows.may !== inThrows.may) {
      if (!recordMetaDiff(false, null, null)) return null;
    }
  }
  if (!epochEquals(existing.mutationEpoch, incoming.mutationEpoch)) {
    if (!recordMetaDiff(false, null, null)) return null;
  }

  if (totalDiffs === 1 && diffReg) {
    if (noMergeRegs && noMergeRegs.has(diffReg.key)) return null;
    if (pcA !== pcB) return null;
    if (hasFormulaRec(diffReg.va) || hasFormulaRec(diffReg.vb)) return null;
    const allowSingleReadObj = !!(singleUseReadRegs && singleUseReadRegs.has(diffReg.key));
    if (!allowSingleReadObj && hasObjectRefRec(diffReg.va) && hasObjectRefRec(diffReg.vb)) return null;
    if (hasClosureRec(diffReg.va) && hasClosureRec(diffReg.vb)) return null;
  }

  const recordFieldDiff = (entry) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      diffField = entry;
      return true;
    }
    if (!canMultiMerge) return false;
    if (totalDiffs === 2) {
      if (diffReg) {
        if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
            ctrlRegs.has(diffReg.key) ||
            !canJoinNonRelational(diffReg.va, diffReg.vb)) {
          return false;
        }
      } else if (diffPending) {
        const pa = exThrows.pending || bottom();
        const pb = inThrows.pending || bottom();
        if (!canJoinNonRelational(pa, pb)) return false;
      } else if (diffField && !diffField.isWholeArray) {
        if ((ctrlProps && ctrlProps.has(diffField.field)) ||
            !canJoinNonRelational(diffField.va, diffField.vb)) {
          return false;
        }
      }
    }
    if (!entry.isWholeArray) {
      if ((ctrlProps && ctrlProps.has(entry.field)) ||
          !canJoinNonRelational(entry.va, entry.vb)) {
        return false;
      }
    }
    if (!extraDiffFields) extraDiffFields = [];
    extraDiffFields.push(entry);
    return true;
  };

  if (existing.heap !== incoming.heap) {
    const ha = overlayToTrie(existing.heap);
    const hb = overlayToTrie(incoming.heap);
    if (ha !== hb) {
      const ok = trieForEachDiff(ha, hb, (k, ca, cb) => {
        if (ca === cb) return true;
        const isDom = isDomCellKey(k);
        if (!isDom && (!ca || !cb)) {
          if (!ca && cb) {
            if (!freshIncomingHeapKeys) freshIncomingHeapKeys = [];
            freshIncomingHeapKeys.push(k);
          }
          return true;
        }
        if (isDom || !ca || !cb || ca.kind !== cb.kind || ca.typeName !== cb.typeName || !cellProtosEqual(ca, cb)) {
          return false;
        }
        const setsEq = (sa, sb) => {
          if (sa === sb) return true;
          if (!sa || !sb || sa.size !== sb.size) return false;
          for (const x of sa) if (!sb.has(x)) return false;
          return true;
        };
        if (!setsEq(ca.maybeAbsentFields, cb.maybeAbsentFields) ||
            !setsEq(ca.maybeAbsentEntries, cb.maybeAbsentEntries)) {
          return false;
        }
        for (let mi = 1; mi < CELL_VALUE_MAPS.length; mi++) {
          const mName = CELL_VALUE_MAPS[mi];
          if (!valueMapEquivalentForMerge(ca[mName], cb[mName])) return false;
        }
        const fa = ca.fields || Object.create(null);
        const fb = cb.fields || Object.create(null);
        if (fa === fb) return true;
        if (ca.kind === 'Array') {
          let anyDiff = false;
          let labelsOk = true;
          const seenA = new Set();
          for (const f in fa) {
            seenA.add(f);
            const va = fa[f] || bottom();
            const vb = fb[f] || bottom();
            if (va === vb) continue;
            if (!valueEquivalentForMerge(va, vb)) {
              if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
              if (hasObjectRefRec(va) && hasObjectRefRec(vb)) return false;
              if (hasClosureRec(va) && hasClosureRec(vb)) return false;
              if (!labelsEqual(va, vb)) labelsOk = false;
              anyDiff = true;
            }
          }
          for (const f in fb) {
            if (seenA.has(f)) continue;
            const vb = fb[f] || bottom();
            if (!valueEquivalentForMerge(bottom(), vb)) {
              if (hasFormulaRec(vb)) return false;
              if (!labelsEqual(bottom(), vb)) labelsOk = false;
              anyDiff = true;
            }
          }
          if (anyDiff) {
            if (totalDiffs >= 1 && !labelsOk) return false;
            return recordFieldDiff({ cellKey: k, isWholeArray: true, ca, cb });
          }
          return true;
        }
        const seenF = new Set();
        for (const f in fa) {
          seenF.add(f);
          if (!Object.prototype.hasOwnProperty.call(fb, f)) return false;
          const va = fa[f] || bottom();
          const vb = fb[f] || bottom();
          if (va === vb) continue;
          if (!valueEquivalentForMerge(va, vb)) {
            if (!recordFieldDiff({ cellKey: k, field: f, va, vb, ca })) return false;
          }
        }
        for (const f in fb) {
          if (seenF.has(f)) continue;
          return false;
        }
        return true;
      });
      if (!ok) return null;
    }
  }

  if (totalDiffs === 1 && diffField) {
    if (pcA !== pcB) return null;
    if (!diffField.isWholeArray) {
      if (hasFormulaRec(diffField.va) || hasFormulaRec(diffField.vb)) return null;
      if (hasObjectRefRec(diffField.va) && hasObjectRefRec(diffField.vb)) return null;
      if (hasClosureRec(diffField.va) && hasClosureRec(diffField.vb)) return null;
    }
  }

  let regsOwn = null;
  let liveChanged = false;
  const applyRegMerge = (entry) => {
    const joined = join(entry.va, entry.vb);
    if (!leq(joined, entry.va)) {
      if (!regsOwn) regsOwn = new Map();
      regsOwn.set(entry.key, joined);
      liveChanged = true;
    }
  };
  if (diffReg) applyRegMerge(diffReg);
  if (extraDiffRegs) {
    for (let i = 0; i < extraDiffRegs.length; i++) applyRegMerge(extraDiffRegs[i]);
  }
  const deadMerge = keepDeadRegs
    ? mergeDeadRegs(existing, incoming, liveRegs, keepDeadRegs)
    : { regs: existing.regs, changed: false };
  let mergedRegs = deadMerge.changed ? deadMerge.regs : existing.regs;
  if (regsOwn) {
    mergedRegs = overlayMergeMap(mergedRegs, regsOwn);
  }

  let heapOwn = null;
  const applyFieldMerge = (entry) => {
    if (entry.isWholeArray) {
      const nextCell = joinObject(entry.ca, entry.cb, existing.path, incoming.path, null, join);
      if (!objectCellLeq(nextCell, entry.ca)) {
        if (!heapOwn) heapOwn = new Map();
        heapOwn.set(entry.cellKey, nextCell);
        liveChanged = true;
      }
      return;
    }
    const joined = join(entry.va, entry.vb);
    if (!leq(joined, entry.va)) {
      if (!heapOwn) heapOwn = new Map();
      const baseCell = heapOwn.get(entry.cellKey) || entry.ca;
      const update = Object.create(null);
      update[entry.field] = joined;
      heapOwn.set(entry.cellKey, cloneHeapCell(baseCell, update));
      liveChanged = true;
    }
  };
  if (diffField) applyFieldMerge(diffField);
  if (extraDiffFields) {
    for (let i = 0; i < extraDiffFields.length; i++) applyFieldMerge(extraDiffFields[i]);
  }
  if (freshIncomingHeapKeys) {
    if (!heapOwn) heapOwn = new Map();
    for (let i = 0; i < freshIncomingHeapKeys.length; i++) {
      const fk = freshIncomingHeapKeys[i];
      heapOwn.set(fk, overlayGetRaw(incoming.heap, fk));
    }
    if (totalDiffs >= 1) liveChanged = true;
  }
  const mergedHeap = heapOwn ? overlayMergeMap(existing.heap, heapOwn) : existing.heap;

  let mergedThrows = exThrows;
  if (exThrows !== inThrows && (diffPending || diffMetaScalar)) {
    const joinedT = joinThrows(exThrows, inThrows, join, null);
    if (!throwsLeq(joinedT, exThrows, null)) {
      mergedThrows = joinedT;
      liveChanged = true;
    }
  }
  let mergedEpoch = existing.mutationEpoch || null;
  if (!epochLeq(incoming.mutationEpoch, mergedEpoch)) {
    mergedEpoch = joinEpochs(mergedEpoch, incoming.mutationEpoch);
    liveChanged = true;
  }

  return {
    regs: mergedRegs,
    heap: mergedHeap,
    throws: mergedThrows,
    mutationEpoch: mergedEpoch,
    changed: liveChanged,
    deadChanged: deadMerge.changed,
  };
}

function mergeDeadRegs(existing, incoming, liveRegs, deadFilter) {
  if (existing.regs === incoming.regs) {
    return { regs: existing.regs, changed: false };
  }
  let own = null;
  let changed = false;
  if (deadFilter instanceof Set) {
    const ta = overlayToTrie(existing.regs);
    const tb = overlayToTrie(incoming.regs);
    if (ta === tb) return { regs: existing.regs, changed: false };
    for (const k of deadFilter) {
      if (liveRegs && liveRegs.has(k)) continue;
      const va = trieGet(ta, k);
      const vb = trieGet(tb, k);
      if (va === vb || !vb || vb.kind === V.BOTTOM) continue;
      if (!va || va.kind === V.BOTTOM) {
        if (!own) own = new Map();
        own.set(k, vb);
        changed = true;
      } else {
        const joined = join(va, vb);
        if (!leq(joined, va)) {
          if (!own) own = new Map();
          own.set(k, joined);
          changed = true;
        }
      }
    }
    if (!own) return { regs: existing.regs, changed: false };
    return { regs: overlayMergeMap(existing.regs, own), changed };
  }
  const delta = overlaysDelta(existing.regs, incoming.regs);
  for (const k of delta.keys) {
    if (liveRegs && liveRegs.has(k)) continue;
    const va = overlayGet(existing.regs, k);
    const vb = overlayGet(incoming.regs, k);
    if (!vb || vb.kind === V.BOTTOM) continue;
    if (!va || va.kind === V.BOTTOM) {
      if (!own) own = new Map();
      own.set(k, vb);
      changed = true;
    } else {
      const joined = join(va, vb);
      if (!leq(joined, va)) {
        if (!own) own = new Map();
        own.set(k, joined);
        changed = true;
      }
    }
  }
  if (!own) return { regs: existing.regs, changed: false };
  return { regs: overlayMergeMap(existing.regs, own), changed };
}

// Strictly iterative check: true iff every symbolic formula carried by `a`
// is preserved in `b`.
function valuePreservesSymFormula(a, b) {
  if (!hasFormulaRec(a)) return true;
  if (!b) return false;
  const bExprs = new Set();
  const bStack = [b];
  while (bStack.length > 0) {
    const cur = bStack.pop();
    if (!cur) continue;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) bStack.push(cur.variants[i]);
    } else if (cur.formula && cur.formula.expr) {
      bExprs.add(cur.formula.expr);
    }
  }
  const aStack = [a];
  while (aStack.length > 0) {
    const cur = aStack.pop();
    if (!cur) continue;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) aStack.push(cur.variants[i]);
    } else if (formulaHasSym(cur.formula)) {
      if (!cur.formula.expr || !bExprs.has(cur.formula.expr)) return false;
    }
  }
  return true;
}

// True iff every nominal type carried by a typed V.OPAQUE variant in `a`
// is present in `allTypeNames(vb)` for some V.OPAQUE variant in `b` (or
// `b.kind === V.TOP`). Uses covariant `allTypeNames` so widened opaques that
// preserve subtype sets cleanly subsume pre-widening subtype variants while
// never discarding sink-bearing subtypes.
function valuePreservesOpaqueTypes(a, b) {
  if (!a || a.kind === V.BOTTOM) return true;
  if (!b) return false;
  if (b.kind === V.TOP) return true;
  const aVars = a.kind === V.DISJUNCT ? a.variants : [a];
  const bVars = b.kind === V.DISJUNCT ? b.variants : [b];
  let bOpaqueTypes = null;
  for (let j = 0; j < bVars.length; j++) {
    const vb = bVars[j];
    if (!vb || vb.kind !== V.OPAQUE) continue;
    const tns = allTypeNames(vb);
    if (tns.size > 0) {
      if (!bOpaqueTypes) bOpaqueTypes = new Set(tns);
      else for (const t of tns) bOpaqueTypes.add(t);
    }
  }
  for (let i = 0; i < aVars.length; i++) {
    const va = aVars[i];
    if (!va || va.kind !== V.OPAQUE) continue;
    const aTypes = allTypeNames(va);
    if (aTypes.size === 0) continue;
    if (!bOpaqueTypes) return false;
    for (const t of aTypes) {
      if (!bOpaqueTypes.has(t)) return false;
    }
  }
  return true;
}

function liveStateSubsumes(bigger, smaller, liveRegs, db) {
  const pcA = smaller.path ? smaller.path.expr : '';
  const pcB = bigger.path ? bigger.path.expr : '';
  if (pcA !== pcB) return false;
  if (!throwsSubsume(bigger.throws, smaller.throws, db)) return false;
  if (!epochLeq(smaller.mutationEpoch, bigger.mutationEpoch)) return false;
  if (smaller.regs !== bigger.regs && liveRegs && liveRegs.size > 0) {
    const ta = overlayToTrie(smaller.regs);
    const tb = overlayToTrie(bigger.regs);
    if (ta !== tb) {
      if (liveRegs.size > 12) {
        const okRegs = trieForEachDiff(ta, tb, (k, rawA, rawB) => {
          if (!liveRegs.has(k)) return true;
          const va = rawA || bottom();
          const vb = rawB || bottom();
          if (va === vb) return true;
          if (!leq(va, vb, db)) return false;
          if (!valuePreservesOpaqueTypes(va, vb)) return false;
          if (!valuePreservesSymFormula(va, vb)) return false;
          return true;
        });
        if (!okRegs) return false;
      } else {
        for (const k of liveRegs) {
          const va = trieGet(ta, k) || bottom();
          const vb = trieGet(tb, k) || bottom();
          if (va === vb) continue;
          if (!leq(va, vb, db)) return false;
          if (!valuePreservesOpaqueTypes(va, vb)) return false;
          if (!valuePreservesSymFormula(va, vb)) return false;
        }
      }
    }
  }
  if (smaller.heap !== bigger.heap) {
    const ha = overlayToTrie(smaller.heap);
    const hb = overlayToTrie(bigger.heap);
    if (ha !== hb) {
      return trieForEachDiff(ha, hb, (k, ca, cb) => {
        if (!ca || ca === cb) return true;
        if (!cb) return false;
        if (ca.kind && cb.kind && ca.kind !== cb.kind) return false;
        if (cb.typeName && ca.typeName !== cb.typeName) return false;
        if (!objectCellLeq(ca, cb, db)) return false;
        for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
          const mName = CELL_VALUE_MAPS[mi];
          const ma = ca[mName];
          const mb = cb[mName];
          if (!ma || ma === mb) continue;
          for (const f in ma) {
            const va = ma[f] || bottom();
            const vb = (mb && mb[f]) || bottom();
            if (va === vb) continue;
            if (!valuePreservesOpaqueTypes(va, vb)) return false;
            if (!valuePreservesSymFormula(va, vb)) return false;
          }
        }
        return true;
      });
    }
  }
  return true;
}

module.exports = {
  EMPTY_THROWS,
  createState,
  createStateSharingHeap,
  withHeap,
  withPath,
  pushCallStack,
  callStackContains,
  setReg,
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
  unfreezeState,
  freezeState,
  deriveState,
  joinPaths,
  widenPaths,
  joinStates,
  widenStates,
  gatherStates,
  gatherWidenStates,
  stateLeq,
  stateEquals,
  tryMergeVariantStates,
  mergeDeadRegs,
  liveStateSubsumes,
};
