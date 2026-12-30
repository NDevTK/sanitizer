// pipeline/schedule.js — Stage 2 of the analysis pipeline
//
// Whole-program job/callback fixpoint scheduler: runs the module top-level
// walk, publishes exported & global entry points, iterates registered
// callbacks to a structural lattice fixpoint (gather on pass 1, widen on
// passes 2+, with exact mark-and-sweep pruning of unreachable callback-local
// heap cells), repeats if top-level awaits saw stale promises, and runs the
// optional uncalled-function TypeDB resolution pass.
//
// Zero catch clauses live in this module: fault-isolation boundaries are
// supplied by `src/index.js` so every engine exception boundary remains in
// a single auditable place.

'use strict';

const { analyseFunction, createWorklistSession, stepWorklistSession } = require('../worklist.js');

// Tier 3 whole-program fair scheduling granularity constants (pure ordering/slicing:
// full completion reaches the identical whole-program fixpoint).
const CB_MIN_SLICE_STEPS = 128;
const CB_MIN_SLICE_MS = 100;
const CB_SLICE_MAX_EXP = 6;
const TOP_CALLBACK_RESERVE_FRACTION = 0.75;
const { AssumptionTracker, REASONS } = require('../assumptions.js');
const D = require('../domain.js');
const { overlayEntries } = D;
const {
  walkRegisteredCallback, hasStaleAwaitReads, promiseBoxRoots, registerEntryPoints,
  flushEscapedDetachedAnchors,
} = require('../transfer.js');
const { extractStaticModuleDeps } = require('./prepare.js');
const {
  createAnalysisContext: createAnalysisContextCore,
  checkAborted,
  checkBudget,
} = require('./context.js');

// --- Jobs: an uncaught exception ends one job, not the program ------------
//
// The browser runs each classic script, each event-handler call, each
// timer callback and each promise reaction as a separate job. An
// exception nobody catches aborts THAT job; the heap it mutated before
// throwing persists, handlers it registered stay registered, and the
// next job runs normally.
//
// Script-to-script continuation inside one document is expressed in
// the IR (each script of a project is the protected region of an
// implicit handler, see `beginScriptRegion` in ir.js). What is left to
// the driver is the END of a job: `analyseFunction` reports the states
// in which the walk ended by an uncaught throw (`thrownStates`), and
// `jobEndState` folds them into what the job leaves behind — for the
// top level of a module and for every registered callback alike.

// The state a job leaves behind: the join of every way it can end —
// normal completion and each uncaught throw. Returns null when the
// walk produced neither (recursion-guarded, nothing reached).
function jobEndState(result, typeDB) {
  if (!result) return null;
  let acc = null;
  if (result.exitVariants && result.exitVariants.length > 0 && result.exitState) {
    acc = result.exitState;
  }
  const thrown = result.thrownStates || [];
  for (let i = 0; i < thrown.length; i++) {
    if (!thrown[i]) continue;
    const cleared = D.clearThrows(D.freezeState(thrown[i]));
    acc = acc ? D.joinStates(acc, cleared, typeDB) : cleared;
  }
  if (!acc && result.exitState && thrown.length === 0) acc = result.exitState;
  return acc;
}

// --- Entry points -------------------------------------------------------------
//
// Code the analysed program never calls but its environment can:
// every `export`ed binding of the unit's modules, and everything the
// program stored on the global object (`window.render = r`,
// `globalThis.App = { … }`). `registerEntryPoints` (transfer.js) queues
// them for the callback fixpoint with unknown arguments.
//
// Not treated as entry points: top-level function declarations that
// are merely declared. In a classic script they are global too, but
// treating every uncalled helper as externally invoked would report
// code no caller exists for; publishing through the global object or
// `export` is the explicit signal.
const GLOBAL_OBJECT_CELL = 'dom:global:window';

// Only the exports of the unit's ROOT modules count — the modules no
// other analysed module imports. An inner module's exports are
// consumed by importers that are themselves analysed, with their real
// arguments; the root's exports are the unit's interface to code that
// was not provided.
function exportedEntryPoints(module, state, rootFiles) {
  const out = [];
  if (!module || !module._moduleExports || !state) return out;
  for (const [file, exportsMap] of module._moduleExports) {
    if (rootFiles && !rootFiles.has(file)) continue;
    for (const name in exportsMap) {
      const v = D.getReg(state, exportsMap[name]);
      if (v && v.kind !== D.V.BOTTOM) out.push({ name, value: v });
    }
  }
  return out;
}

function globalEntryPoints(state, module) {
  const out = [];
  // A top-level `var` that was assigned through the global object
  // (`var App = {}; window.App = App`) lives in a register, not in the
  // global cell (see global-alias.js); it is published all the same.
  const published = module && module._globalVarNames && module._globalVarNames.published;
  const finalScope = module && module.top && module.top._finalScope;
  if (published && finalScope && state) {
    for (const name of published) {
      const reg = finalScope[name];
      const v = reg ? D.getReg(state, reg) : null;
      if (v && v.kind !== D.V.BOTTOM) out.push({ name: 'window.' + name, value: v, onlyIfUncalled: true });
    }
  }
  const cell = state && state.heap ? D.overlayGet(state.heap, GLOBAL_OBJECT_CELL) : null;
  if (!cell || !cell.fields) return out;
  for (const name in cell.fields) {
    const v = cell.fields[name];
    // A published function that the analysed code itself calls has
    // visible callers; it is an entry point only while nothing does.
    if (v && v.kind !== D.V.BOTTOM) out.push({ name: 'window.' + name, value: v, onlyIfUncalled: true });
  }
  return out;
}

// pruneUnreachableHeapCells(heap, rootRegs, callbacks, extraRoots) — exact
// mark-and-sweep GC of callback-local dead heap allocations. Any heap cell
// reachable from `rootRegs` (module.top registers), any registered
// callback's captures/args, or any global `dom:` cell is kept verbatim;
// cells unreachable from every root cannot be observed by any future
// callback or top-level exit and are omitted so `persistedState.heap`
// stays O(live shared state) instead of accumulating dead temporary
// objects from every handler walk. Strictly iterative.
function pruneUnreachableHeapCells(heap, rootRegs, callbacks, extraRoots) {
  if (!heap) return heap;
  const reachable = new Set();
  const valStack = [];
  const pushVal = (v) => {
    if (!v || typeof v !== 'object') return;
    valStack.push(v);
  };
  if (extraRoots) {
    for (let i = 0; i < extraRoots.length; i++) pushVal(extraRoots[i]);
  }
  if (rootRegs) {
    for (const [, v] of overlayEntries(rootRegs)) pushVal(v);
  }
  if (callbacks) {
    for (let i = 0; i < callbacks.length; i++) {
      const cb = callbacks[i];
      if (!cb) continue;
      const scanCbCapture = (rc) => {
        if (!rc) return;
        pushVal(rc.value);
        if (rc.envCellId && !reachable.has(rc.envCellId)) {
          reachable.add(rc.envCellId);
          const ecell = D.overlayGet(heap, rc.envCellId);
          if (ecell) D.forEachCellValue(ecell, pushVal);
        }
        if (rc.envCellIds && rc.envCellIds.size > 0) {
          for (const eid of rc.envCellIds) {
            if (eid && !reachable.has(eid)) {
              reachable.add(eid);
              const ecell = D.overlayGet(heap, eid);
              if (ecell) D.forEachCellValue(ecell, pushVal);
            }
          }
        }
      };
      if (cb.resolvedCaptures) {
        for (let j = 0; j < cb.resolvedCaptures.length; j++) scanCbCapture(cb.resolvedCaptures[j]);
      }
      if (cb.rawCaptures) {
        for (let j = 0; j < cb.rawCaptures.length; j++) scanCbCapture(cb.rawCaptures[j]);
      }
      if (cb.firstParamValue) pushVal(cb.firstParamValue);
      if (cb.extraArgs) {
        for (let j = 0; j < cb.extraArgs.length; j++) pushVal(cb.extraArgs[j]);
      }
      // A handler's `this`, its `.bind()` arguments and the event
      // target it is attached to are as live as its captures.
      if (cb.thisValue) pushVal(cb.thisValue);
      if (cb.eventTarget) pushVal(cb.eventTarget);
      if (cb.boundArgs) {
        for (let j = 0; j < cb.boundArgs.length; j++) pushVal(cb.boundArgs[j]);
      }
    }
  }
  let totalCount = 0;
  for (const [k, cell] of overlayEntries(heap)) {
    totalCount++;
    if (typeof k === 'string' && k.startsWith('dom:')) {
      if (!reachable.has(k)) {
        reachable.add(k);
        if (cell) D.forEachCellValue(cell, pushVal);
      }
    }
  }
  const seenVals = new Set();
  while (valStack.length > 0) {
    const v = valStack.pop();
    if (!v || typeof v !== 'object' || seenVals.has(v)) continue;
    seenVals.add(v);
    if (v.kind === D.V.OBJECT && v.objId && !reachable.has(v.objId)) {
      reachable.add(v.objId);
      const cell = D.overlayGet(heap, v.objId);
      if (cell) {
        D.forEachCellValue(cell, pushVal);
        const pIds = D.cellProtoIds(cell);
        for (let pi = 0; pi < pIds.length; pi++) {
          if (!reachable.has(pIds[pi])) {
            pushVal(D.objectRef(pIds[pi], 'Object'));
          }
        }
      }
    }
    if (v.domCell && !reachable.has(v.domCell)) {
      reachable.add(v.domCell);
      const cell = D.overlayGet(heap, v.domCell);
      if (cell) D.forEachCellValue(cell, pushVal);
    }
    if (v.fnCell && !reachable.has(v.fnCell)) {
      reachable.add(v.fnCell);
      const cell = D.overlayGet(heap, v.fnCell);
      if (cell) D.forEachCellValue(cell, pushVal);
      const protoKey = v.fnCell + ':proto';
      if (!reachable.has(protoKey)) {
        const pcell = D.overlayGet(heap, protoKey);
        if (pcell) pushVal(D.objectRef(protoKey, 'Object'));
      }
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) pushVal(v.variants[i]);
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let i = 0; i < v.captures.length; i++) {
        const c = v.captures[i];
        if (!c) continue;
        if (c.value) pushVal(c.value);
        if (c.envCellId && !reachable.has(c.envCellId)) {
          reachable.add(c.envCellId);
          const ecell = D.overlayGet(heap, c.envCellId);
          if (ecell) D.forEachCellValue(ecell, pushVal);
        }
        if (c.envCellIds && c.envCellIds.size > 0) {
          for (const eid of c.envCellIds) {
            if (eid && !reachable.has(eid)) {
              reachable.add(eid);
              const ecell = D.overlayGet(heap, eid);
              if (ecell) D.forEachCellValue(ecell, pushVal);
            }
          }
        }
      }
    }
    if (v.resolutionValue) pushVal(v.resolutionValue);
    if (v.rejectionValue) pushVal(v.rejectionValue);
    // A bound function keeps its target, `this` and leading arguments alive.
    if (v.boundCall) {
      pushVal(v.boundCall.callee);
      pushVal(v.boundCall.target);
      pushVal(v.boundCall.thisArg);
      pushVal(v.boundCall.boundThis);
      if (v.boundCall.args) {
        for (let i = 0; i < v.boundCall.args.length; i++) pushVal(v.boundCall.args[i]);
      }
      if (v.boundCall.boundArgs) {
        for (let i = 0; i < v.boundCall.boundArgs.length; i++) pushVal(v.boundCall.boundArgs[i]);
      }
    }
    if (v.refinedProps) {
      for (const p in v.refinedProps) pushVal(v.refinedProps[p]);
    }
  }
  if (reachable.size >= totalCount) return heap;
  const liveMap = new Map();
  for (const k of reachable) {
    const cell = D.overlayGet(heap, k);
    if (cell) liveMap.set(k, cell);
  }
  return D.overlayMergeMap(D.createState().heap, liveMap);
}

function computeUnitRootFiles(unit, workingFiles, importMap, resolveOpts, moduleScanCache) {
  if (!unit.order || !unit.isEsModuleGroup) return null;
  const imported = new Set();
  for (const f of unit.order) {
    for (const dep of extractStaticModuleDeps(f, workingFiles[f], workingFiles, importMap, resolveOpts, moduleScanCache)) imported.add(dep);
  }
  return new Set(unit.order.filter(f => !imported.has(f)));
}

function createAnalysisContext(module, options, env) {
  return createAnalysisContextCore(module, options, env, analyseFunction);
}

async function runUncalledFunctionsPass(module, ctx, exitState, filename) {
  const savedFlows = ctx.taintFlows;
  const savedCalls = ctx.calls;
  const savedCallsByKey = ctx.dedup.callsByKey;
  const savedDomMut = ctx.domMutations;
  const savedDomMutByKey = ctx.dedup.domMutationsByKey;
  const savedAssumptions = ctx.assumptions;
  const savedCbs = ctx.events.registeredCallbacks;
  const savedStrLits = ctx.stringLiterals;
  const savedStrLitKeys = ctx.dedup.stringLiteralKeys;
  const uncalledCalls = [];
  try {
    ctx.taintFlows = [];
    ctx.domMutations = [];
    ctx.dedup.domMutationsByKey = new Map();
    ctx.assumptions = new AssumptionTracker();
    ctx.events.registeredCallbacks = [];
    ctx.stringLiterals = [];
    ctx.dedup.stringLiteralKeys = new Set();
    for (const ufn of module.functions) {
      if (!ufn || ufn === module.top || !ufn.cfg) continue;
      if (ufn.cfg._lastReachability && ufn.cfg._lastReachability.get(ufn.cfg.entry) === 'reachable') {
        continue;
      }
      const prevReach = ufn.cfg._lastReachability;
      let uInit = D.createStateSharingHeap(exitState);
      const uLoc = ufn.loc || { file: filename, line: 0, col: 0, pos: 0 };
      if (Array.isArray(ufn.params)) {
        for (const pReg of ufn.params) {
          uInit = D.setReg(uInit, pReg, D.opaque([], null, uLoc));
        }
      }
      if (Array.isArray(ufn.captures)) {
        for (const cap of ufn.captures) {
          if (!cap || cap.innerReg == null) continue;
          const outerV = exitState.regs
            ? (cap.finalOuterReg != null
                ? D.getReg(exitState, cap.finalOuterReg)
                : (cap.outerReg != null ? D.getReg(exitState, cap.outerReg) : null))
            : null;
          uInit = D.setReg(
            uInit,
            cap.innerReg,
            (outerV && outerV.kind !== D.V.BOTTOM) ? outerV : D.opaque([], null, uLoc)
          );
        }
      }
      ctx.calls = [];
      ctx.dedup.callsByKey = new Map();
      try {
        await analyseFunction(module, ufn, uInit, ctx);
      } finally {
        ufn.cfg._lastReachability = prevReach;
      }
      for (const uc of ctx.calls) {
        uncalledCalls.push(Object.assign({}, uc, { reachability: 'unreachable' }));
      }
    }
  } finally {
    ctx.taintFlows = savedFlows;
    ctx.calls = savedCalls;
    ctx.dedup.callsByKey = savedCallsByKey;
    ctx.domMutations = savedDomMut;
    ctx.dedup.domMutationsByKey = savedDomMutByKey;
    ctx.assumptions = savedAssumptions;
    ctx.events.registeredCallbacks = savedCbs;
    ctx.stringLiterals = savedStrLits;
    ctx.dedup.stringLiteralKeys = savedStrLitKeys;
  }
  for (const uc of uncalledCalls) {
    ctx.calls.push(uc);
  }
}

const EMPTY_DOM_ATTRS_DIRTY_CELL = Object.freeze({
  kind: 'object',
  fields: Object.freeze(Object.create(null)),
  typeName: null,
  origin: null,
  isDomCell: true,
});

async function runUnitFixpoint(module, ctx, options, filename, unitRootFiles, walkCallbackGuarded) {
  const baseState = D.createState();
  const initialState = D.withHeap(
    baseState,
    D.overlaySet(baseState.heap, 'dom:__attrsDirty', EMPTY_DOM_ATTRS_DIRTY_CELL)
  );
  const typeDB = ctx.typeDB;
  let result;

  const attachTopEnvCell = (st) => {
    if (!st || !module.top || !module.top._finalSlotRegs) return st;
    const topEnvFields = Object.create(null);
    let anyTopSlot = false;
    for (const sk in module.top._finalSlotRegs) {
      const v = D.getReg(st, module.top._finalSlotRegs[sk]);
      if (v && v.kind !== D.V.BOTTOM) {
        topEnvFields[sk] = v;
        anyTopSlot = true;
      }
    }
    if (!anyTopSlot) return st;
    const topEnvCell = Object.freeze({
      kind: 'Env',
      fields: Object.freeze(topEnvFields),
      typeName: null,
      origin: null,
    });
    return D.withHeap(st, D.overlaySet(st.heap, 'env:' + module.top.id, topEnvCell));
  };

  // Run the whole-program callback fixpoint starting from `startState`, using
  // Tier 3 fair geometric round-robin slicing (`256 -> 1024 -> 4096 -> ...`)
  // whenever multiple callbacks are active under a budget so no heavy handler
  // can starve sibling handlers.
  async function runCallbackFixpoint(startState, topPass, registerGlobalEntries) {
    let persistedState = attachTopEnvCell(startState);
    const callbacks = ctx.events.registeredCallbacks || [];
    if (callbacks.length === 0 || !persistedState || (ctx.budget && ctx.budget.exceeded)) {
      return persistedState;
    }
    // Prune dead module.top temporaries once before entering the callback loop
    // so individual non-allocating callbacks do not repeat a full-heap GC scan.
    const initPruned = pruneUnreachableHeapCells(
      D.overlayWithoutReadLog(persistedState.heap), persistedState.regs, callbacks, promiseBoxRoots(ctx)
    );
    if (initPruned !== persistedState.heap) {
      persistedState = D.withHeap(persistedState, initPruned);
    }
    // Reverse dependency index: heap cellKey -> Set<CallbackRegistration>
    // that read that cell during its last walk. Callbacks with `_fullScan`
    // or `promiseBox` stay in `globalWatchers` so they wake on every pass.
    const cellWatchers = new Map();
    const globalWatchers = new Set();
    const walkedOnce = new Set();
    let dirtyForPass = null; // null => walk all callbacks (pass 1 or global epoch/path change)
    const detachWatchers = (cb) => {
      if (cb._watchedCells) {
        for (let wi = 0; wi < cb._watchedCells.length; wi++) {
          const set = cellWatchers.get(cb._watchedCells[wi]);
          if (set) {
            set.delete(cb);
            if (set.size === 0) cellWatchers.delete(cb._watchedCells[wi]);
          }
        }
        cb._watchedCells = null;
      }
      globalWatchers.delete(cb);
    };
    const registerWatchers = (cb, snap) => {
      detachWatchers(cb);
      if (!snap) {
        globalWatchers.add(cb);
        return;
      }
      const watched = new Array(snap.length >> 1);
      for (let si = 0, wi = 0; si < snap.length; si += 2, wi++) {
        const ck = snap[si];
        watched[wi] = ck;
        let set = cellWatchers.get(ck);
        if (!set) { set = new Set(); cellWatchers.set(ck, set); }
        set.add(cb);
      }
      cb._watchedCells = watched;
    };
    const registerWatchersFromKeys = (cb, keySet) => {
      detachWatchers(cb);
      if (!keySet) {
        globalWatchers.add(cb);
        return;
      }
      const watched = new Array(keySet.size);
      let wi = 0;
      for (const ck of keySet) {
        watched[wi++] = ck;
        let set = cellWatchers.get(ck);
        if (!set) { set = new Set(); cellWatchers.set(ck, set); }
        set.add(cb);
      }
      cb._watchedCells = watched;
    };
    const wakeForHeapDelta = (targetSet, prevHeap, nextHeap) => {
      if (!targetSet || prevHeap === nextHeap) return;
      const delta = D.overlaysDelta(prevHeap, nextHeap);
      if (!delta || !delta.keys || delta.keys.size === 0) return;
      for (const ck of delta.keys) {
        const ws = cellWatchers.get(ck);
        if (ws) {
          for (const wcb of ws) targetSet.add(wcb);
        }
      }
    };

    let iter = 0;
    let fixpointWidened = false;
    const updateCbProgress = (remainingCount) => {
      const total = callbacks.length;
      const completed = walkedOnce.size;
      const remaining = remainingCount != null ? remainingCount : Math.max(0, total - completed);
      ctx.walk.callbackProgress = { phase: 'callbacks', total, completed, remaining };
    };
    updateCbProgress(callbacks.length);
    while (true) {
      checkAborted(ctx.signal);
      if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
      iter++;
      let iterChanged = false;
      const applyWiden = iter > 1 || topPass > 1;
      ctx.walk.callbackFixpointWidening = applyWiden;
      // Promise boxes live outside the abstract state: a callback
      // that settled one changed what other reactions will read,
      // so another pass is needed even if the heap did not move.
      const promiseEpochAtStart = ctx.epochs.promise || 0;
      const mutCountAtStart = ctx.epochs.mutCount || 0;
      const tamperEpochAtStart = ctx.tamper.epoch || 0;
      const bpTouchedAtStart = !!ctx.tamper.builtinProtoTouched;
      const pathAtStart = persistedState.path;
      let nextDirty = new Set();
      let nextAllDirty = false;
      const passList = [];
      if (dirtyForPass === null) {
        for (let ci = 0; ci < callbacks.length; ci++) passList.push(callbacks[ci]);
      } else {
        for (let ci = 0; ci < callbacks.length; ci++) {
          const c = callbacks[ci];
          if (!walkedOnce.has(c) || c._dirty || globalWatchers.has(c) || dirtyForPass.has(c)) {
            passList.push(c);
          }
        }
      }
      const passSet = new Set(passList);
      let nextSchedOrder = 1;
      const makeQueueItem = (cb) => ({
        cb,
        schedOrder: nextSchedOrder++,
        started: false,
        sessionBox: null,
        readLog: null,
        preCbHeap: null,
        cbWalkState: null,
        startedPersistedHeap: null,
        epSnap: null,
        sliceCount: 0,
        addedPausedFnId: false,
        baseSliceSteps: 0,
        baseSliceMs: 0,
        ownedColdCalleeFns: null,
      });
      // Two-tier callback queue: drain real callbacks (`!cb.onlyIfUncalled`)
      // before speculative uncalled global fallbacks (`cb.onlyIfUncalled`).
      // This ensures real event handlers invoke their shared helpers first,
      // letting `onlyIfUncalled` skip already-reached helpers in O(1) instead
      // of walking them with `O:?` arguments while real handlers are paused.
      let roundQueue = [];
      let fallbackQueue = [];
      for (let pi = 0; pi < passList.length; pi++) {
        const cb = passList[pi];
        if (cb && cb.onlyIfUncalled) fallbackQueue.push(makeQueueItem(cb));
        else roundQueue.push(makeQueueItem(cb));
      }
      const enqueueNewCallbacks = (targetQueue) => {
        for (let ni = 0; ni < callbacks.length; ni++) {
          const nc = callbacks[ni];
          if (!walkedOnce.has(nc) && !passSet.has(nc)) {
            passSet.add(nc);
            const qItem = makeQueueItem(nc);
            if (nc && nc.onlyIfUncalled) fallbackQueue.push(qItem);
            else targetQueue.push(qItem);
          }
        }
      };

      let budgetBroken = false;
      const pausedFnIds = new Set();
      const pausedColdCalleeFns = new Map();
      const releaseOwnedColdCallees = (it) => {
        if (!it || !it.ownedColdCalleeFns || it.ownedColdCalleeFns.size === 0) return;
        for (const fnId of it.ownedColdCalleeFns) {
          if (pausedColdCalleeFns.get(fnId) === it) pausedColdCalleeFns.delete(fnId);
        }
        it.ownedColdCalleeFns.clear();
      };
      const recordOwnedColdCallees = (it) => {
        const rootSess = it && it.sessionBox && it.sessionBox.session;
        if (!rootSess || !rootSess.suspendedBlocks || rootSess.suspendedBlocks.size === 0) return;
        const stack = [rootSess];
        while (stack.length > 0) {
          const curSess = stack.pop();
          if (!curSess || !curSess.suspendedBlocks || curSess.suspendedBlocks.size === 0) continue;
          for (const entry of curSess.suspendedBlocks.values()) {
            const nr = entry && entry.nestedResume;
            if (!nr) continue;
            const subSess = nr.sessionBox && nr.sessionBox.session;
            const fnObj = subSess && subSess.fn;
            if (nr.fnId && fnObj && (!fnObj._summaryCache || fnObj._summaryCache.size === 0)) {
              const prevOwner = pausedColdCalleeFns.get(nr.fnId);
              if (!prevOwner || it.schedOrder < prevOwner.schedOrder) {
                pausedColdCalleeFns.set(nr.fnId, it);
                if (!it.ownedColdCalleeFns) it.ownedColdCalleeFns = new Set();
                it.ownedColdCalleeFns.add(nr.fnId);
              }
            }
            if (subSess) stack.push(subSess);
          }
        }
      };
      ctx.walk.pausedColdCalleeFns = pausedColdCalleeFns;
      try {
      while (roundQueue.length > 0 || fallbackQueue.length > 0) {
        if (roundQueue.length === 0) {
          roundQueue = fallbackQueue;
          fallbackQueue = [];
        }
        const batch = roundQueue;
        roundQueue = [];
        for (let bi = 0; bi < batch.length; bi++) {
          const item = batch[bi];
          const cb = item.cb;
          checkAborted(ctx.signal);
          const pendingNow = Math.max(
            (batch.length - bi) + roundQueue.length + fallbackQueue.length,
            Math.max(0, callbacks.length - walkedOnce.size)
          );
          updateCbProgress(pendingNow);
          if (ctx.budget && checkBudget(ctx.budget, cb && cb.fn, null, false)) {
            budgetBroken = true;
            break;
          }
          const cbFnId = (cb && cb.fn && !cb.native) ? cb.fn.id : null;
          if (!item.started) {
            if (cbFnId && pausedFnIds.has(cbFnId)) {
              roundQueue.push(item);
              continue;
            }
            if (cbFnId) {
              const coldOwner = pausedColdCalleeFns.get(cbFnId);
              if (coldOwner && coldOwner !== item) {
                roundQueue.push(item);
                continue;
              }
            }
            if (cb.opaqueFallback && cb.fn &&
                (!cb.fn.params || cb.fn.params.length === 0) &&
                ctx.walk.syncInvokedZeroArgFns && ctx.walk.syncInvokedZeroArgFns.has(cb.fn.id)) {
              walkedOnce.add(cb);
              continue;
            }
            if (cb.onlyIfUncalled && cb.fn && ctx.walk.invokedFns && ctx.walk.invokedFns.has(cb.fn.id)) {
              walkedOnce.add(cb);
              continue;
            }
            // Skip re-walking a callback whose read heap footprint, side-channel
            // epochs, and captures are pointer-identical to its previous walk:
            // walking it again is guaranteed to produce the exact same state.
            const curPromiseEp = ctx.epochs.promise || 0;
            const curMutCount = ctx.epochs.mutCount || 0;
            const curTamperEp = ctx.tamper.epoch || 0;
            const curBpTouched = !!ctx.tamper.builtinProtoTouched;
            if (iter > 1 && !cb._dirty && cb._lastReadSnap && !cb.promiseBox &&
                cb._lastPromiseEpoch === curPromiseEp &&
                cb._lastMutCount === curMutCount &&
                cb._lastTamperEpoch === curTamperEp &&
                cb._lastBpTouched === curBpTouched &&
                cb._lastPath === persistedState.path) {
              let footprintUnchanged = true;
              const snap = cb._lastReadSnap;
              for (let si = 0; si < snap.length; si += 2) {
                const curCell = D.overlayGetRaw(persistedState.heap, snap[si]);
                const cachedCell = snap[si + 1];
                if (curCell !== cachedCell && !D.cellsEquivalentForCache(curCell, cachedCell)) {
                  footprintUnchanged = false;
                  break;
                }
              }
              if (footprintUnchanged) continue;
            }
            item.readLog = new Set();
            item.preCbHeap = D.overlayWithoutReadLog(persistedState.heap);
            item.cbWalkState = D.withHeap(persistedState, D.overlayWithReadLog(item.preCbHeap, item.readLog));
            item.startedPersistedHeap = persistedState.heap;
            item.epSnap = {
              promise: curPromiseEp,
              mutCount: curMutCount,
              tamper: curTamperEp,
              bpTouched: curBpTouched,
              path: persistedState.path,
            };
            item.sessionBox = { session: null, framePatch: null, init: null };
            item.started = true;
            cb._dirty = false;
            walkedOnce.add(cb);
          }

          // Only slice when a budget is active AND at least one distinct competing
          // sibling callback is waiting in this pass (exclude unstarted peers
          // sharing `cbFnId` or waiting on a cold callee owned by `item`, which
          // wait for this callback to populate `_summaryCache`).
          // Round 0 uses a proportional fair share `remaining / (remainingPeers + 1)`
          // so fast sibling callbacks never starve; subsequent retries of a sliced
          // callback escalate exponentially (`2^sliceCount * max(fair, base)`) so
          // a callback paused inside a synchronous callee finishes and populates
          // `_summaryCache` instead of livelocking under monotonically shrinking
          // fair shares. Once the escalated quantum reaches the remaining budget,
          // omit `sliceSpec` so `ctx.budget` is the sole terminator.
          let remainingPeers = 0;
          if (ctx.budget && !cb.native) {
            for (let pi = bi + 1; pi < batch.length; pi++) {
              const peer = batch[pi];
              const peerFnId = (!peer.started && peer.cb && peer.cb.fn && !peer.cb.native) ? peer.cb.fn.id : null;
              if (peerFnId && ((cbFnId && peerFnId === cbFnId) || pausedColdCalleeFns.get(peerFnId) === item)) {
                continue;
              }
              remainingPeers++;
            }
            for (let pi = 0; pi < roundQueue.length; pi++) {
              const peer = roundQueue[pi];
              const peerFnId = (!peer.started && peer.cb && peer.cb.fn && !peer.cb.native) ? peer.cb.fn.id : null;
              if (peerFnId && ((cbFnId && peerFnId === cbFnId) || pausedColdCalleeFns.get(peerFnId) === item)) {
                continue;
              }
              remainingPeers++;
            }
          }
          const useSlice = !!(ctx.budget && !cb.native && remainingPeers > 0);
          let sliceSpec = null;
          if (useSlice) {
            const mult = 1 << Math.min(item.sliceCount, CB_SLICE_MAX_EXP);
            if (ctx.budget.stepLimit != null) {
              const remSteps = Math.max(1, ctx.budget.stepLimit - (ctx.budget.steps || 0));
              const fairSteps = Math.max(CB_MIN_SLICE_STEPS, Math.floor(remSteps / Math.max(2, remainingPeers + 1)));
              if (item.baseSliceSteps === 0) item.baseSliceSteps = fairSteps;
              const quantumSteps = Math.min(remSteps, Math.max(fairSteps, item.baseSliceSteps) * mult);
              if (quantumSteps < remSteps) {
                sliceSpec = { maxSteps: quantumSteps };
              }
            } else if (ctx.budget.deadlineMs != null) {
              const now = Date.now();
              const remMs = Math.max(1, ctx.budget.deadlineMs - now);
              const fairMs = Math.max(CB_MIN_SLICE_MS, Math.floor(remMs / Math.max(2, remainingPeers + 1)));
              if (item.baseSliceMs === 0) item.baseSliceMs = fairMs;
              const quantumMs = Math.min(remMs, Math.max(fairMs, item.baseSliceMs) * mult);
              if (quantumMs < remMs) {
                sliceSpec = { deadlineMs: now + quantumMs };
              }
            }
          }
          const curOpaqueFlags = () => {
            const o = ctx.opaque;
            const t = ctx.tamper;
            return (o && o.metaMutated ? 1 : 0) |
              (o && o.nonEnumMutated ? 2 : 0) |
              (o && o.arraySparseMutated ? 4 : 0) |
              (o && o.jsonPropDeleted ? 8 : 0) |
              (o && o.jsonTreeMutated ? 16 : 0) |
              (t && t.builtinProtoTouched ? 32 : 0);
          };
          if (item.sliceCount > 0 && item.pausedOpaqueFlags !== undefined &&
              curOpaqueFlags() !== item.pausedOpaqueFlags) {
            item.siblingOpaqueShift = true;
          }
          const walkOpts = item.sessionBox
            ? { sessionBox: item.sessionBox, slice: sliceSpec }
            : (sliceSpec ? { slice: sliceSpec } : undefined);
          ctx.walk.activeScheduleItem = item;
          ctx.walk.yieldedForColdCallee = null;
          let cbResult;
          try {
            cbResult = await walkCallbackGuarded(ctx, cb, item.cbWalkState, walkRegisteredCallback, walkOpts);
          } finally {
            ctx.walk.activeScheduleItem = null;
          }
          const yieldedCold = ctx.walk.yieldedForColdCallee;
          ctx.walk.yieldedForColdCallee = null;
          releaseOwnedColdCallees(item);
          if (cbResult && cbResult.sliced) {
            if (!yieldedCold) item.sliceCount++;
            item.pausedOpaqueFlags = curOpaqueFlags();
            if (cbFnId && !item.addedPausedFnId) {
              pausedFnIds.add(cbFnId);
              item.addedPausedFnId = true;
            }
            recordOwnedColdCallees(item);
            roundQueue.push(item);
            enqueueNewCallbacks(roundQueue);
            continue;
          }
          if (cbFnId && item.addedPausedFnId) {
            pausedFnIds.delete(cbFnId);
            item.addedPausedFnId = false;
          }
          if (!cbResult) {
            registerWatchers(cb, null);
            enqueueNewCallbacks(batch);
            continue;
          }
          // A handler that ends in an uncaught throw still leaves
          // behind whatever it wrote before throwing.
          const cbEnd = jobEndState(cbResult, typeDB);
          if (!cbEnd) {
            registerWatchers(cb, null);
            enqueueNewCallbacks(batch);
            continue;
          }
          const cleanCbHeap = D.overlayWithoutReadLog(cbEnd.heap);
          const ep = item.epSnap;
          const pathShifted = persistedState.path !== ep.path;
          const heapPointerShifted = persistedState.heap !== item.startedPersistedHeap;
          let readKeyChanged = false;
          if (heapPointerShifted) {
            if (item.readLog._fullScan) {
              readKeyChanged = true;
            } else {
              for (const rk of item.readLog) {
                const curCell = D.overlayGetRaw(persistedState.heap, rk);
                const preCell = D.overlayGetRaw(item.preCbHeap, rk);
                if (curCell !== preCell && !D.cellsEquivalentForCache(curCell, preCell)) {
                  readKeyChanged = true;
                  break;
                }
              }
            }
          }
          const shiftedWhileSliced = pathShifted || readKeyChanged || !!cb._dirty || !!item.siblingOpaqueShift;
          if (!cbResult.partial && !(ctx.budget && ctx.budget.exceeded) &&
              !shiftedWhileSliced &&
              !item.readLog._fullScan && !cb.promiseBox &&
              (ctx.epochs.promise || 0) === ep.promise &&
              (ctx.epochs.mutCount || 0) === ep.mutCount &&
              (ctx.tamper.epoch || 0) === ep.tamper &&
              !!ctx.tamper.builtinProtoTouched === ep.bpTouched) {
            const snapHeap = heapPointerShifted ? persistedState.heap : item.preCbHeap;
            const snap = new Array(item.readLog.size * 2);
            let si = 0;
            for (const rk of item.readLog) {
              snap[si++] = rk;
              snap[si++] = D.overlayGetRaw(snapHeap, rk);
            }
            cb._lastReadSnap = snap;
            cb._lastPromiseEpoch = ep.promise;
            cb._lastMutCount = ep.mutCount;
            cb._lastTamperEpoch = ep.tamper;
            cb._lastBpTouched = ep.bpTouched;
            cb._lastPath = ep.path;
            registerWatchers(cb, snap);
          } else {
            cb._lastReadSnap = null;
            if (item.readLog._fullScan || cb.promiseBox || cbResult.partial ||
                (ctx.budget && ctx.budget.exceeded)) {
              registerWatchers(cb, null);
            } else {
              registerWatchersFromKeys(cb, item.readLog);
            }
            if (shiftedWhileSliced) {
              nextDirty.add(cb);
              iterChanged = true;
            }
          }
          // Only gather live shared heap effects into persistedState —
          // a callback's local SSA registers and unreachable temporary
          // heap allocations are private to its own frame and must not
          // pollute `persistedState`. Skip full mark-and-sweep GC when
          // the callback created zero new heap cell keys.
          let prunedHeap = cleanCbHeap;
          if (cleanCbHeap !== item.preCbHeap) {
            let hasNewCell = false;
            const cbDelta = D.overlaysDelta(item.preCbHeap, cleanCbHeap);
            if (cbDelta && cbDelta.keys) {
              for (const dk of cbDelta.keys) {
                if (!D.overlayGetRaw(item.preCbHeap, dk)) { hasNewCell = true; break; }
              }
            }
            if (hasNewCell) {
              prunedHeap = pruneUnreachableHeapCells(
                cleanCbHeap, persistedState.regs, callbacks, promiseBoxRoots(ctx)
              );
            }
          }
          const cbHeapState = D.deriveState(persistedState, {
            heap: prunedHeap,
            path: cbEnd.path,
            effects: cbEnd.effects,
            assumptionIds: cbEnd.assumptionIds,
            throws: D.EMPTY_THROWS,
            mutationEpoch: null,
            dynIdx: null,
            denseRel: null,
            _hasRefProps: false,
            _fromBlock: undefined,
          });
          // Gather, not plain join: heap cells the callback
          // constrained symbolically keep their formula so a
          // later handler's guard on that cell carries the
          // prerequisite into its path condition. See
          // domain.gatherStates for why that is sound here.
          const merged = applyWiden
            ? D.gatherWidenStates(persistedState, cbHeapState, typeDB)
            : D.gatherStates(persistedState, cbHeapState, typeDB);
          if (!D.stateLeq(merged, persistedState, typeDB)) {
            if (!nextAllDirty) {
              if (merged.path !== persistedState.path) nextAllDirty = true;
              else wakeForHeapDelta(nextDirty, persistedState.heap, merged.heap);
            }
            persistedState = merged;
            iterChanged = true;
            if (applyWiden) fixpointWidened = true;
          }
          // Pick up any callbacks newly registered during this walk (same-pass
          // parity with iterating the live `callbacks` array).
          enqueueNewCallbacks(batch);
        }
        if (budgetBroken) break;
      }
      } finally {
        ctx.walk.activeScheduleItem = null;
        ctx.walk.pausedColdCalleeFns = null;
        ctx.walk.yieldedForColdCallee = null;
      }
      if (budgetBroken || (ctx.budget && ctx.budget.exceeded)) break;
      if ((ctx.epochs.promise || 0) !== promiseEpochAtStart) {
        iterChanged = true;
        nextAllDirty = true;
      }
      if ((ctx.epochs.mutCount || 0) !== mutCountAtStart ||
          (ctx.tamper.epoch || 0) !== tamperEpochAtStart ||
          !!ctx.tamper.builtinProtoTouched !== bpTouchedAtStart ||
          persistedState.path !== pathAtStart) {
        nextAllDirty = true;
      }
      // A callback may publish further entry points on the global object.
      const nCallbacks = callbacks.length;
      if (registerGlobalEntries && ctx.closedWorld !== true) {
        const withEntries = await registerEntryPoints(ctx, persistedState, globalEntryPoints(persistedState, module));
        if (withEntries !== persistedState) {
          const joinedEntries = applyWiden
            ? D.gatherWidenStates(persistedState, withEntries, typeDB)
            : D.joinStates(persistedState, withEntries, typeDB);
          if (!D.stateLeq(joinedEntries, persistedState, typeDB)) {
            if (!nextAllDirty) {
              if (joinedEntries.path !== persistedState.path) nextAllDirty = true;
              else wakeForHeapDelta(nextDirty, persistedState.heap, joinedEntries.heap);
            }
            persistedState = joinedEntries;
            iterChanged = true;
            if (applyWiden) fixpointWidened = true;
          }
        }
      }
      if (callbacks.length !== nCallbacks) iterChanged = true;
      if (!iterChanged) {
        for (let ci = 0; ci < callbacks.length; ci++) {
          if (callbacks[ci]._dirty || !walkedOnce.has(callbacks[ci])) {
            iterChanged = true;
            break;
          }
        }
      }
      dirtyForPass = nextAllDirty ? null : nextDirty;
      if (!iterChanged) break;
    }
    ctx.walk.callbackFixpointWidening = false;
    if (!(ctx.budget && ctx.budget.exceeded)) {
      updateCbProgress(0);
    }
    if (fixpointWidened) {
      ctx.assumptions.raise(
        REASONS.LOOP_WIDENING,
        'whole-program fixpoint over registered callbacks widened ' +
        'to guarantee termination; per-iteration lattice growth ' +
        'was collapsed structurally via the domain widening operator',
        { file: filename, line: 0, col: 0, pos: 0 }
      );
    }
    return persistedState;
  }

  // The whole unit pass (top level + callback fixpoint) repeats only
  // when a top-level await read a promise that a later callback
  // settled with more than the await saw: an await cannot be
  // resumed on its own, so the job containing it is walked again.
  // Promise boxes only grow, so this terminates with the lattice.
  let topPass = 0;
  for (;;) {
    topPass++;
    ctx.events.awaitReads = null;
    ctx.walk.callbackFixpointWidening = topPass > 1;
    // Pass 0: module top. When a budget is active, reserve 25% of the budget
    // for already-registered callbacks (`onlyWhenCallbacks: true`) so a heavy
    // loop later in `module.top` cannot starve event/timer/promise handlers;
    // when zero callbacks are registered, `module.top` uses 100% of the budget.
    const topBudget = ctx.budget;
    const reserveSlice = topBudget
      ? {
          deadlineMs: topBudget.timeoutMs != null
            ? (topBudget.startedAt + Math.floor(topBudget.timeoutMs * TOP_CALLBACK_RESERVE_FRACTION))
            : null,
          totalStepLimit: topBudget.stepLimit != null
            ? Math.max(1, Math.floor(topBudget.stepLimit * TOP_CALLBACK_RESERVE_FRACTION))
            : null,
          onlyWhenCallbacks: true,
        }
      : null;
    const topSession = createWorklistSession(module, module.top, initialState, ctx);
    ctx.walk.callbackProgress = {
      phase: 'top-level',
      total: (ctx.events.registeredCallbacks || []).length,
      completed: ctx.walk.callbackProgress ? ctx.walk.callbackProgress.completed : 0,
      remaining: (ctx.events.registeredCallbacks || []).length,
    };
    const scriptRegions = (module.top && Array.isArray(module.top.scriptRegions) &&
      module.top.scriptRegions.length >= 2 && topBudget)
      ? module.top.scriptRegions
      : null;
    let anyScriptSliced = false;
    ctx.walk.inTopLevelWalk = true;
    ctx.walk.activeTopScriptFile = null;
    let pausedTopScriptFile = null;
    try {
      checkAborted(ctx.signal);
      if (scriptRegions) {
        const topDeadlineMs = topBudget.timeoutMs != null
          ? (topBudget.startedAt + Math.floor(topBudget.timeoutMs * TOP_CALLBACK_RESERVE_FRACTION))
          : null;
        const topStepLimit = topBudget.stepLimit != null
          ? Math.max(1, Math.floor(topBudget.stepLimit * TOP_CALLBACK_RESERVE_FRACTION))
          : null;
        const fileInstrCounts = new Map();
        const srcMap = module && module.sourceMap;
        const addFileInstrs = (fn) => {
          if (!fn || !fn.cfg || !fn.cfg.blocks) return;
          for (const b of fn.cfg.blocks.values()) {
            if (!b || !b.instructions) continue;
            for (let ii = 0; ii < b.instructions.length; ii++) {
              const ins = b.instructions[ii];
              const loc = srcMap && ins && ins._id != null ? srcMap.get(ins._id) : null;
              const f = (loc && loc.file) || (fn.loc && fn.loc.file) || null;
              if (f) fileInstrCounts.set(f, (fileInstrCounts.get(f) || 0) + 1);
            }
          }
        };
        addFileInstrs(module.top);
        if (Array.isArray(module.functions)) {
          for (let fi = 0; fi < module.functions.length; fi++) {
            const fn = module.functions[fi];
            if (fn && fn !== module.top) addFileInstrs(fn);
          }
        }
        const fileRegionCounts = new Map();
        for (let si = 0; si < scriptRegions.length; si++) {
          const rf = scriptRegions[si].filename;
          fileRegionCounts.set(rf, (fileRegionCounts.get(rf) || 0) + 1);
        }
        const scriptWeights = scriptRegions.map(r => {
          const total = fileInstrCounts.get(r.filename) || 0;
          const cnt = fileRegionCounts.get(r.filename) || 1;
          return Math.max(1, Math.ceil(total / cnt));
        });
        for (let si = 0; si < scriptRegions.length; si++) {
          if (ctx.budget && ctx.budget.exceeded) break;
          checkAborted(ctx.signal);
          const reg = scriptRegions[si];
          const remScripts = scriptRegions.length - si;
          if (si < scriptRegions.length - 1) {
            const nowMs = Date.now();
            const remMs = topDeadlineMs != null ? Math.max(0, topDeadlineMs - nowMs) : null;
            const curSteps = ctx.budget ? (ctx.budget.steps || 0) : 0;
            const remSteps = topStepLimit != null ? Math.max(0, topStepLimit - curSteps) : null;
            let remWeight = 0;
            for (let wi = si; wi < scriptWeights.length; wi++) remWeight += scriptWeights[wi];
            const equalFrac = 1 / remScripts;
            const weightFrac = remWeight > 0 ? (scriptWeights[si] / remWeight) : equalFrac;
            const sliceFrac = (equalFrac + weightFrac) / 2;
            const scriptSlice = {
              deadlineMs: remMs != null
                ? (nowMs + Math.max(1, Math.min(remMs, Math.max(50, Math.floor(remMs * sliceFrac)))))
                : null,
              totalStepLimit: remSteps != null
                ? (curSteps + Math.max(1, Math.floor(remSteps * sliceFrac)))
                : null,
              stopAtBlockId: reg.afterBlockId,
            };
            result = await stepWorklistSession(topSession, scriptSlice);
            pausedTopScriptFile = ctx.walk.activeTopScriptFile;
            if (result && result.stoppedAtBlock) {
              continue;
            }
            if (result && result.sliced) {
              anyScriptSliced = true;
              ctx.assumptions.raise(
                REASONS.BUDGET_EXCEEDED,
                'classic script ' + reg.filename + ' exceeded its fair per-script budget slice; ' +
                'advancing to subsequent scripts so later page code is not starved',
                { file: reg.filename || filename, line: 0, col: 0, pos: 0 }
              );
              const liveTop = D.freezeState(
                ctx.walk.liveTopState || result.liveState || topSession.getLatestState() || initialState
              );
              topSession.advanceToBlock(reg.afterBlockId, liveTop);
              continue;
            }
            break;
          } else {
            result = await stepWorklistSession(topSession, reserveSlice);
            pausedTopScriptFile = ctx.walk.activeTopScriptFile;
          }
        }
      } else {
        result = await stepWorklistSession(topSession, reserveSlice);
        pausedTopScriptFile = ctx.walk.activeTopScriptFile;
      }
    } finally {
      ctx.walk.inTopLevelWalk = false;
      ctx.walk.activeTopScriptFile = null;
    }
    if (result && result.sliced) {
      const liveTop = D.freezeState(ctx.walk.liveTopState || result.liveState || topSession.getLatestState() || initialState);
      const cbAfterPause = await runCallbackFixpoint(liveTop, topPass, false);
      if (ctx.budget && ctx.budget.exceeded) {
        const partialTop = topSession.finalize(true);
        result = Object.assign({}, partialTop, {
          exitState: cbAfterPause || partialTop.exitState || liveTop,
          partial: true,
        });
        break;
      }
      ctx.walk.callbackProgress = Object.assign({}, ctx.walk.callbackProgress || { total: 0, completed: 0, remaining: 0 }, {
        phase: 'top-level',
      });
      ctx.walk.inTopLevelWalk = true;
      ctx.walk.activeTopScriptFile = pausedTopScriptFile;
      try {
        checkAborted(ctx.signal);
        result = await stepWorklistSession(topSession, null);
      } finally {
        ctx.walk.inTopLevelWalk = false;
        ctx.walk.activeTopScriptFile = null;
      }
    }
    if (anyScriptSliced && result && !result.partial) {
      result = Object.assign({}, result, { partial: true });
    }
    if (result.thrownStates && result.thrownStates.length > 0) {
      const topEnd = jobEndState(result, typeDB);
      if (topEnd) result = Object.assign({}, result, { exitState: topEnd });
    }
    // Entry points: exports and functions published on the global
    // object join the registered callbacks in open-world mode.
    // Under `closedWorld: true` the analyzed input is the complete
    // program (no unseen external callers exist), so uncalled exports
    // and global library methods are not synthetically invoked with
    // opaque arguments; an explicit environmental assumption records
    // any skipped entry points.
    if (result.exitState) {
      const eps = exportedEntryPoints(module, result.exitState, unitRootFiles)
        .concat(globalEntryPoints(result.exitState, module));
      if (ctx.closedWorld === true) {
        if (eps.length > 0) {
          ctx.assumptions.raise(
            REASONS.ENVIRONMENTAL,
            'closed-world analysis assumes ' + eps.length +
              ' exported/global entry point(s) are not invoked by unseen external callers',
            { file: filename, line: 0, col: 0, pos: 0 }
          );
        }
      } else {
        const withEntries = await registerEntryPoints(ctx, result.exitState, eps);
        if (withEntries !== result.exitState) {
          result = Object.assign({}, result, { exitState: withEntries });
        }
      }
    }

    // Pass 1..N: whole-program fixpoint over registered callbacks.
    if (result.exitState && (ctx.events.registeredCallbacks || []).length > 0 && !(ctx.budget && ctx.budget.exceeded)) {
      const persistedState = await runCallbackFixpoint(result.exitState, topPass, true);
      result = Object.assign({}, result, { exitState: persistedState });
    }
    if (ctx.budget && ctx.budget.exceeded) break;
    if (!hasStaleAwaitReads(ctx)) break;
  }

  // Flush any detached `HTMLAnchorElement` / `HTMLAreaElement` (`cel:`) flows
  // that escaped into surviving top-level bindings, globals, exports, or
  // registered callbacks (so later scripts or event handlers can still attach
  // or activate them), while suppressing unreachable function-local URL-parser
  // temporaries.
  if (result && result.exitState) {
    flushEscapedDetachedAnchors(ctx, module, result.exitState);
  }

  // Opt-in uncalled-function TypeDB pass (used by dom-convert so even
  // uncalled helpers receive full TypeDB resolution for DOM vs plain-object
  // discrimination without emitting reachable taint flows or assumptions).
  if (options.includeUncalledFunctions && module.functions && result && result.exitState &&
      !(ctx.budget && ctx.budget.exceeded)) {
    ctx.walk.callbackProgress = Object.assign({}, ctx.walk.callbackProgress || { total: 0, completed: 0, remaining: 0 }, {
      phase: 'uncalled-functions',
    });
    await runUncalledFunctionsPass(module, ctx, result.exitState, filename);
  }

  const cp = ctx.walk.callbackProgress;
  const activeFn = (ctx.walk.fnStack && ctx.walk.fnStack.length > 0)
    ? ctx.walk.fnStack[ctx.walk.fnStack.length - 1]
    : null;
  const regTotal = (ctx.events.registeredCallbacks || []).length;
  const scheduleProgress = cp ? Object.freeze({
    phase: cp.phase,
    activeFnId: (activeFn && activeFn.id) || null,
    callbacks: Object.freeze({
      total: Math.max(cp.total || 0, regTotal),
      completed: cp.completed || 0,
      remaining: cp.phase === 'top-level'
        ? Math.max(cp.remaining || 0, Math.max(0, regTotal - (cp.completed || 0)))
        : (cp.remaining || 0),
    }),
  }) : null;
  if (result && typeof result === 'object') {
    result = Object.assign({}, result, { scheduleProgress });
  }

  return result;
}

module.exports = {
  computeUnitRootFiles,
  createAnalysisContext,
  runUnitFixpoint,
};
