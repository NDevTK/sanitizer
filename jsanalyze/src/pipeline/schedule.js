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

const { analyseFunction } = require('../worklist.js');
const { AssumptionTracker, REASONS } = require('../assumptions.js');
const D = require('../domain.js');
const { overlayEntries } = D;
const {
  walkRegisteredCallback, hasStaleAwaitReads, promiseBoxRoots, registerEntryPoints,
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
      if (cb.resolvedCaptures) {
        for (let j = 0; j < cb.resolvedCaptures.length; j++) {
          const rc = cb.resolvedCaptures[j];
          if (!rc) continue;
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
        }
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
      pushVal(v.boundCall.target);
      pushVal(v.boundCall.thisArg);
      if (v.boundCall.args) {
        for (let i = 0; i < v.boundCall.args.length; i++) pushVal(v.boundCall.args[i]);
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

function computeUnitRootFiles(unit, workingFiles, importMap, resolveOpts) {
  if (!unit.order || !unit.isEsModuleGroup) return null;
  const imported = new Set();
  for (const f of unit.order) {
    for (const dep of extractStaticModuleDeps(f, workingFiles[f], workingFiles, importMap, resolveOpts)) imported.add(dep);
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
      if (Array.isArray(ufn.captures) && exitState.regs) {
        for (const cap of ufn.captures) {
          if (!cap || cap.innerReg == null) continue;
          const outerV = cap.finalOuterReg != null
            ? D.getReg(exitState, cap.finalOuterReg)
            : (cap.outerReg != null ? D.getReg(exitState, cap.outerReg) : null);
          if (outerV && outerV.kind !== D.V.BOTTOM) {
            uInit = D.setReg(uInit, cap.innerReg, outerV);
          }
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

async function runUnitFixpoint(module, ctx, options, filename, unitRootFiles, walkCallbackGuarded) {
  const initialState = D.createState();
  const typeDB = ctx.typeDB;
  let result;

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
    // Pass 0: module top. During this walk, every callback
    // registration (addEventListener, .then, setTimeout-
    // with-function, etc.) records a CallbackRegistration on
    // ctx.events.registeredCallbacks — but walkCallback no longer
    // WALKS the callback here. The fixpoint loop below walks
    // every registered callback repeatedly against the
    // accumulated post-top heap until the global state stops
    // changing.
    //
    // An uncaught throw ends the top-level job, not the program:
    // what it did before throwing persists, and every callback
    // it registered still runs (see "Jobs" above).
    ctx.walk.inTopLevelWalk = true;
    try {
      checkAborted(ctx.signal);
      result = await analyseFunction(module, module.top, initialState, ctx);
    } finally {
      ctx.walk.inTopLevelWalk = false;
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

    // Pass 1..N: whole-program fixpoint. Every registered
    // callback re-walks with the current persistedState; its
    // exit state joins in on the first pass, then WIDENS on
    // every subsequent pass. The loop terminates when no
    // callback's walk adds new state (fixpoint reached).
    //
    // Termination is STRUCTURAL, not capped by a magic
    // iteration count:
    //
    //   * On iteration 1 we pure-join each callback's exit
    //     into persistedState — standard abstract-interpretation
    //     gathering step.
    //   * On iteration 2+ we widen instead of joining.
    //     src/domain.js's `widen` operator satisfies the
    //     widening-theorem contract: chains under widen have
    //     FINITE HEIGHT (interval bounds fold to ±∞ in one
    //     step; OneOf unions cap structurally via the domain's
    //     lattice, not a numeric cap; object shapes saturate
    //     to opaque).
    //   * Therefore the chain persisted_1 ⊑ persisted_2 ⊑ ...
    //     stabilises in a bounded number of steps bounded by
    //     the lattice height — a STRUCTURAL property of the
    //     program, not a tuned constant.
    //
    // When the fixpoint widens at all, we raise a single
    // LOOP_WIDENING assumption so consumers running with
    // exact mode (accept set without loop-widening) see that
    // precision was traded for termination.
    let persistedState = result.exitState;
    if (persistedState && module.top && module.top._finalSlotRegs) {
      const topEnvFields = Object.create(null);
      let anyTopSlot = false;
      for (const sk in module.top._finalSlotRegs) {
        const v = D.getReg(persistedState, module.top._finalSlotRegs[sk]);
        if (v && v.kind !== D.V.BOTTOM) {
          topEnvFields[sk] = v;
          anyTopSlot = true;
        }
      }
      if (anyTopSlot) {
        const topEnvCell = Object.freeze({
          kind: 'Env',
          fields: Object.freeze(topEnvFields),
          typeName: null,
          origin: null,
        });
        persistedState = D.withHeap(
          persistedState,
          D.overlaySet(persistedState.heap, 'env:' + module.top.id, topEnvCell)
        );
      }
    }
    const callbacks = ctx.events.registeredCallbacks || [];
    if (callbacks.length > 0 && persistedState && !(ctx.budget && ctx.budget.exceeded)) {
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
        for (let pi = 0; pi < passList.length; pi++) {
          const cb = passList[pi];
          checkAborted(ctx.signal);
          if (ctx.budget && checkBudget(ctx.budget, cb && cb.fn, null, false)) break;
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
          const cbReadLog = new Set();
          const preCbHeap = D.overlayWithoutReadLog(persistedState.heap);
          const cbWalkState = D.withHeap(persistedState, D.overlayWithReadLog(preCbHeap, cbReadLog));
          cb._dirty = false;
          walkedOnce.add(cb);
          const cbResult = await walkCallbackGuarded(ctx, cb, cbWalkState, walkRegisteredCallback);
          if (!cbResult) { registerWatchers(cb, null); continue; }
          // A handler that ends in an uncaught throw still leaves
          // behind whatever it wrote before throwing.
          const cbEnd = jobEndState(cbResult, typeDB);
          if (!cbEnd) { registerWatchers(cb, null); continue; }
          const cleanCbHeap = D.overlayWithoutReadLog(cbEnd.heap);
          if (!cbReadLog._fullScan && !cb.promiseBox &&
              (ctx.epochs.promise || 0) === curPromiseEp &&
              (ctx.epochs.mutCount || 0) === curMutCount &&
              (ctx.tamper.epoch || 0) === curTamperEp &&
              !!ctx.tamper.builtinProtoTouched === curBpTouched) {
            const snap = new Array(cbReadLog.size * 2);
            let si = 0;
            for (const rk of cbReadLog) {
              snap[si++] = rk;
              snap[si++] = D.overlayGetRaw(preCbHeap, rk);
            }
            cb._lastReadSnap = snap;
            cb._lastPromiseEpoch = curPromiseEp;
            cb._lastMutCount = curMutCount;
            cb._lastTamperEpoch = curTamperEp;
            cb._lastBpTouched = curBpTouched;
            cb._lastPath = persistedState.path;
            registerWatchers(cb, snap);
          } else {
            cb._lastReadSnap = null;
            registerWatchers(cb, null);
          }
          // Only gather live shared heap effects into persistedState —
          // a callback's local SSA registers and unreachable temporary
          // heap allocations are private to its own frame and must not
          // pollute `persistedState`. Skip full mark-and-sweep GC when
          // the callback created zero new heap cell keys.
          let prunedHeap = cleanCbHeap;
          if (cleanCbHeap !== preCbHeap) {
            let hasNewCell = false;
            const cbDelta = D.overlaysDelta(preCbHeap, cleanCbHeap);
            if (cbDelta && cbDelta.keys) {
              for (const dk of cbDelta.keys) {
                if (!D.overlayGetRaw(preCbHeap, dk)) { hasNewCell = true; break; }
              }
            }
            if (hasNewCell) {
              prunedHeap = pruneUnreachableHeapCells(
                cleanCbHeap, persistedState.regs, callbacks, promiseBoxRoots(ctx)
              );
            }
          }
          const cbHeapState = Object.freeze({
            regs: persistedState.regs,
            heap: prunedHeap,
            path: cbEnd.path,
            effects: cbEnd.effects,
            assumptionIds: cbEnd.assumptionIds,
            callStack: persistedState.callStack,
            _frozen: true,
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
          for (let ni = 0; ni < callbacks.length; ni++) {
            const nc = callbacks[ni];
            if (!walkedOnce.has(nc) && !passSet.has(nc)) {
              passSet.add(nc);
              passList.push(nc);
            }
          }
        }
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
        if (ctx.closedWorld !== true) {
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
        dirtyForPass = nextAllDirty ? null : nextDirty;
        if (!iterChanged) break;
      }
      ctx.walk.callbackFixpointWidening = false;
      if (fixpointWidened) {
        ctx.assumptions.raise(
          REASONS.LOOP_WIDENING,
          'whole-program fixpoint over registered callbacks widened ' +
          'to guarantee termination; per-iteration lattice growth ' +
          'was collapsed structurally via the domain widening operator',
          { file: filename, line: 0, col: 0, pos: 0 }
        );
      }
      result = Object.assign({}, result, { exitState: persistedState });
    }
    if (ctx.budget && ctx.budget.exceeded) break;
    if (!hasStaleAwaitReads(ctx)) break;
  }

  // Opt-in uncalled-function TypeDB pass (used by dom-convert so even
  // uncalled helpers receive full TypeDB resolution for DOM vs plain-object
  // discrimination without emitting reachable taint flows or assumptions).
  if (options.includeUncalledFunctions && module.functions && result && result.exitState &&
      !(ctx.budget && ctx.budget.exceeded)) {
    await runUncalledFunctionsPass(module, ctx, result.exitState, filename);
  }

  return result;
}

module.exports = {
  computeUnitRootFiles,
  createAnalysisContext,
  runUnitFixpoint,
};
