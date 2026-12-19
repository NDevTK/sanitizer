// pipeline/context.js — Canonical AnalysisContext schema & factory.
//
// Centralizes initialization of every field on the per-unit analysis `ctx`
// so engine submodules do not lazily attach undocumented properties ad hoc.
// Fields are organized into five documented groups:
//   1. `config`   — frozen immutable configuration (`module`, `typeDB`, `accept`, …)
//   2. `outputs`  — collected trace observations (`taintFlows`, `calls`, …)
//   3. Engine hooks (`_analyseFunction`, `assumptions`, `solverCheckPathSat`, …)
//   4. Per-call dynamic frame slots (managed by `transfer/frame-env.js`)
//   5. Whole-program runtime registries, symbol/delivery caches, and counters
//
// Strictly iterative; zero catch clauses.

'use strict';

const DEFAULT_TYPEDB = require('../default-typedb.js');

/**
 * Construct a standard `AbortError` when an `AbortSignal` has fired.
 * @param {AbortSignal} signal
 * @returns {Error}
 */
function createAbortError(signal) {
  const reason = signal && signal.reason;
  const msg = (reason && typeof reason === 'object' && typeof reason.message === 'string')
    ? reason.message
    : (typeof reason === 'string' && reason.length > 0 ? reason : 'jsanalyze: analysis aborted');
  const err = new Error(msg);
  err.name = 'AbortError';
  err.code = 'ABORT_ERR';
  if (reason !== undefined) err.cause = reason;
  return err;
}

/**
 * Throw `AbortError` immediately if `signal` has been aborted.
 * @param {AbortSignal | null | undefined} signal
 */
function checkAborted(signal) {
  if (signal && signal.aborted) {
    throw createAbortError(signal);
  }
}

/**
 * Create a mutable per-analyze budget tracker for opt-in `options.budget`.
 * Returns `null` when no budget was requested (preserving exact unbounded
 * D14 fixpoint semantics by default).
 * @param {{ timeoutMs?: number, worklistSteps?: number } | null | undefined} budgetOpt
 * @returns {object | null}
 */
function createBudgetState(budgetOpt) {
  if (!budgetOpt || typeof budgetOpt !== 'object') return null;
  const hasTimeout = budgetOpt.timeoutMs != null;
  const hasSteps = budgetOpt.worklistSteps != null;
  if (!hasTimeout && !hasSteps) return null;
  const startedAt = Date.now();
  return {
    startedAt,
    timeoutMs: hasTimeout ? budgetOpt.timeoutMs : null,
    deadlineMs: hasTimeout ? startedAt + budgetOpt.timeoutMs : null,
    stepLimit: hasSteps ? budgetOpt.worklistSteps : null,
    steps: 0,
    exceeded: null,
  };
}

function budgetLocForFn(fn) {
  const loc = (fn && (fn.location || fn.loc)) || null;
  if (loc && loc.file) {
    return {
      file: loc.file,
      line: loc.line || 0,
      col: loc.col || 0,
      pos: loc.pos || 0,
    };
  }
  return { file: '<budget>', line: 0, col: 0, pos: 0 };
}

/**
 * Check whether an opt-in caller budget has been exhausted.
 * When `countStep` is true, increments the worklist dispatch counter first.
 * @param {object | null | undefined} budget
 * @param {object | null | undefined} fn
 * @param {number | null | undefined} blockId
 * @param {boolean} [countStep]
 * @returns {boolean}
 */
function checkBudget(budget, fn, blockId, countStep) {
  if (!budget) return false;
  if (budget.exceeded) return true;
  if (countStep) budget.steps++;
  if (budget.stepLimit != null && budget.steps > budget.stepLimit) {
    budget.exceeded = Object.freeze({
      kind: 'worklist-steps',
      limit: budget.stepLimit,
      observed: budget.steps,
      fnId: (fn && fn.id) || null,
      fnName: (fn && fn.name) || '<anonymous>',
      blockId: blockId != null ? blockId : null,
      loc: Object.freeze(budgetLocForFn(fn)),
    });
    return true;
  }
  if (budget.deadlineMs != null && (!countStep || (budget.steps & 15) === 0)) {
    const now = Date.now();
    if (now >= budget.deadlineMs) {
      budget.exceeded = Object.freeze({
        kind: 'timeout',
        limit: budget.timeoutMs,
        observed: now - budget.startedAt,
        fnId: (fn && fn.id) || null,
        fnName: (fn && fn.name) || '<anonymous>',
        blockId: blockId != null ? blockId : null,
        loc: Object.freeze(budgetLocForFn(fn)),
      });
      return true;
    }
  }
  return false;
}

/**
 * Create a mutable per-analyze profiler for opt-in `options.profile === true`.
 * @returns {object}
 */
function createProfiler() {
  return {
    startedAt: Date.now(),
    stages: {
      prepareMs: 0,
      parseIrMs: 0,
      worklistMs: 0,
      finalizeMs: 0,
    },
    cache: {
      moduleHits: 0,
      moduleMisses: 0,
      externalHits: 0,
      externalMisses: 0,
    },
    totalSteps: 0,
    totalCalls: 0,
    summaryHits: 0,
    widenings: 0,
    maxVariantsAtBlock: 0,
    maxCallDepth: 0,
    byFn: new Map(),
    timeStack: [],
  };
}

function getOrCreateFnStat(profiler, fn) {
  const key = (fn && fn.id) ? fn.id : '<unknown>';
  let st = profiler.byFn.get(key);
  if (!st) {
    const loc = (fn && (fn.location || fn.loc)) || null;
    st = {
      fnId: key,
      name: (fn && fn.name) || '<anonymous>',
      file: (loc && loc.file) || '<unknown>',
      line: (loc && loc.line) || 0,
      steps: 0,
      calls: 0,
      summaryHits: 0,
      widenings: 0,
      maxVariants: 0,
      maxVariantsBlockId: null,
      selfMs: 0,
    };
    profiler.byFn.set(key, st);
  }
  return st;
}

function profilerEnterFn(profiler, fn, depth) {
  profiler.totalCalls++;
  if (depth > profiler.maxCallDepth) profiler.maxCallDepth = depth;
  const st = getOrCreateFnStat(profiler, fn);
  st.calls++;
  const now = Date.now();
  profiler.timeStack.push({ st, startedAt: now, childMs: 0 });
  return st;
}

function profilerLeaveFn(profiler) {
  const frame = profiler.timeStack.pop();
  if (!frame) return;
  const elapsed = Date.now() - frame.startedAt;
  const selfDelta = elapsed > frame.childMs ? elapsed - frame.childMs : 0;
  frame.st.selfMs += selfDelta;
  if (profiler.timeStack.length > 0) {
    profiler.timeStack[profiler.timeStack.length - 1].childMs += elapsed;
  }
}

function profilerRecordSummaryHit(profiler, fn) {
  profiler.summaryHits++;
  const st = getOrCreateFnStat(profiler, fn);
  st.summaryHits++;
}

function finalizeProfilerStats(profiler, budget) {
  const hotspots = Array.from(profiler.byFn.values())
    .sort((a, b) => (b.steps - a.steps) || (b.selfMs - a.selfMs) || (b.calls - a.calls))
    .map(s => Object.freeze({
      fnId: s.fnId,
      name: s.name,
      file: s.file,
      line: s.line,
      steps: s.steps,
      calls: s.calls,
      summaryHits: s.summaryHits,
      widenings: s.widenings,
      maxVariants: s.maxVariants,
      maxVariantsBlockId: s.maxVariantsBlockId,
      selfMs: s.selfMs,
    }));
  return Object.freeze({
    durationMs: Date.now() - profiler.startedAt,
    stages: Object.freeze({
      prepareMs: profiler.stages.prepareMs,
      parseIrMs: profiler.stages.parseIrMs,
      worklistMs: profiler.stages.worklistMs,
      finalizeMs: profiler.stages.finalizeMs,
    }),
    worklist: Object.freeze({
      totalSteps: profiler.totalSteps,
      totalCalls: profiler.totalCalls,
      summaryHits: profiler.summaryHits,
      widenings: profiler.widenings,
      maxVariantsAtBlock: profiler.maxVariantsAtBlock,
      maxCallDepth: profiler.maxCallDepth,
    }),
    cache: Object.freeze({
      moduleHits: profiler.cache.moduleHits,
      moduleMisses: profiler.cache.moduleMisses,
      externalHits: profiler.cache.externalHits,
      externalMisses: profiler.cache.externalMisses,
    }),
    budgetExceeded: (budget && budget.exceeded) || null,
    hotspots: Object.freeze(hotspots),
  });
}

/**
 * Construct a fresh per-unit `AnalysisContext` with every documented slot
 * explicitly initialized to its canonical starting value.
 *
 * @param {object} module
 * @param {object} options
 * @param {object} env
 * @param {Function} analyseFunction
 * @returns {object}
 */
function createAnalysisContext(module, options, env, analyseFunction) {
  const watchers = (options && options.watchers) || null;
  const typeDB = (options && options.typeDB) || DEFAULT_TYPEDB;
  const taintEnabled = !options || options.taint !== false;
  const signal = (env && env.signal) || (options && options.signal) || null;
  const budget = (env && env.budget) || null;
  const profiler = (env && env.profiler) || null;

  const config = Object.freeze({
    module,
    typeDB,
    taintEnabled,
    smtTimeoutMs: env.smtTimeoutMs,
    accept: env.accept,
    htmlDomIndex: env.htmlDomIndex || null,
    externalImportSites: env.externalImportSites || null,
    signal,
    budget,
    profiler,
  });

  const outputs = Object.freeze({
    taintFlows: [],
    taintEscapes: [],
    innerHtmlAssignments: [],
    walkedHtmlSites: [],
    calls: [],
    stringLiterals: [],
    domMutations: [],
  });

  return {
    // Structured read-only group handles
    config,
    outputs,

    // 1. Immutable configuration (flat aliases for zero-overhead hot reads)
    module,
    typeDB,
    taintEnabled,
    smtTimeoutMs: env.smtTimeoutMs,
    accept: env.accept,
    htmlDomIndex: env.htmlDomIndex || null,
    externalImportSites: env.externalImportSites || null,
    signal,
    budget,
    profiler,

    // 2. Engine hooks & callbacks
    _analyseFunction: analyseFunction,
    assumptions: env.assumptions,
    solverCheckPathSat: env.solverCheckPathSat || null,
    onCall: (watchers && typeof watchers.onCall === 'function') ? watchers.onCall : null,
    onFinding: (watchers && typeof watchers.onFinding === 'function') ? watchers.onFinding : null,

    // 3. Output collectors (shared references with `ctx.outputs`)
    taintFlows: outputs.taintFlows,
    taintEscapes: outputs.taintEscapes,
    innerHtmlAssignments: outputs.innerHtmlAssignments,
    walkedHtmlSites: outputs.walkedHtmlSites,
    calls: outputs.calls,
    stringLiterals: outputs.stringLiterals,
    domMutations: outputs.domMutations,

    // 4. Monotonic IDs & epoch counters
    nextObjId: 0,
    nextSymId: env.nextSymId || 0,
    nextFlowId: env.nextFlowId || 1,
    _flowEmitCount: 0,
    _pathObsSeq: 0,
    _pathPrunedSeq: 0,
    _sinkObsSeq: 0,
    _mutSeq: 0,
    _mutCount: 0,
    _promiseEpoch: 0,
    _tamperEpoch: 0,
    _refinementEpoch: 0,
    _walkDepth: 0,
    _activeArgsCount: new Map(),
    _baseUrlSymSeq: 0,

    // 5. Per-call dynamic frame slots (save/restored via transfer/frame-env.js)
    _currentThisValue: null,
    _currentNewTarget: null,
    _liveSlots: null,
    _slotReadLog: null,
    _branchTestSyms: null,
    _envCells: null,
    _currentHandlerContext: null,
    _currentEffectiveArgs: null,
    _currentRestEntry: null,
    _frameArgsIds: null,
    _currentGeneratorYields: null,
    currentPath: null,
    currentBlockId: null,
    _currentFnId: null,
    _activeForInKey: null,
    _currentInstr: null,
    _currentCallInstr: null,
    _curInstrId: null,
    _instrThrew: false,
    _callSplitStates: null,
    _stateAssumptionIds: null,
    _inCustomIter: false,
    _inToPrimitive: false,
    _currentGeneratorNextArg: null,
    _currentGeneratorThrowArg: null,

    // 6. Whole-program runtime tables, registries & dedup indices
    _invokedFns: new Set(),
    _registeredCallbacks: [],
    _registeredCallbackKeys: new Set(),
    _registeredCallbackBySite: new Map(),
    _registeredCallbackByBaseSite: new Map(),
    _syncInvokedZeroArgFns: new Set(),
    _entryClassesDone: new Set(),
    _promiseResolveBoxes: new Map(),
    _awaitReads: [],
    _channelListeners: new Map(),
    _channelMessages: new Map(),
    _channelFired: new Set(),
    _customEventListeners: new Map(),
    _dispatchedEvents: new Map(),
    _dispatchedFired: new Set(),
    _generatorMeta: new Map(),
    _escapedObjIds: new Set(),
    _escapedArgsIds: new Set(),
    _singletonObjIds: new Set(),
    _multiAllocObjIds: new Set(),
    _seenSingletonKeyIds: new Set(),
    _multiSingletonKeyIds: new Set(),
    _filterMeta: null,
    _joinedSplitMeta: null,
    _ownKeyCellUids: null,
    _ownKeyCellUidSeq: 0,
    _singletonKeyPatterns: new Map(),
    _accessorSlotKeys: new Set(),
    _accessorSlotKeysWildcard: false,
    _builtinProtoTouched: false,
    _protoWrites: null,
    _opaqueMetaMutated: false,
    _tamperedMethodNames: new Set(),
    _tamperedReceivers: new Set(),
    _mutatedLastIndexRegexes: new Set(),
    _symbolTable: Object.create(null),
    _symCache: new Map(),
    _symChildren: Object.create(null),
    _deliveryByLabel: Object.create(null),
    _deliveryByAssumptionId: Object.create(null),
    _originSymsByEvent: Object.create(null),
    _emittedFlowsByKey: new Map(),
    _unconstrainedFlows: new WeakSet(),
    _taintEscapesByKey: new Map(),
    _callsByKey: new Map(),
    _domMutationsByKey: new Map(),
    _stringLiteralKeys: new Set(),
    _calledParamAssumptions: new Set(),
    _calledParamAssumptionIds: Object.create(null),
    _fnMayBe: Object.create(null),
    _reachedBlocks: new Set(),
    _fnStack: [],
    _fnActStack: [],
    _fnActSeq: 0,
    _liveTopState: null,
    _inTopLevelWalk: false,
    _callbackFixpointWidening: false,
    _domTypeCache: new Map(),
    _domNodeTypeCache: new Map(),
    _paramIdSet: new Set(),
    _jobKey: null,
    _jobInvalidated: null,

    // 7. Job-generation & opaque-mutation tracking (owned by src/generations.js)
    _gen: null,
    _aliasGroups: null,
    _aliasGroupOf: null,
    _jobSensitiveFns: null,
    _mutatedGroups: null,
    _mutatedSyms: null,
    _refinedGroups: null,
    _refinedUnnamed: false,
    _hasRefinements: false,

    // 8. Cooperative cancellation (see `abortYieldDue` in src/worklist.js)
    _lastAbortYieldAt: Date.now(),
  };
}

module.exports = {
  createAbortError,
  checkAborted,
  createBudgetState,
  checkBudget,
  createProfiler,
  profilerEnterFn,
  profilerLeaveFn,
  profilerRecordSummaryHit,
  finalizeProfilerStats,
  createAnalysisContext,
};
