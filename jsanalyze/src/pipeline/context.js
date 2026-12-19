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

  const config = Object.freeze({
    module,
    typeDB,
    taintEnabled,
    smtTimeoutMs: env.smtTimeoutMs,
    accept: env.accept,
    htmlDomIndex: env.htmlDomIndex || null,
    externalImportSites: env.externalImportSites || null,
    signal,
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
  createAnalysisContext,
};
