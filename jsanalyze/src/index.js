// index.js — public entry point for jsanalyze
//
// Exposes `analyze()`, `createAnalyzer()`, and the public namespaces
// (`query`, `ast`, `smt`, `z3`, `html`, `external`, `defaultTypeDB`).
// Consumers should depend on this file only; internal modules (`pipeline/*`,
// `ir/*`, `domain/*`, `worklist`, `transfer/*`) are implementation details.
//
// The analysis pipeline is split into three cohesive stages under `src/pipeline/`:
//   1. `prepare.js`  — input normalization, HTML/script/handler extraction,
//                      external script/ES-import loading, topological unit plan
//   2. `schedule.js` — per-unit top-level walk, entry points, whole-program
//                      callback fixpoint with structural widening & heap GC
//   3. `finalize.js` — Trace projection (ValueView.projectValue), location
//                      remapping, Z3 post-pass refutation, assumption filtering
//
// All three engine fault-isolation boundaries live in this file (`buildUnit`,
// `runUnitWalk`, `walkCallbackGuarded`) so every `catch` in `src/` is paired
// with a warning + soundness assumption in one auditable place.

'use strict';

const { buildModule, buildProjectModule } = require('./ir.js');
const { parseModule, tokenize: tokenizeJs } = require('./parse.js');
const { AssumptionTracker, REASONS, SEVERITIES, DEFAULT_ACCEPT, defaultAcceptCopy } = require('./assumptions.js');
const { freezeSet } = require('./immutable.js');
const SMT = require('./smt.js');
const Z3 = require('./z3.js');
const HTML_ENTITIES = require('./html/entities.js');
const HTML_TREE = require('./html/tree-builder.js');
const HTML_SERIALIZE = require('./html/serialize.js');
const DEFAULT_TYPEDB = require('./default-typedb.js');
const NODE_TYPEDB = require('./node-typedb.js');
const { extendTypeDB: _extendTypeDB, createTypeDB } = require('./typedb.js');
const query = require('./query.js');
const AST = require('./ast-scope.js');
const EXTERNAL = require('./external.js');
const BOUNDS = require('./bounds.js');

const {
  normalizeInputFiles,
  prepareAnalysis,
  isExecutableScriptAttrs,
  isModuleScriptAttrs,
  JS_SCRIPT_MIME_TYPES,
} = require('./pipeline/prepare.js');
const { checkAborted, createBudgetState, createUnitBudgetSlice, checkBudget, createProfiler, createProbeCollector } = require('./pipeline/context.js');
const { computeUnitRootFiles, createAnalysisContext, runUnitFixpoint } = require('./pipeline/schedule.js');
const { mergeUnitIntoTrace, finalizeTrace } = require('./pipeline/finalize.js');

/**
 * Normalize `options.accept` into a prescriptive `Set<AssumptionReason>`.
 * If `options.z3 === false`, adds `REASONS.SMT_SKIPPED` automatically.
 * @param {object} options
 * @returns {Set<string>}
 */
function normalizeAcceptSet(options) {
  let out;
  if (options.accept == null) out = defaultAcceptCopy();
  else if (options.accept instanceof Set) out = new Set(options.accept);
  else if (Array.isArray(options.accept)) out = new Set(options.accept);
  else if (typeof options.accept !== 'string' && typeof options.accept[Symbol.iterator] === 'function') {
    out = new Set(options.accept);
  } else {
    throw new TypeError(
      'jsanalyze: options.accept must be an iterable (Set or Array) of assumption reason codes'
    );
  }
  if (options.z3 === false && !out.has(REASONS.SMT_SKIPPED)) {
    out.add(REASONS.SMT_SKIPPED);
  }
  return out;
}

/**
 * Validate caller-supplied `input` eagerly so null/primitives/arrays fail loudly.
 * @param {unknown} input
 */
function validateAnalyzeInput(input) {
  if (typeof input === 'string') return;
  if (input && typeof input === 'object' && !Array.isArray(input)) {
    for (const k of Object.keys(input)) {
      if (typeof input[k] !== 'string') {
        throw new TypeError('jsanalyze: input[' + JSON.stringify(k) + '] must be a source string');
      }
    }
    return;
  }
  throw new TypeError(
    'jsanalyze: input must be a source string or a { [filename]: source } object'
  );
}

const KNOWN_ANALYZE_OPTIONS = new Set([
  'accept', 'budget', 'closedWorld', 'contextUrl', 'fetchExternal',
  'htmlSchemaSources', 'includeUncalledFunctions', 'inputType',
  'loadExternal', 'logger', 'onCall', 'onFlow', 'platform', 'probes',
  'profile', 'project', 'signal', 'smtTimeoutMs', 'solver', 'sourceType',
  'taint', 'typeDB', 'watchers', 'z3',
]);
const KNOWN_BUDGET_OPTIONS = new Set(['timeoutMs', 'worklistSteps']);
const KNOWN_WATCHER_OPTIONS = new Set(['onCall', 'onFinding', 'onAssumption']);
const KNOWN_PROBE_OPTIONS = new Set(['file', 'pos', 'line', 'fnName', 'fnId', 'op', 'maxSamples']);
const KNOWN_FACTORY_OPTIONS = new Set(['isolatedSolver', 'cacheModules', 'solverOptions']);

/**
 * Validate caller-supplied `AnalyzeOptions` eagerly so misconfigured solvers,
 * signals, timeouts, accept sets, unknown option keys, or modes fail loudly
 * with a `TypeError` instead of falling back silently.
 * @param {unknown} options
 */
function validateAnalyzeOptions(options) {
  if (options === undefined) return;
  if (typeof options !== 'object' || options === null || Array.isArray(options)) {
    throw new TypeError('jsanalyze: options must be a plain object');
  }
  for (const k of Object.keys(options)) {
    if (!KNOWN_ANALYZE_OPTIONS.has(k)) {
      throw new TypeError('jsanalyze: unknown option `' + k + '`');
    }
  }
  if (options.solver != null && !Z3.isSolverInterface(options.solver)) {
    throw new TypeError(
      'jsanalyze: options.solver must implement SmtSolver ' +
      '(checkPathSat, getModelWithStatus, solveWitness, refuteTrace)'
    );
  }
  if (options.signal != null && (typeof options.signal !== 'object' || typeof options.signal.aborted !== 'boolean')) {
    throw new TypeError('jsanalyze: options.signal must be an AbortSignal');
  }
  if (options.sourceType != null && options.sourceType !== 'script' && options.sourceType !== 'module') {
    throw new TypeError('jsanalyze: options.sourceType must be "script" or "module"');
  }
  if (options.inputType != null && options.inputType !== 'html' && options.inputType !== 'js') {
    throw new TypeError('jsanalyze: options.inputType must be "html" or "js"');
  }
  if (options.platform != null && options.platform !== 'browser' && options.platform !== 'node') {
    throw new TypeError('jsanalyze: options.platform must be "browser" or "node"');
  }
  if (options.closedWorld != null && typeof options.closedWorld !== 'boolean') {
    throw new TypeError('jsanalyze: options.closedWorld must be a boolean');
  }
  if (options.taint != null && typeof options.taint !== 'boolean') {
    throw new TypeError('jsanalyze: options.taint must be a boolean');
  }
  if (options.z3 != null && typeof options.z3 !== 'boolean') {
    throw new TypeError('jsanalyze: options.z3 must be a boolean');
  }
  if (options.smtTimeoutMs != null &&
      (typeof options.smtTimeoutMs !== 'number' || !Number.isFinite(options.smtTimeoutMs) || options.smtTimeoutMs < 0)) {
    throw new TypeError('jsanalyze: options.smtTimeoutMs must be a non-negative finite number');
  }
  if (options.accept != null &&
      (typeof options.accept === 'string' || typeof options.accept !== 'object' ||
       typeof options.accept[Symbol.iterator] !== 'function')) {
    throw new TypeError(
      'jsanalyze: options.accept must be an iterable (Set or Array) of assumption reason codes'
    );
  }
  if (options.project != null &&
      (!Array.isArray(options.project) || options.project.some(p => typeof p !== 'string'))) {
    throw new TypeError('jsanalyze: options.project must be an array of filename strings');
  }
  if (options.typeDB != null &&
      (typeof options.typeDB !== 'object' || !options.typeDB.types || !options.typeDB.roots)) {
    throw new TypeError('jsanalyze: options.typeDB must be a TypeDB object with `types` and `roots`');
  }
  if (options.watchers != null) {
    if (typeof options.watchers !== 'object' || Array.isArray(options.watchers)) {
      throw new TypeError('jsanalyze: options.watchers must be an object');
    }
    for (const k of Object.keys(options.watchers)) {
      if (!KNOWN_WATCHER_OPTIONS.has(k)) {
        throw new TypeError('jsanalyze: unknown options.watchers key `' + k + '`');
      }
      if (options.watchers[k] != null && typeof options.watchers[k] !== 'function') {
        throw new TypeError('jsanalyze: options.watchers.' + k + ' must be a function');
      }
    }
  }
  if (options.onCall != null && typeof options.onCall !== 'function') {
    throw new TypeError('jsanalyze: options.onCall must be a function');
  }
  if (options.onFlow != null && typeof options.onFlow !== 'function') {
    throw new TypeError('jsanalyze: options.onFlow must be a function');
  }
  if (options.logger != null && typeof options.logger !== 'function') {
    throw new TypeError('jsanalyze: options.logger must be a function');
  }
  if (options.contextUrl != null && typeof options.contextUrl !== 'string') {
    throw new TypeError('jsanalyze: options.contextUrl must be a string');
  }
  if (options.loadExternal != null && typeof options.loadExternal !== 'function') {
    throw new TypeError('jsanalyze: options.loadExternal must be a function');
  }
  if (options.fetchExternal != null &&
      typeof options.fetchExternal !== 'boolean' &&
      (typeof options.fetchExternal !== 'object' || Array.isArray(options.fetchExternal))) {
    throw new TypeError('jsanalyze: options.fetchExternal must be a boolean or plain options object');
  }
  if (options.includeUncalledFunctions != null && typeof options.includeUncalledFunctions !== 'boolean') {
    throw new TypeError('jsanalyze: options.includeUncalledFunctions must be a boolean');
  }
  if (options.htmlSchemaSources != null &&
      (!Array.isArray(options.htmlSchemaSources) || options.htmlSchemaSources.some(s => typeof s !== 'string'))) {
    throw new TypeError('jsanalyze: options.htmlSchemaSources must be an array of HTML strings');
  }
  if (options.profile != null && typeof options.profile !== 'boolean') {
    throw new TypeError('jsanalyze: options.profile must be a boolean');
  }
  if (options.probes != null) {
    if (!Array.isArray(options.probes)) {
      throw new TypeError('jsanalyze: options.probes must be an array of probe specifications');
    }
    for (let i = 0; i < options.probes.length; i++) {
      const p = options.probes[i];
      if (!p || typeof p !== 'object' || Array.isArray(p)) {
        throw new TypeError('jsanalyze: options.probes[' + i + '] must be a plain object');
      }
      let hasFilter = false;
      for (const k of Object.keys(p)) {
        if (!KNOWN_PROBE_OPTIONS.has(k)) {
          throw new TypeError('jsanalyze: unknown options.probes[' + i + '] key `' + k + '`');
        }
        if (k !== 'maxSamples' && p[k] != null) hasFilter = true;
      }
      if (!hasFilter) {
        throw new TypeError('jsanalyze: options.probes[' + i + '] must specify at least one matcher (file, pos, line, fnName, fnId, or op)');
      }
      if (p.file != null && typeof p.file !== 'string') throw new TypeError('jsanalyze: options.probes[' + i + '].file must be a string');
      if (p.fnName != null && typeof p.fnName !== 'string') throw new TypeError('jsanalyze: options.probes[' + i + '].fnName must be a string');
      if (p.fnId != null && typeof p.fnId !== 'string') throw new TypeError('jsanalyze: options.probes[' + i + '].fnId must be a string');
      if (p.op != null && typeof p.op !== 'string') throw new TypeError('jsanalyze: options.probes[' + i + '].op must be a string');
      if (p.pos != null && (typeof p.pos !== 'number' || !Number.isInteger(p.pos) || p.pos < 0)) {
        throw new TypeError('jsanalyze: options.probes[' + i + '].pos must be a non-negative integer');
      }
      if (p.line != null && (typeof p.line !== 'number' || !Number.isInteger(p.line) || p.line < 1)) {
        throw new TypeError('jsanalyze: options.probes[' + i + '].line must be a positive integer');
      }
      if (p.maxSamples != null && (typeof p.maxSamples !== 'number' || !Number.isInteger(p.maxSamples) || p.maxSamples < 1)) {
        throw new TypeError('jsanalyze: options.probes[' + i + '].maxSamples must be a positive integer');
      }
    }
  }
  if (options.budget != null && options.budget !== false) {
    if (typeof options.budget !== 'object' || Array.isArray(options.budget)) {
      throw new TypeError('jsanalyze: options.budget must be a plain object, null, or false');
    }
    for (const k of Object.keys(options.budget)) {
      if (!KNOWN_BUDGET_OPTIONS.has(k)) {
        throw new TypeError('jsanalyze: unknown options.budget key `' + k + '`');
      }
    }
    if (options.budget.timeoutMs != null &&
        (typeof options.budget.timeoutMs !== 'number' || !Number.isFinite(options.budget.timeoutMs) || options.budget.timeoutMs <= 0)) {
      throw new TypeError('jsanalyze: options.budget.timeoutMs must be a positive finite number');
    }
    if (options.budget.worklistSteps != null &&
        (typeof options.budget.worklistSteps !== 'number' || !Number.isInteger(options.budget.worklistSteps) || options.budget.worklistSteps < 1)) {
      throw new TypeError('jsanalyze: options.budget.worklistSteps must be a positive integer');
    }
  }
}

/**
 * Construct an empty public `Trace` envelope bound to `activeSolver`.
 * @param {Record<string, string>} files
 * @param {object} activeSolver
 * @returns {object}
 */
function createInitialTrace(files, activeSolver, contextUrl) {
  const trace = {
    schemaVersion: '2',
    files,
    units: [],
    calls: [],
    taintFlows: [],
    refutedFlows: [],
    // Tainted values handed to code outside the analysis (unresolved
    // callee, external module, object of unknown origin). Not
    // findings: places where a real flow may continue unseen. Each
    // entry names the soundness assumption raised at the same site.
    taintEscapes: [],
    taintSites: [],
    innerHtmlAssignments: [],
    // Every syntactic innerHTML / outerHTML write the
    // worklist actually executed, DOM-typed receiver or
    // not. Populated by applySetProp; read by source-rewrite
    // consumers to avoid rewriting walked plain-object writes.
    walkedHtmlSites: [],
    // Pre-extracted static HTML & CSS resource inventory (D11.1: engine
    // tokenizes HTML once so consumers never re-tokenize HTML files).
    htmlResources: {
      directives: [],
      cssTexts: [],
      scripts: [],
      stylesheets: [],
      hasInlineScript: false,
      hasSpeculationRules: false,
      hasInlineStyle: false,
      hasInlineHandler: false,
      hasJavascriptUrl: false,
      hasSrcdoc: false,
      hasDynamicHtmlWrite: false,
    },
    stringLiterals: [],
    domMutations: [],
    mayBe: Object.create(null),
    bindings: Object.create(null),
    callGraph: { nodes: [], edges: [] },
    functions: Object.create(null),
    reachability: new Map(),
    assumptions: [],
    // Assumptions the consumer explicitly rejected via
    // options.accept. Empty unless the consumer opted in to
    // strict-mode rejection. Presence sets partial = true.
    rejectedAssumptions: [],
    warnings: [],
    partial: false,
    partialInfo: null,
    stats: null,
    probes: null,
    sourceSchema: Object.create(null),
    symbolTable: Object.create(null),
    contextUrl: typeof contextUrl === 'string' && contextUrl ? contextUrl : null,
    solveWitness: null,
  };
  trace.solveWitness = (formula, opts) =>
    activeSolver.solveWitness(formula, Object.assign({ symbolTable: trace.symbolTable }, opts));
  Object.defineProperty(trace, 'toJSON', {
    value() { return query.serializeTrace(this); },
    enumerable: false,
    configurable: true,
    writable: true,
  });
  return trace;
}

// --- Engine fault-isolation boundaries (exact 3 try/catch sites in src/) ---

// Boundary 1: parse / IR lowering with string-literal inline-code retry.
function buildUnit(unit, workingFiles, trace, assumptions, options, importMap, jsonFiles, resolvedSpecifiers, parsedAstCache) {
  const filename = unit.name;
  const explicitSourceType = (options && options.sourceType) || undefined;
  const isNodePlatform = !!(options && options.platform === 'node');
  let module = null;
  // Code written as a string literal (`eval("…")`) is inlined while
  // the IR is built. If such a string does not parse or lower, the
  // build is repeated with inlining off: those sites stay calls
  // (the engine raises `code-from-data` there) and the rest of the
  // file is analysed as usual.
  let inlineLiterals = true;
  while (module === null) {
    const inlineStats = { attempted: 0 };
    try {
      if (unit.order) {
        const projectFiles = Object.create(null);
        for (const p of unit.order) {
          if (workingFiles[p] != null) projectFiles[p] = workingFiles[p];
        }
        module = buildProjectModule(projectFiles, unit.order, filename, {
          isEsModuleGroup: !!unit.isEsModuleGroup || explicitSourceType === 'module',
          isCjsModuleGroup: !!unit.isCjsModuleGroup,
          cjsFiles: unit.cjsFiles || null,
          esmImportedCjs: unit.esmImportedCjs || null,
          entries: unit.entries || null,
          jsonFiles: (unit.isCjsModuleGroup || isNodePlatform) ? (jsonFiles || null) : null,
          nodeModules: isNodePlatform,
          resolvedSpecifiers: resolvedSpecifiers || null,
          inlineLiterals,
          inlineStats,
          importMap,
          parsedAstCache,
        });
      } else {
        module = buildModule(workingFiles[filename], filename, {
          sourceType: unit.isEsModuleGroup ? 'module' : explicitSourceType,
          inlineLiterals,
          inlineStats,
          importMap,
          parsedAstCache,
        });
      }
    } catch (e) {
      if (e && e.name === 'AbortError') throw e;
      if (inlineLiterals && inlineStats.attempted > 0) {
        inlineLiterals = false;
        continue;
      }
      trace.partial = true;
      trace.warnings.push({
        severity: 'error',
        message: 'parse/IR error: ' + e.message,
        file: filename,
        stack: e.stack,
      });
      assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'parse/IR error: ' + e.message,
        { file: filename, line: 0, col: 0, pos: 0 },
        { severity: SEVERITIES.SOUNDNESS }
      );
      break;
    }
  }
  return module;
}

// Boundary 2: per-unit worklist / fixpoint driver boundary.
async function runUnitWalk(filename, trace, assumptions, walkFn, onDone) {
  try {
    const out = await walkFn();
    if (onDone) onDone();
    return out;
  } catch (e) {
    if (onDone) onDone();
    if (e && e.name === 'AbortError') throw e;
    trace.partial = true;
    trace.warnings.push({
      severity: 'error',
      message: 'worklist error: ' + e.message,
      file: filename,
      stack: e.stack,
    });
    assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'worklist error: ' + e.message,
      { file: filename, line: 0, col: 0, pos: 0 },
      { severity: SEVERITIES.SOUNDNESS }
    );
    return null;
  }
}

// Boundary 3: per-callback isolation inside the whole-program fixpoint loop
// so one bad callback does not abort the fixpoint over remaining handlers.
function makeCallbackBoundary(filename, trace, assumptions) {
  return async function walkCallbackGuarded(ctx, cb, persistedState, walkFn, walkOpts) {
    try {
      return await walkFn(ctx, cb, persistedState, walkOpts);
    } catch (cbErr) {
      if (cbErr && cbErr.name === 'AbortError') throw cbErr;
      trace.partial = true;
      trace.warnings.push({
        severity: 'error',
        message: 'callback fixpoint walk error: ' + cbErr.message,
        file: filename,
        stack: cbErr.stack,
      });
      assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'callback walk failure: ' + cbErr.message,
        cb.registrationLoc || { file: filename, line: 0, col: 0, pos: 0 },
        { severity: SEVERITIES.SOUNDNESS }
      );
      return null;
    }
  };
}

function createModuleCache() {
  return {
    modules: new Map(),
    typeDbIds: new WeakMap(),
    nextTypeDbId: 0,
    external: {
      map: new Map(),
      fnIds: new WeakMap(),
      nextFnId: 0,
    },
  };
}

function getCacheTypeDbId(moduleCache, typeDB) {
  const db = typeDB || DEFAULT_TYPEDB;
  let id = moduleCache.typeDbIds.get(db);
  if (id === undefined) {
    id = ++moduleCache.nextTypeDbId;
    moduleCache.typeDbIds.set(db, id);
  }
  return id;
}

function computeUnitCacheKey(unit, workingFiles, options, importMap, moduleCache, jsonFiles, resolvedSpecifiers) {
  const filename = unit.name;
  const explicitSourceType = (options && options.sourceType) || '';
  const platform = (options && options.platform) || 'browser';
  const esFlag = (unit.order
    ? (!!unit.isEsModuleGroup || explicitSourceType === 'module')
    : (!!unit.isEsModuleGroup || explicitSourceType === 'module')) ? '1' : '0';
  const cjsFlag = unit.isCjsModuleGroup ? '1' : '0';
  const imKey = importMap ? JSON.stringify(importMap) : '';
  const tdbTag = moduleCache ? ('T:' + getCacheTypeDbId(moduleCache, options && options.typeDB)) : '';
  const parts = [filename, platform, explicitSourceType, esFlag, cjsFlag, imKey, tdbTag];
  if (unit.entries && unit.entries.length > 0) {
    parts.push('E:' + unit.entries.join(','));
  }
  if (unit.cjsFiles && unit.cjsFiles.length > 0) {
    parts.push('C:' + unit.cjsFiles.join(','));
  }
  if ((unit.isCjsModuleGroup || platform === 'node') && jsonFiles) {
    const jKeys = Object.keys(jsonFiles).sort();
    for (let ji = 0; ji < jKeys.length; ji++) {
      const jk = jKeys[ji];
      const jv = jsonFiles[jk];
      parts.push('J:' + jk + '\0' + jv.length + '\0' + jv);
    }
  }
  if (resolvedSpecifiers && resolvedSpecifiers.size > 0) {
    const rsKeys = Array.from(resolvedSpecifiers.keys()).sort();
    for (let ri = 0; ri < rsKeys.length; ri++) {
      const rk = rsKeys[ri];
      parts.push('R:' + rk + '\0' + resolvedSpecifiers.get(rk));
    }
  }
  if (unit.order) {
    parts.push('P:' + unit.order.length);
    for (let i = 0; i < unit.order.length; i++) {
      const p = unit.order[i];
      const src = workingFiles[p];
      if (src == null) continue;
      parts.push(p + '\0' + src.length + '\0' + src);
    }
  } else {
    const src = workingFiles[filename];
    parts.push('S:' + (src == null ? 'null' : (src.length + '\0' + src)));
  }
  return parts.join('\x01');
}

// Clear every per-run interprocedural/constructor summary cache and ctx
// back-reference on a reused lowered IR module while keeping pure
// CFG/liveness caches (`_defs`, `_liveAfterPhis`, `_controlRelevant`,
// `_returnSpec`, …) intact.
function resetModuleRunCaches(module) {
  if (!module || !Array.isArray(module.functions)) return;
  for (let i = 0; i < module.functions.length; i++) {
    const fn = module.functions[i];
    if (!fn) continue;
    if (fn._summaryCache) delete fn._summaryCache;
    if (fn._ctorSummaryCache) delete fn._ctorSummaryCache;
    if (fn._hasStructCache) delete fn._hasStructCache;
    if (fn._hasSiteStructCache) delete fn._hasSiteStructCache;
    if (fn._hasPassStructCache) delete fn._hasPassStructCache;
    if (fn._hasPassSiteStructCache) delete fn._hasPassSiteStructCache;
    if (fn._usedParamMasks) delete fn._usedParamMasks;
    if (fn._hasAlphaCache) delete fn._hasAlphaCache;
    if (fn._defs && fn._defs._ctx) delete fn._defs._ctx;
  }
}

/**
 * Analyze a JavaScript/HTML source string or multi-file project map.
 * Runs the 3-stage pipeline: prepare -> schedule -> finalize.
 *
 * Options (see docs/API.md §AnalyzeOptions):
 *   - `platform`     — `'browser'` (default) or `'node'` (opt-in CommonJS + `nodeTypeDB`).
 *   - `typeDB`       — custom TypeDB; falls back to `nodeTypeDB` (`platform: 'node'`) or `defaultTypeDB`.
 *   - `solver`       — pluggable `SmtSolver` instance (e.g. `createZ3Solver()`).
 *   - `z3`           — pass `false` to skip Z3 SMT checks (shorthand for `SMT_SKIPPED`).
 *   - `signal`       — optional `AbortSignal` for cooperative cancellation.
 *   - `budget`       — `{ timeoutMs?, worklistSteps? }` budget (defaults to `{ timeoutMs: BOUNDS.DEFAULT_ANALYSIS_TIMEOUT_MS }`; pass `null` or `false` to disable).
 *   - `profile`      — pass `true` to populate `trace.stats` with stage timings & per-function hotspots.
 *   - `inputType`    — `'html'` or `'js'` override for bare string input.
 *   - `sourceType`   — `'script'` or `'module'` parse mode override.
 *   - `smtTimeoutMs` — per-Z3-check wall-clock cap in ms (default 5000).
 *   - `accept`       — prescriptive `Set<AssumptionReason>` (default `DEFAULT_ACCEPT`).
 *   - `taint`        — enable taint-flow emission (default `true`).
 *   - `watchers`     — streaming hooks `{ onCall, onFinding, onAssumption }`.
 *   - `logger`       — optional callback invoked for each `trace.warnings` entry.
 *
 * @param {string | Record<string, string>} input
 * @param {object} [options]
 * @returns {Promise<object>} Trace object conforming to docs/API.md
 */
async function analyze(input, options) {
  return analyzeInternal(input, options, null);
}

async function analyzeInternal(input, options, moduleCache) {
  validateAnalyzeInput(input);
  validateAnalyzeOptions(options);
  options = options || {};
  const platform = options.platform || 'browser';
  const activeTypeDB = options.typeDB || (platform === 'node' ? NODE_TYPEDB : DEFAULT_TYPEDB);
  const effectiveOptions = options.typeDB === activeTypeDB
    ? options
    : Object.assign({}, options, { typeDB: activeTypeDB });
  const signal = effectiveOptions.signal || null;
  checkAborted(signal);

  const smtTimeoutMs = effectiveOptions.smtTimeoutMs != null ? effectiveOptions.smtTimeoutMs : 5000;
  const rawWatchers = effectiveOptions.watchers || null;
  const topOnCall = typeof effectiveOptions.onCall === 'function' ? effectiveOptions.onCall : null;
  const topOnFlow = typeof effectiveOptions.onFlow === 'function' ? effectiveOptions.onFlow : null;
  let watchers = rawWatchers;
  let runOptions = effectiveOptions;
  if (topOnCall || topOnFlow) {
    const wOnCall = rawWatchers && typeof rawWatchers.onCall === 'function' ? rawWatchers.onCall : null;
    const wOnFinding = rawWatchers && typeof rawWatchers.onFinding === 'function' ? rawWatchers.onFinding : null;
    const wOnAssumption = rawWatchers && typeof rawWatchers.onAssumption === 'function' ? rawWatchers.onAssumption : null;
    watchers = {
      onCall: (wOnCall && topOnCall)
        ? (...a) => { const r1 = wOnCall(...a); const r2 = topOnCall(...a); return r1 !== undefined ? r1 : r2; }
        : (wOnCall || topOnCall),
      onFinding: (wOnFinding && topOnFlow)
        ? (f) => { wOnFinding(f); topOnFlow(f); }
        : (wOnFinding || topOnFlow),
      onAssumption: wOnAssumption,
    };
    runOptions = Object.assign({}, effectiveOptions, { watchers });
  }
  const activeSolver = effectiveOptions.solver || Z3;
  const accept = normalizeAcceptSet(effectiveOptions);
  const smtSkipped = accept.has(REASONS.SMT_SKIPPED);
  const profiler = effectiveOptions.profile === true ? createProfiler() : null;
  const probeCollector = createProbeCollector(effectiveOptions.probes);
  const effectiveBudget = effectiveOptions.budget === undefined
    ? { timeoutMs: BOUNDS.DEFAULT_ANALYSIS_TIMEOUT_MS, isDefault: true }
    : (effectiveOptions.budget === false || effectiveOptions.budget === null ? null : effectiveOptions.budget);
  const budgetState = createBudgetState(effectiveBudget, profiler);

  const files = normalizeInputFiles(input, effectiveOptions);
  const trace = createInitialTrace(files, activeSolver, effectiveOptions.contextUrl);
  const assumptions = new AssumptionTracker();

  if (watchers && typeof watchers.onAssumption === 'function') {
    const origRaise = assumptions.raise.bind(assumptions);
    assumptions.raise = function (...args) {
      const a = origRaise(...args);
      watchers.onAssumption(a);
      return a;
    };
  }

  // Stage 1: prepare inputs, HTML/script resources, external deps, walk units.
  const tPrep0 = profiler ? Date.now() : 0;
  const {
    workingFiles,
    jsonFiles,
    resolvedSpecifiers,
    inlineOrigin,
    htmlDomIndex,
    externalImportSites,
    walkUnits,
    importMap,
    moduleScanCache,
    parsedAstCache,
  } = await prepareAnalysis(
    files,
    effectiveOptions,
    trace,
    assumptions,
    moduleCache ? moduleCache.external : null,
    profiler,
    activeTypeDB
  );
  if (profiler) profiler.stages.prepareMs = Date.now() - tPrep0;
  checkAborted(signal);

  const makeSolverCheckPathSat = (activeBudget) => (smtSkipped
    ? null
    : (formula) => {
        checkAborted(signal);
        if (activeBudget && checkBudget(activeBudget, null, null, false)) {
          return Promise.resolve('unknown');
        }
        let effMs = smtTimeoutMs;
        if (activeBudget && activeBudget.deadlineMs != null) {
          const rem = activeBudget.deadlineMs - Date.now();
          if (rem <= 0) {
            checkBudget(activeBudget, null, null, false);
            return Promise.resolve('unknown');
          }
          if (rem < effMs) effMs = rem;
        }
        return activeSolver.checkPathSat(formula, effMs, signal ? { signal } : undefined);
      });

  let globalNextFlowId = 1;
  let globalNextSymId = 0;
  let lastScheduleProgress = null;
  const unitBudgetExceedings = [];
  let unitWeights = null;
  let schedOrder = null;
  let suffixWeights = null;
  if (budgetState && walkUnits.length > 1) {
    unitWeights = new Array(walkUnits.length);
    schedOrder = new Array(walkUnits.length);
    for (let wi = 0; wi < walkUnits.length; wi++) {
      const u = walkUnits[wi];
      const uFiles = (u.order && u.order.length > 0) ? u.order : [u.name];
      let bytes = 0;
      for (let fi = 0; fi < uFiles.length; fi++) {
        const src = workingFiles[uFiles[fi]];
        if (typeof src === 'string') bytes += src.length;
      }
      unitWeights[wi] = bytes > 0 ? bytes : 1;
      schedOrder[wi] = wi;
    }
    // Shortest-Job-First (ascending source byte weight, tie-broken by original
    // index): smaller units finish quickly under a bounded fair share and roll
    // 100% of their unused budget forward into the largest unit, which runs
    // last with the full remaining budget. Results are merged back into `trace`
    // in original `0..walkUnits.length-1` order for deterministic output.
    schedOrder.sort((a, b) => (unitWeights[a] - unitWeights[b]) || (a - b));
    suffixWeights = new Array(walkUnits.length);
    let acc = 0;
    for (let si = walkUnits.length - 1; si >= 0; si--) {
      acc += unitWeights[schedOrder[si]];
      suffixWeights[si] = acc;
    }
  }

  const deferMerge = schedOrder !== null;
  const completedUnits = deferMerge ? new Array(walkUnits.length) : null;
  const heldCacheEntries = deferMerge ? [] : null;
  const mergeUnitScheduleProgress = (sp) => {
    if (!sp) return;
    if (!lastScheduleProgress) {
      lastScheduleProgress = {
        phase: sp.phase,
        activeFnId: sp.activeFnId,
        callbacks: sp.callbacks
          ? { total: sp.callbacks.total, completed: sp.callbacks.completed, remaining: sp.callbacks.remaining }
          : null,
      };
      return;
    }
    lastScheduleProgress.phase = sp.phase;
    lastScheduleProgress.activeFnId = sp.activeFnId;
    if (sp.callbacks) {
      if (!lastScheduleProgress.callbacks) {
        lastScheduleProgress.callbacks = {
          total: sp.callbacks.total,
          completed: sp.callbacks.completed,
          remaining: sp.callbacks.remaining,
        };
      } else {
        lastScheduleProgress.callbacks.total += sp.callbacks.total;
        lastScheduleProgress.callbacks.completed += sp.callbacks.completed;
        lastScheduleProgress.callbacks.remaining += sp.callbacks.remaining;
      }
    }
  };

  // Stage 2 + per-unit projection: build IR, run worklist + callback fixpoint,
  // and project each unit's observations into the public Trace.
  try {
    for (let si = 0; si < walkUnits.length; si++) {
      const ui = schedOrder ? schedOrder[si] : si;
      const unit = walkUnits[ui];
      checkAborted(signal);
      if (budgetState && checkBudget(budgetState, null, null, false)) break;
      const filename = unit.name;
      const unitImportMap = unit.importMap !== undefined ? unit.importMap : importMap;
      const unitHtmlDomIndex = unit.htmlDomIndex !== undefined ? unit.htmlDomIndex : htmlDomIndex;
      const tIr0 = profiler ? Date.now() : 0;
      let module = null;
      let cacheEntry = null;
      if (moduleCache) {
        const unitKey = computeUnitCacheKey(
          unit, workingFiles, effectiveOptions, unitImportMap, moduleCache, jsonFiles, resolvedSpecifiers
        );
        const existing = moduleCache.modules.get(unitKey);
        if (existing && !existing.busy) {
          existing.busy = true;
          cacheEntry = existing;
          module = existing.module;
          resetModuleRunCaches(module);
          if (profiler) profiler.cache.moduleHits++;
        } else {
          if (profiler) profiler.cache.moduleMisses++;
          module = buildUnit(
            unit, workingFiles, trace, assumptions, effectiveOptions, unitImportMap, jsonFiles, resolvedSpecifiers, parsedAstCache
          );
          if (module !== null && !existing) {
            cacheEntry = { module, busy: true };
            moduleCache.modules.set(unitKey, cacheEntry);
          }
        }
      } else {
        module = buildUnit(
          unit, workingFiles, trace, assumptions, effectiveOptions, unitImportMap, jsonFiles, resolvedSpecifiers, parsedAstCache
        );
      }
      if (profiler) profiler.stages.parseIrMs += Date.now() - tIr0;
      if (module === null) {
        if (cacheEntry) cacheEntry.busy = false;
        continue;
      }
      if (module._cleanParsedAsts) {
        for (let ai = 0; ai < module._cleanParsedAsts.length; ai++) {
          const entry = module._cleanParsedAsts[ai];
          AST.registerTraceAst(trace, entry.source, entry.sourceType, entry.ast);
        }
      }

      // Fair per-unit budget allocation across multi-unit HTML documents / projects:
      // blend equal share and source-size share so no single unit can starve
      // remaining units, while unused budget from smaller finished units rolls
      // over automatically into larger units.
      const remainingUnits = walkUnits.length - si;
      let unitBudget = budgetState;
      if (budgetState && remainingUnits > 1 && unitWeights && suffixWeights) {
        const equalShare = 1 / remainingUnits;
        const sizeShare = unitWeights[ui] / suffixWeights[si];
        const share = (equalShare + sizeShare) / 2;
        unitBudget = createUnitBudgetSlice(budgetState, share);
        if (unitBudget === null) {
          if (cacheEntry) cacheEntry.busy = false;
          break;
        }
      }

      if (module.assumptions && module.assumptions.length > 0) {
        for (const a of module.assumptions) {
          assumptions.raise(a.reason, a.details, a.loc, a.extra || undefined);
        }
      }

      if (!accept.has(REASONS.SUMMARY_REUSED)) {
        for (const fn of module.functions) {
          if (fn._summaryCache) fn._summaryCache = new Map();
        }
      }

      const ctx = createAnalysisContext(module, runOptions, {
        assumptions,
        nextSymId: globalNextSymId,
        nextFlowId: globalNextFlowId,
        externalImportSites,
        smtTimeoutMs,
        solverCheckPathSat: makeSolverCheckPathSat(unitBudget),
        accept,
        htmlDomIndex: unitHtmlDomIndex,
        signal,
        budget: unitBudget,
        profiler,
        probes: probeCollector,
      });
      const unitRootFiles = computeUnitRootFiles(
        unit, workingFiles, unitImportMap, module._moduleResolveOpts || null, moduleScanCache
      );
      const walkCallbackGuarded = makeCallbackBoundary(filename, trace, assumptions);

      const tWalk0 = profiler ? Date.now() : 0;
      const releaseCacheEntry = cacheEntry
        ? (deferMerge
            ? () => { resetModuleRunCaches(module); }
            : () => { resetModuleRunCaches(module); cacheEntry.busy = false; })
        : null;
      if (cacheEntry && deferMerge) heldCacheEntries.push(cacheEntry);
      const result = await runUnitWalk(filename, trace, assumptions, () =>
        runUnitFixpoint(module, ctx, effectiveOptions, filename, unitRootFiles, walkCallbackGuarded),
        releaseCacheEntry
      );
      if (profiler) profiler.stages.worklistMs += Date.now() - tWalk0;
      if (unitBudget && unitBudget !== budgetState) {
        budgetState.steps += unitBudget.steps;
        if (unitBudget.exceeded) unitBudgetExceedings.push(unitBudget.exceeded);
      }
      if (result === null) continue;
      if (result.partial) trace.partial = true;

      globalNextFlowId = ctx.nextFlowId;
      if (ctx.nextSymId > globalNextSymId) globalNextSymId = ctx.nextSymId;
      if (deferMerge) {
        completedUnits[ui] = { filename, module, ctx, result };
      } else {
        mergeUnitScheduleProgress(result.scheduleProgress);
        mergeUnitIntoTrace(filename, module, ctx, result, trace, workingFiles, inlineOrigin);
      }
      if (budgetState && budgetState.exceeded) break;
    }

    if (deferMerge) {
      for (let ui = 0; ui < walkUnits.length; ui++) {
        const rec = completedUnits[ui];
        if (!rec) continue;
        mergeUnitScheduleProgress(rec.result.scheduleProgress);
        mergeUnitIntoTrace(rec.filename, rec.module, rec.ctx, rec.result, trace, workingFiles, inlineOrigin);
      }
    }
  } finally {
    if (heldCacheEntries) {
      for (let hi = 0; hi < heldCacheEntries.length; hi++) {
        resetModuleRunCaches(heldCacheEntries[hi].module);
        heldCacheEntries[hi].busy = false;
      }
    }
  }

  if (budgetState && (budgetState.exceeded || unitBudgetExceedings.length > 0)) {
    const exceedings = unitBudgetExceedings.slice();
    if (budgetState.exceeded) {
      exceedings.push(budgetState.exceeded);
    } else {
      budgetState.exceeded = exceedings[0];
      budgetState.unitSliceOnly = true;
    }
    trace.partial = true;
    for (let ei = 0; ei < exceedings.length; ei++) {
      const ex = exceedings[ei];
      assumptions.raise(
        REASONS.BUDGET_EXCEEDED,
        'analysis budget (' + ex.kind + '=' + ex.limit +
        (budgetState.isDefault ? ', DEFAULT_ANALYSIS_TIMEOUT_MS' : '') +
        ') exceeded at ' + ex.observed + ' inside ' + ex.fnName +
        (ex.blockId != null ? ' (B' + ex.blockId + ')' : ''),
        ex.loc,
        { severity: SEVERITIES.SOUNDNESS }
      );
    }
  }

  checkAborted(signal);
  // Stage 3: post-pass Z3 refutation, streaming findings, assumption filtering.
  return finalizeTrace(
    trace,
    effectiveOptions,
    activeSolver,
    assumptions,
    accept,
    smtSkipped,
    smtTimeoutMs,
    watchers,
    inlineOrigin,
    signal,
    budgetState,
    profiler,
    probeCollector,
    lastScheduleProgress
  );
}

/**
 * Instantiate a reusable analyzer bound to an isolated per-instance Z3 solver
 * (or a caller-provided `SmtSolver` via `defaults.solver`). Safe for concurrent
 * multi-tenant / worker usage without sharing mutable solver cache state.
 *
 * Pass `defaults.cacheModules: true` to reuse lowered IR modules and fetched
 * external modules across calls on this analyzer instance (cleared by
 * `resetCache()` and `release()`).
 *
 * @param {object} [defaults]
 * @returns {{ solver: object, analyze: (input: string | Record<string, string>, opts?: object) => Promise<object>, resetCache: () => void, release: () => void }}
 */
function createAnalyzer(defaults) {
  if (defaults !== undefined && (typeof defaults !== 'object' || defaults === null || Array.isArray(defaults))) {
    throw new TypeError('createAnalyzer: defaults must be a plain options object');
  }
  const raw = defaults || {};
  const isolatedSolver = raw.isolatedSolver;
  const cacheModules = raw.cacheModules;
  const solverOptions = raw.solverOptions;
  if (isolatedSolver !== undefined && typeof isolatedSolver !== 'boolean') {
    throw new TypeError('createAnalyzer: defaults.isolatedSolver must be a boolean');
  }
  if (cacheModules !== undefined && typeof cacheModules !== 'boolean') {
    throw new TypeError('createAnalyzer: defaults.cacheModules must be a boolean');
  }
  if (solverOptions !== undefined &&
      (typeof solverOptions !== 'object' || solverOptions === null || Array.isArray(solverOptions))) {
    throw new TypeError('createAnalyzer: defaults.solverOptions must be an object');
  }
  const cfg = {};
  for (const k of Object.keys(raw)) {
    if (!KNOWN_FACTORY_OPTIONS.has(k)) cfg[k] = raw[k];
  }
  validateAnalyzeOptions(cfg);
  const ownedSolver = !cfg.solver && isolatedSolver !== false;
  const solver = cfg.solver || (ownedSolver ? Z3.createZ3Solver(solverOptions) : publicZ3);
  const moduleCache = cacheModules === true ? createModuleCache() : null;
  return Object.freeze({
    solver,
    analyze(input, opts) {
      if (opts !== undefined && (typeof opts !== 'object' || opts === null || Array.isArray(opts))) {
        return Promise.reject(new TypeError('analyze: options must be a plain object'));
      }
      const merged = Object.assign({}, cfg, opts || {});
      if (!merged.solver) merged.solver = solver;
      return analyzeInternal(input, merged, moduleCache);
    },
    resetCache() {
      if (moduleCache) {
        moduleCache.modules.clear();
        moduleCache.external.map.clear();
      }
      if (solver && typeof solver.resetCache === 'function') solver.resetCache();
    },
    release() {
      if (moduleCache) {
        moduleCache.modules.clear();
        moduleCache.external.map.clear();
      }
      if (ownedSolver && solver && typeof solver.release === 'function') solver.release();
    },
  });
}

/**
 * Derive an immutable custom TypeDB.
 * Accepts either `extendTypeDB(patch)` (extending `defaultTypeDB`) or
 * `extendTypeDB(base, patch)`.
 *
 * @param {object} baseOrPatch
 * @param {object} [maybePatch]
 * @returns {object}
 */
function extendTypeDB(baseOrPatch, maybePatch) {
  if (maybePatch === undefined) {
    return _extendTypeDB(DEFAULT_TYPEDB, baseOrPatch);
  }
  return _extendTypeDB(baseOrPatch, maybePatch);
}

/**
 * Hard-reset the per-process default Z3 solver cache.
 */
function resetCache() {
  Z3.resetCache();
}

// --- Clean public utility namespaces (omit private `_internals`/`_initZ3`) ---
const SMT_GUARDS = require('./smt-guards.js');

const publicSmt = Object.create(null);
for (const k of Object.keys(SMT)) {
  if (k.startsWith('_')) continue;
  publicSmt[k] = SMT[k];
}
publicSmt.buildUrlOpAxioms = SMT_GUARDS.buildUrlOpAxioms;
publicSmt.buildBrowserSourceInvariants = SMT_GUARDS.buildBrowserSourceInvariants;
publicSmt.addSplitDelimiterGuards = SMT_GUARDS.addSplitDelimiterGuards;
publicSmt.addRegexCaptureGuards = SMT_GUARDS.addRegexCaptureGuards;
publicSmt.addVirtualSourceGuards = SMT_GUARDS.addVirtualSourceGuards;
publicSmt.buildChildToParentMap = SMT_GUARDS.buildChildToParentMap;
publicSmt.walkSymbolAncestry = SMT_GUARDS.walkSymbolAncestry;
publicSmt.materializeNestedTree = SMT_GUARDS.materializeNestedTree;
Object.freeze(publicSmt);

const publicZ3 = Object.create(null);
for (const k of Object.keys(Z3)) {
  if (k.startsWith('_')) continue;
  publicZ3[k] = Z3[k];
}
Object.freeze(publicZ3);

const publicHtml = Object.freeze({
  parse: HTML_TREE.parse,
  serialize: HTML_SERIALIZE.serialize,
  serializeTokens: HTML_SERIALIZE.serializeTokens,
  tokenize: HTML_TREE.tokenize,
  endState: HTML_TREE.endState,
  decodeEntities: HTML_ENTITIES.decodeEntities,
  urlScheme: HTML_SERIALIZE.urlScheme,
  isJavascriptUrl: HTML_SERIALIZE.isJavascriptUrl,
  javascriptUrlBody: HTML_SERIALIZE.javascriptUrlBody,
  parseSrcsetUrls: HTML_SERIALIZE.parseSrcsetUrls,
  sniffHtml: HTML_SERIALIZE.sniffHtml,
  isExecutableScriptAttrs,
  isModuleScriptAttrs,
  JS_SCRIPT_MIME_TYPES: freezeSet(JS_SCRIPT_MIME_TYPES, true),
  VOID_ELEMENTS: freezeSet(HTML_ENTITIES.VOID_ELEMENTS, true),
  RAW_TEXT_ELEMENTS: freezeSet(HTML_ENTITIES.RAW_TEXT_ELEMENTS, true),
  RAWTEXT_ELEMENTS: freezeSet(HTML_ENTITIES.RAWTEXT_ELEMENTS, true),
  RCDATA_ELEMENTS: freezeSet(HTML_ENTITIES.RCDATA_ELEMENTS, true),
  SVG_TAG_CASE: HTML_TREE.SVG_TAG_CASE,
  SVG_ATTR_CASE: HTML_TREE.SVG_ATTR_CASE,
  NAMED_ENTITIES: HTML_ENTITIES.NAMED_ENTITIES,
});
const publicExternal = Object.freeze(Object.assign({}, EXTERNAL));
const publicAst = Object.create(null);
publicAst.parse = parseModule;
publicAst.tokenize = tokenizeJs;
for (const k of Object.keys(AST)) {
  if (k === 'registerTraceAst') continue;
  publicAst[k] = AST[k];
}
Object.freeze(publicAst);

module.exports = Object.freeze({
  analyze,
  createAnalyzer,
  createZ3Solver: Z3.createZ3Solver,
  extendTypeDB,
  createTypeDB,
  parse: parseModule,
  ast: publicAst,
  query,
  smt: publicSmt,
  z3: publicZ3,
  html: publicHtml,
  external: publicExternal,
  defaultTypeDB: DEFAULT_TYPEDB,
  nodeTypeDB: NODE_TYPEDB,
  resetCache,
  // Re-exports for consumers that want direct access to the
  // assumption system (e.g. tests, browser UIs that need to
  // populate a "choose which assumptions to accept" control).
  AssumptionTracker,
  REASONS,
  DEFAULT_ACCEPT,
});
