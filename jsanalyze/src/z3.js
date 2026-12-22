// z3.js — Wave 11 / Phase D: Z3-backed SMT, per D5.
//
// Contract (DESIGN-DECISIONS.md §D5):
//
//   * Z3 is vendored under `jsanalyze/vendor/z3-solver/` as
//     the single on-disk copy of the 33 MB WASM.
//
//   * The SMT layer loads the shared WASM runtime once through
//     `_initZ3Runtime()` in BOTH Node (`require('z3-solver')`)
//     and the browser (registered explicitly via `setZ3Init(initFn)`
//     from `analyzer/jsanalyze-z3-browser.js`).
//
//   * Each `createZ3Solver(options?)` call produces an isolated
//     `SmtSolver` instance with its own Z3 `Context`/`Solver`
//     handle, per-instance FIFO mutex, per-instance declaration
//     tracker, per-instance LRU SAT cache, and explicit
//     `resetCache()` / `release()` lifecycle — while sharing the
//     33 MB WASM runtime by default (or accepting a custom
//     `options.initZ3` / `options.z3Provider`).
//
//   * Module-level exports (`checkPathSat`, `getModelWithStatus`,
//     `solveWitness`, `refuteTrace`, `resetCache`, etc.) delegate
//     to a default `createZ3Solver()` instance for 100% backwards
//     compatibility.
//
// Z3 is REQUIRED. There is no fallback path; if the solver
// can't load, analysis fails loudly. This mirrors the legacy
// engine's "every formula goes through Z3; no fallback" rule.
//
// Reachability cascade (D6, Layer 5)
// ----------------------------------
//
// The worklist's BRANCH handling calls `checkPathSat(formula)`
// once per unresolved-at-layers-1-4 edge. The function returns
// 'sat' | 'unsat' | 'unknown' and caches results by the
// formula's string expression so repeated branch decisions on
// the same conjunction hit the cache.
//
// The solver uses Z3's push/pop frames to isolate each check
// from subsequent checks: declarations are installed once at
// the persistent solver level, the per-check extras go inside
// a push frame, and pop() restores the solver after the check.
// This matches the legacy engine's `smtSat` pattern.
//
// Post-pass refutation
// --------------------
//
// `refuteTrace(trace)` runs after the worklist completes and
// drops any taint flow whose pathFormula is UNSAT that wasn't
// already killed by the Layer 5 cascade (which kills flows at
// the block level, not at the flow emission point). This is a
// secondary check: Layer 5 handles the common case during the
// walk; refuteTrace catches residuals from flows emitted
// before the path formula reached its final disjunctive form.

'use strict';

const SMT = require('./smt.js');
const RX = require('./regex.js');
const BOUNDS = require('./bounds.js');
const { REASONS } = require('./assumptions.js');
const { checkAborted } = require('./pipeline/context.js');

// --- Shared WASM runtime loader & lock helper -----------------------------
//
// Two loading paths, tried in order:
//
//   1. Custom init registered via `setZ3Init(fn)` (e.g. from the browser
//      Z3 loader `analyzer/jsanalyze-z3-browser.js`).
//
//   2. Node `require('z3-solver')` — the vendored copy under
//      `jsanalyze/vendor/z3-solver/node.js`.
//
//   3. Error — neither path was set up. Loud failure.
function _makeFifoLock() {
  let queue = Promise.resolve();
  return async function withLock(fn) {
    const prev = queue;
    let release;
    queue = new Promise((resolve) => { release = resolve; });
    await prev;
    try {
      return await fn();
    } finally {
      release();
    }
  };
}

let _customInitZ3 = null;
let _sharedRuntime = null;
let _sharedRuntimePromise = null;
let _sharedRuntimeEpoch = 0;
let _nextInstanceId = 0;

// Active solver instances tracked so `resetZ3Instance()` cleanly tears down
// every live instance on browser watchdog recovery. `instance.release()`
// removes dead instances from this Set to prevent leaks.
const _liveInstances = new Set();

function setZ3Init(initFn) {
  if (initFn !== null && typeof initFn !== 'function') {
    throw new TypeError('jsanalyze: z3.setZ3Init expects a function or null');
  }
  if (_customInitZ3 === initFn) return;
  _customInitZ3 = initFn;
  resetZ3Instance();
}

function _initZ3Runtime() {
  if (_sharedRuntimePromise) return _sharedRuntimePromise;
  const epoch = _sharedRuntimeEpoch;
  const p = (async function () {
    let initFn = null;
    if (typeof _customInitZ3 === 'function') {
      initFn = _customInitZ3;
    } else if (typeof window === 'undefined' && typeof module === 'object' && module && module.exports && typeof require === 'function') {
      // Node: require the vendored package by its absolute
      // path under jsanalyze/vendor/z3-solver/.
      const path = require('path');
      const vendorEntry = path.join(__dirname, '..', 'vendor', 'z3-solver', 'node.js');
      const mod = require(vendorEntry);
      initFn = mod.init;
    } else {
      throw new Error(
        'jsanalyze: Z3 is not available. In the browser, register a loader ' +
        'via Jsanalyze.z3.setZ3Init(initFn). ' +
        'In Node, ensure jsanalyze/vendor/z3-solver/ is populated.'
      );
    }
    const api = await initFn();
    const rt = { api, epoch, withLock: _makeFifoLock() };
    if (_sharedRuntimeEpoch === epoch) {
      _sharedRuntime = rt;
    }
    return rt;
  })();
  // Clear cached promise if init fails so a transient load error
  // doesn't permanently poison the process.
  const wrapped = p.then(
    (res) => res,
    (err) => {
      if (_sharedRuntimePromise === wrapped) _sharedRuntimePromise = null;
      throw err;
    }
  );
  _sharedRuntimePromise = wrapped;
  return _sharedRuntimePromise;
}

function _normalizeZ3Handle(provided, contextName, withRuntimeLock, isSharedRuntime) {
  if (!provided || typeof provided !== 'object') {
    throw new Error('jsanalyze: z3Provider/initZ3 returned an invalid Z3 handle');
  }
  const onSetTimeout = typeof provided.onSetTimeout === 'function' ? provided.onSetTimeout : null;
  if (typeof provided.Solver === 'function') {
    return {
      api: provided.api || null,
      Context: provided.Context || null,
      Solver: provided.Solver,
      onSetTimeout,
      withRuntimeLock: withRuntimeLock || null,
      isSharedRuntime: !!isSharedRuntime,
    };
  }
  if (typeof provided.Context === 'function') {
    const context = provided.Context(contextName);
    if (!context || typeof context.Solver !== 'function') {
      throw new Error('jsanalyze: Z3 Context() did not return a Solver constructor');
    }
    return {
      api: provided,
      Context: context,
      Solver: context.Solver,
      onSetTimeout,
      withRuntimeLock: withRuntimeLock || null,
      isSharedRuntime: !!isSharedRuntime,
    };
  }
  if (provided.Context && typeof provided.Context.Solver === 'function') {
    return {
      api: provided.api || null,
      Context: provided.Context,
      Solver: provided.Context.Solver,
      onSetTimeout,
      withRuntimeLock: withRuntimeLock || null,
      isSharedRuntime: !!isSharedRuntime,
    };
  }
  throw new Error('jsanalyze: custom z3Provider/initZ3 must provide Solver or Context');
}

// --- Solver tuning constants & SMT-LIB preamble ---------------------------
//
// Isolate heavy string/regex ops (`str.replace_all`, `str.replace`, `str.in_re`)
// onto a fresh Solver released immediately via `.release()`, and recycle each
// instance's `sharedSolver` periodically so long Node/browser sessions stay rock-solid.
const Z3_ISOLATED_OP_RE = /\((?:str\.replace_all|str\.replace|str\.in_re) /;
const SHARED_SOLVER_RECYCLE_USES = 64;
const SHARED_SOLVER_RECYCLE_DECLS = 128;
const SAT_CACHE_LIMIT = 10000;

function _buildDeclSignature(formula) {
  if (!formula || !formula.sorts) return '';
  const names = Object.keys(formula.sorts).sort();
  let sig = '';
  for (let i = 0; i < names.length; i++) {
    const name = names[i];
    sig += name + ':' + (formula.sorts[name] || 'Int') + ';';
  }
  return sig;
}

const JS_UNARY_STR_OPS = [
  'js.atob',
  'js.decodeURIComponent',
  'js.decodeURI',
  'js.encodeURIComponent',
  'js.encodeURI',
  'js.jsonStringifyInner',
  'js.trim',
  'js.trimStart',
  'js.trimEnd',
  'js.toLowerCase',
  'js.toUpperCase',
  'js.urlProtocol',
  'js.urlOrigin',
  'js.urlHostname',
  'js.urlHost',
  'js.urlHref',
];
const JS_UNARY_STR_PREAMBLE = JS_UNARY_STR_OPS
  .map(op => '(declare-fun ' + op + ' (String) String)\n')
  .join('');
const JS_CUSTOM_OP_RE = /\(js\.(?:atob|decodeURIComponent|decodeURI|encodeURIComponent|encodeURI|jsonStringifyInner|trim|trimStart|trimEnd|toLowerCase|toUpperCase|urlProtocol|urlOrigin|urlHostname|urlHost|urlHref) /;


const {
  buildUrlOpAxioms,
  _substitutePipedSyms,
  _buildSoundNormalizerAxioms,
  _buildSoundDecoderCharsetAxioms,
  _lowerCustomJsOpsForRefutation,
  _hasUrlProtocolOp,
  _hasSymbolicNormalizer,
  _hasSymbolicDecoder,
  _applyJsNormalizer,
  _replaceUrlOpsAst,
  _replaceInnermostNormalizers,
  _replaceOutermostDecoder,
  _encodeDecoderCandidates,
  buildBrowserSourceInvariants,
  addVirtualSourceGuards,
  buildChildToParentMap,
  walkSymbolAncestry,
  materializeNestedTree,
  _rewritePositiveContains,
} = require("./smt-guards.js");

async function _solveWithUrlProtocolAxioms(inst, formula, timeoutMs, opts) {
  const signal = (opts && opts.signal) || null;
  checkAborted(signal);
  const rep = _replaceUrlOpsAst(formula.expr, '__u');
  const cur = rep.expr;
  const entries = rep.entries;
  if (entries.length === 0) {
    return await _solveWithCustomJsOps(inst, formula, timeoutMs, opts);
  }
  const sorts = Object.assign(Object.create(null), formula.sorts || Object.create(null));
  const axioms = buildUrlOpAxioms(entries, 'witness', { expr: cur, sorts });
  const hasHrefFixedPoint = entries.some(e => e.kind === 'href');
  const hasAuthHost = entries.some(e => e.kind === 'hostname' || e.kind === 'host') &&
    cur.indexOf('|__uauth_host|') !== -1;
  const needNoColon = entries.some(e => e.kind === 'hostname');
  const hostCegarGuards = [];
  const seenHostGuards = new Set();
  for (let round = 0; round < (hasAuthHost ? 4 : 1); round++) {
    checkAborted(signal);
    const allAx = axioms.concat(hostCegarGuards);
    const nextExpr = '(and ' + cur + ' ' + allAx.join(' ') + ')';
    const res = await _solveWithCustomJsOps(inst, { expr: nextExpr, sorts, isBool: true }, timeoutMs, opts);
    if (!res || res.status !== 'sat' || !res.model) {
      if (hasHrefFixedPoint && res && (res.status === 'unsat' || res.status === 'unknown')) {
        const soundSorts = Object.assign(Object.create(null), formula.sorts || Object.create(null));
        const soundAxioms = buildUrlOpAxioms(entries, 'witness', {
          expr: cur, sorts: soundSorts, omitHrefFixedPoint: true,
        });
        const soundExpr = soundAxioms.length > 0
          ? '(and ' + cur + ' ' + soundAxioms.join(' ') + ')'
          : cur;
        const soundRes = await _solveWithCustomJsOps(
          inst, { expr: soundExpr, sorts: soundSorts, isBool: true }, timeoutMs, opts
        );
        if (soundRes && soundRes.status === 'unsat') {
          return { status: 'unsat', model: null };
        }
        return { status: 'unknown', model: null };
      }
      return res;
    }
    if (hasAuthHost && typeof res.model.__uauth_host === 'string') {
      const h = res.model.__uauth_host;
      let badChar = null;
      if (h !== h.toLowerCase()) {
        for (let ci = 0; ci < h.length; ci++) {
          if (h[ci] !== h[ci].toLowerCase()) { badChar = h[ci]; break; }
        }
      }
      if (!badChar) {
        const forbidden = needNoColon ? '/?#: \t\r\n@' : '/?# \t\r\n@';
        for (let ci = 0; ci < h.length; ci++) {
          if (forbidden.indexOf(h[ci]) !== -1) { badChar = h[ci]; break; }
        }
      }
      if (!badChar && typeof URL === 'function' && typeof URL.canParse === 'function') {
        const candUrl = 'javascript://' + h + '/%0aalert(1)';
        let validHost = false;
        if (URL.canParse(candUrl)) {
          const parsed = new URL(candUrl);
          validHost = parsed.protocol === 'javascript:' &&
            (needNoColon ? parsed.hostname === h : parsed.host === h);
        }
        if (!validHost) {
          for (let ci = 0; ci < h.length; ci++) {
            if (!/[a-z0-9.:-]/.test(h[ci])) { badChar = h[ci]; break; }
          }
        }
      }
      if (badChar) {
        const g = '(not (str.contains |__uauth_host| ' + SMT.mkConst(badChar).expr + '))';
        if (!seenHostGuards.has(g)) {
          seenHostGuards.add(g);
          hostCegarGuards.push(g);
          continue;
        }
        return { status: 'unknown', model: null };
      }
    }
    const clean = Object.create(null);
    for (const k of Object.keys(res.model)) {
      if (k.startsWith('__uproto_') || k.startsWith('__uorig_') ||
          k.startsWith('__uhostn_') || k.startsWith('__uhost_') ||
          k.startsWith('__uhref_') || k.startsWith('__wuin_') ||
          k.startsWith('__utail_')) continue;
      clean[k] = res.model[k];
    }
    return { status: 'sat', model: clean };
  }
  return { status: 'unknown', model: null };
}

function _rangeGuardForNormalizer(symTok, op, rv) {
  if ((op === 'trim' || op === 'trimStart') && rv.length > 0 && rv.trimStart() !== rv) {
    return '(not (str.prefixof ' + SMT.mkConst(rv[0]).expr + ' ' + symTok + '))';
  }
  if ((op === 'trim' || op === 'trimEnd') && rv.length > 0 && rv.trimEnd() !== rv) {
    return '(not (str.suffixof ' + SMT.mkConst(rv[rv.length - 1]).expr + ' ' + symTok + '))';
  }
  if (op === 'toLowerCase') {
    for (let ci = 0; ci < rv.length; ci++) {
      if (rv[ci] !== rv[ci].toLowerCase()) {
        return '(not (str.contains ' + symTok + ' ' + SMT.mkConst(rv[ci]).expr + '))';
      }
    }
  }
  if (op === 'toUpperCase') {
    for (let ci = 0; ci < rv.length; ci++) {
      if (rv[ci] !== rv[ci].toUpperCase()) {
        return '(not (str.contains ' + symTok + ' ' + SMT.mkConst(rv[ci]).expr + '))';
      }
    }
  }
  return null;
}

async function _solveWithStringNormalizers(inst, formula, timeoutMs, opts) {
  const signal = (opts && opts.signal) || null;
  checkAborted(signal);
  const rep = _replaceInnermostNormalizers(formula.expr);
  if (rep.entries.length === 0) {
    return await inst.getModelRaw(formula, timeoutMs, signal);
  }
  const origSorts = formula.sorts || Object.create(null);
  const baseSorts = Object.assign(Object.create(null), origSorts);
  const eqGuards = [];
  for (const e of rep.entries) {
    baseSorts[e.symName] = 'String';
    eqGuards.push('(= |' + e.symName + '| ' + e.innerExpr + ')');
  }
  const stripNorms = (model) => {
    const clean = Object.create(null);
    for (const k of Object.keys(model)) {
      if (k.startsWith('__norm_')) continue;
      clean[k] = model[k];
    }
    return clean;
  };
  const verifyConcreteModel = async (model, actualBySym) => {
    const normRepl = new Map();
    for (const e of rep.entries) {
      normRepl.set(e.symName, SMT.astOf(SMT.mkConst(actualBySym[e.symName])));
    }
    const verifyExpr = _substitutePipedSyms(rep.expr, normRepl);
    const pinEqs = [];
    for (const s of Object.keys(origSorts)) {
      if (!Object.prototype.hasOwnProperty.call(model, s)) continue;
      const symTok = SMT.mkSym(s, origSorts[s]).expr;
      pinEqs.push('(= ' + symTok + ' ' + SMT.mkConst(model[s]).expr + ')');
    }
    const fullVerifyExpr = pinEqs.length > 0
      ? '(and ' + verifyExpr + ' ' + pinEqs.join(' ') + ')'
      : verifyExpr;
    const verifyRes = await _solveWithCustomJsOps(inst, { expr: fullVerifyExpr, sorts: origSorts, isBool: true }, timeoutMs, opts);
    return !!(verifyRes && verifyRes.status === 'sat' && verifyRes.model);
  };

  // Optimistic fixed-point CEGAR (`|__norm_k| = INNER_k`) + sound range axioms
  // in `cegarGuards`. Fast SAT synthesis with exact JS verification.
  const cegarGuards = [];
  const seenCegar = new Set();
  for (let round = 0; round < 4; round++) {
    checkAborted(signal);
    const allGuards = eqGuards.concat(cegarGuards);
    const roundExpr = '(and ' + rep.expr + ' ' + allGuards.join(' ') + ')';
    const res = await _solveWithCustomJsOps(inst, { expr: roundExpr, sorts: baseSorts, isBool: true }, timeoutMs, opts);
    if (!res || res.status !== 'sat' || !res.model) {
      if (res && res.status === 'unsat') {
        // `eqGuards` is a strengthening fixed-point assumption (`norm(x) = x`).
        // Re-check WITHOUT `eqGuards` using only sound axioms before claiming UNSAT.
        const soundAxioms = _buildSoundNormalizerAxioms(rep.entries, rep.expr, true);
        const soundExpr = soundAxioms.length > 0
          ? '(and ' + rep.expr + ' ' + soundAxioms.join(' ') + ')'
          : rep.expr;
        const soundRes = await _solveWithCustomJsOps(
          inst,
          { expr: soundExpr, sorts: baseSorts, isBool: true }, timeoutMs, opts
        );
        if (soundRes && soundRes.status === 'unsat') {
          return { status: 'unsat', model: null };
        }
        if (soundRes && soundRes.status === 'sat' && soundRes.model) {
          const evalWitness = Object.assign(Object.create(null), soundRes.model);
          const actualBySym = Object.create(null);
          let allEval = true;
          for (const e of rep.entries) {
            const innerVal = SMT.evalSmtString(e.innerExpr, evalWitness);
            if (innerVal === null) { allEval = false; break; }
            const actual = _applyJsNormalizer(e.op, innerVal);
            actualBySym[e.symName] = actual;
            evalWitness[e.symName] = actual;
          }
          if (allEval && await verifyConcreteModel(soundRes.model, actualBySym)) {
            return { status: 'sat', model: stripNorms(soundRes.model) };
          }
        }
        return { status: 'unknown', model: null };
      }
      return res;
    }
    const actualBySym = Object.create(null);
    const mismatched = [];
    for (const e of rep.entries) {
      let rawVal = typeof res.model[e.symName] === 'string' ? res.model[e.symName] : '';
      if (e.innerExpr.startsWith('|__norm_') && e.innerExpr.endsWith('|')) {
        const refSym = e.innerExpr.slice(1, -1);
        if (Object.prototype.hasOwnProperty.call(actualBySym, refSym)) {
          rawVal = actualBySym[refSym];
        }
      }
      const actual = _applyJsNormalizer(e.op, rawVal);
      actualBySym[e.symName] = actual;
      if (actual !== res.model[e.symName]) {
        mismatched.push({ entry: e, rawVal, actual });
      }
    }
    if (mismatched.length === 0) {
      return { status: 'sat', model: stripNorms(res.model) };
    }
    if (await verifyConcreteModel(res.model, actualBySym)) {
      return { status: 'sat', model: stripNorms(res.model) };
    }

    let addedGuard = false;
    for (const m of mismatched) {
      const g = _rangeGuardForNormalizer('|' + m.entry.symName + '|', m.entry.op, m.rawVal);
      if (g && !seenCegar.has(g)) {
        seenCegar.add(g);
        cegarGuards.push(g);
        addedGuard = true;
      }
    }
    if (!addedGuard) break;
  }
  return { status: 'unknown', model: null };
}

const _JSON_INNER_ESCAPE_RE =
  '(str.to_re ' + SMT.mkConst('\\"').expr + ') ' +
  '(str.to_re ' + SMT.mkConst('\\\\').expr + ') ' +
  '(str.to_re ' + SMT.mkConst('\\n').expr + ') ' +
  '(str.to_re ' + SMT.mkConst('\\r').expr + ') ' +
  '(str.to_re ' + SMT.mkConst('\\t').expr + ') ' +
  '(str.to_re ' + SMT.mkConst('\\b').expr + ') ' +
  '(str.to_re ' + SMT.mkConst('\\f').expr + ')';

async function _solveWithDecoderReduction(inst, rootFormula, timeoutMs, opts) {
  const signal = (opts && opts.signal) || null;
  checkAborted(signal);
  const stack = [{ formula: rootFormula, depth: 0, pinned: false }];
  let lastRes = { status: 'unknown', model: null };

  while (stack.length > 0) {
    checkAborted(signal);
    const frame = stack.pop();
    const formula = frame.formula;
    const depth = frame.depth;
    if (!formula || typeof formula.expr !== 'string' ||
        depth > BOUNDS.WITNESS_DECODER_NESTING_LIMIT || !_hasSymbolicDecoder(formula.expr)) {
      const r = await inst.getModelRaw(formula, timeoutMs, signal);
      if (r && r.status === 'sat' && r.model) {
        const cleanModel = Object.create(null);
        for (const k of Object.keys(r.model)) {
          if (k.startsWith('__dec_')) continue;
          cleanModel[k] = r.model[k];
        }
        return { status: 'sat', model: cleanModel };
      }
      if (r) lastRes = (frame.pinned && r.status === 'unsat') ? { status: 'unknown', model: null } : r;
      continue;
    }
    const rep = _replaceOutermostDecoder(formula.expr, depth);
    if (rep.entries.length === 0) {
      const r = await inst.getModelRaw(formula, timeoutMs, signal);
      if (r && r.status === 'sat' && r.model) {
        const cleanModel = Object.create(null);
        for (const k of Object.keys(r.model)) {
          if (k.startsWith('__dec_')) continue;
          cleanModel[k] = r.model[k];
        }
        return { status: 'sat', model: cleanModel };
      }
      if (r) lastRes = (frame.pinned && r.status === 'unsat') ? { status: 'unknown', model: null } : r;
      continue;
    }
    const step1Sorts = Object.assign(Object.create(null), formula.sorts || Object.create(null));
    const asciiGuards = [];
    for (const e of rep.entries) {
      step1Sorts[e.symName] = 'String';
      if (e.op === 'jsonStringifyInner') {
        asciiGuards.push('(str.in_re |' + e.symName + '| (re.* (re.union (re.range " " "!") (re.range "#" "[") (re.range "]" "~") ' + _JSON_INNER_ESCAPE_RE + ')))');
      } else {
        asciiGuards.push('(str.in_re |' + e.symName + '| (re.* (re.range " " "~")))');
      }
    }
    const soundCharsetAxioms = _buildSoundDecoderCharsetAxioms(rep.entries, rep.expr);
    const step1BaseExpr = soundCharsetAxioms.length > 0
      ? '(and ' + rep.expr + ' ' + soundCharsetAxioms.join(' ') + ')'
      : rep.expr;
    let step1Res = await inst.getModelRaw(
      { expr: step1BaseExpr, sorts: step1Sorts, isBool: true },
      timeoutMs,
      signal
    );
    if (!step1Res || step1Res.status !== 'sat' || !step1Res.model) {
      if (step1Res) {
        lastRes = (frame.pinned && step1Res.status === 'unsat')
          ? { status: 'unknown', model: null }
          : step1Res;
      }
      continue;
    }

    let needAsciiRetry = false;
    for (const e of rep.entries) {
      const decoded = typeof step1Res.model[e.symName] === 'string'
        ? step1Res.model[e.symName]
        : '';
      if (_encodeDecoderCandidates(e.op, decoded) === null) {
        needAsciiRetry = true;
        break;
      }
    }
    if (needAsciiRetry) {
      checkAborted(signal);
      const step1AsciiExpr = '(and ' + step1BaseExpr + ' ' + asciiGuards.join(' ') + ')';
      step1Res = await inst.getModelRaw(
        { expr: step1AsciiExpr, sorts: step1Sorts, isBool: true },
        timeoutMs,
        signal
      );
      if (!step1Res || step1Res.status !== 'sat' || !step1Res.model) {
        // `asciiGuards` is a strengthening constraint — never report false UNSAT.
        lastRes = (step1Res && step1Res.status === 'unsat')
          ? { status: 'unknown', model: null }
          : (step1Res || { status: 'unknown', model: null });
        continue;
      }
    }

    const decRepl = new Map();
    const entrySpecs = [];
    let allEncoded = true;
    for (const e of rep.entries) {
      const decoded = typeof step1Res.model[e.symName] === 'string'
        ? step1Res.model[e.symName]
        : '';
      const candidates = _encodeDecoderCandidates(e.op, decoded);
      if (!candidates || candidates.length === 0) {
        allEncoded = false;
        break;
      }
      decRepl.set(e.symName, SMT.astOf(SMT.mkConst(decoded)));
      entrySpecs.push({ entry: e, candidates });
    }
    if (!allEncoded) {
      lastRes = { status: 'unknown', model: null };
      continue;
    }
    const concreteExpr = _substitutePipedSyms(rep.expr, decRepl);

    const plans = [entrySpecs.map(() => 0)];
    const hasSecondary = entrySpecs.some(s => s.candidates.length > 1);
    if (hasSecondary) {
      plans.push(entrySpecs.map(s => (s.candidates.length > 1 ? 1 : 0)));
      if (entrySpecs.length > 1) {
        for (let i = 0; i < entrySpecs.length; i++) {
          if (entrySpecs[i].candidates.length > 1) {
            const plan = entrySpecs.map(() => 0);
            plan[i] = 1;
            plans.push(plan);
          }
        }
      }
    }

    // Push in reverse so plan[0] runs first (LIFO stack order).
    for (let pi = plans.length - 1; pi >= 0; pi--) {
      const plan = plans[pi];
      const eqConstraints = [];
      for (let i = 0; i < entrySpecs.length; i++) {
        const enc = entrySpecs[i].candidates[plan[i]];
        const encLit = SMT.mkConst(enc).expr;
        eqConstraints.push('(= ' + entrySpecs[i].entry.innerExpr + ' ' + encLit + ')');
      }
      const step2Expr = '(and ' + concreteExpr + ' ' + eqConstraints.join(' ') + ')';
      stack.push({
        formula: { expr: step2Expr, sorts: formula.sorts || Object.create(null), isBool: true },
        depth: depth + 1,
        pinned: true,
      });
    }
  }
  return lastRes;
}

async function _solveWithCustomJsOps(inst, formula, timeoutMs, opts) {
  const signal = (opts && opts.signal) || null;
  checkAborted(signal);
  if (!formula || typeof formula.expr !== 'string') {
    return await inst.getModelRaw(formula, timeoutMs, signal);
  }
  if (_hasUrlProtocolOp(formula.expr)) {
    return await _solveWithUrlProtocolAxioms(inst, formula, timeoutMs, opts);
  }
  if (_hasSymbolicNormalizer(formula.expr)) {
    return await _solveWithStringNormalizers(inst, formula, timeoutMs, opts);
  }
  if (_hasSymbolicDecoder(formula.expr)) {
    return await _solveWithDecoderReduction(inst, formula, timeoutMs, opts);
  }
  return await inst.getModelRaw(formula, timeoutMs, signal);
}

// Decode SMT-LIB v2.6 `\u{hex}` escapes emitted by Z3's String
// AST printer into JS UTF-16 code units / code points.
function decodeZ3StringEscapes(s) {
  return s.replace(/\\u\{([0-9a-fA-F]{1,6})\}/g, (m, hex) => {
    const cp = parseInt(hex, 16);
    if (cp > 0x10FFFF) return m;
    if (cp <= 0xffff) return String.fromCharCode(cp);
    return String.fromCodePoint(cp);
  });
}

// astToJs — decode a Z3 model AST into a JS primitive.
function astToJs(ast, sort) {
  if (ast == null) return undefined;
  const hasAsString = typeof ast.asString === 'function';
  if (sort === 'String') {
    // On real z3-solver 5.x `SeqImpl` objects (`typeof ast.ast === 'number'`),
    // `asString()` throws `Not a string value` if the evaluated AST is not a
    // concrete string literal (e.g. an uninterpreted/symbolic term). Check the
    // SMT-LIB printer first so we stay 100% catch-free.
    if (hasAsString && typeof ast.ast === 'number') {
      const printed = String(ast);
      if (printed.length >= 2 && printed[0] === '"' && printed[printed.length - 1] === '"') {
        return decodeZ3StringEscapes(ast.asString());
      }
      return '';
    }
    const raw = hasAsString ? ast.asString() : String(ast);
    if (raw == null) return undefined;
    let str = raw;
    if (!hasAsString && str.length >= 2 && str[0] === '"' && str[str.length - 1] === '"') {
      str = str.slice(1, -1).replace(/""/g, '"');
    }
    return decodeZ3StringEscapes(str);
  }
  const raw = (hasAsString && typeof ast.ast !== 'number') ? ast.asString() : String(ast);
  if (raw == null) return undefined;
  if (sort === 'Bool') {
    return raw === 'true';
  }
  // Int / Real: handle `(- N)`, `a/b`, `-a/b`, `(/ a b)`, `(- (/ a b))`.
  const negRat = raw.match(/^\(- \(\/ (\d+(?:\.\d+)?) (\d+(?:\.\d+)?)\)\)$/);
  if (negRat) return -(Number(negRat[1]) / Number(negRat[2]));
  const posRat = raw.match(/^\(\/ (\d+(?:\.\d+)?) (\d+(?:\.\d+)?)\)$/);
  if (posRat) return Number(posRat[1]) / Number(posRat[2]);
  const slashRat = raw.match(/^(-?\d+(?:\.\d+)?)\/(\d+(?:\.\d+)?)$/);
  if (slashRat) return Number(slashRat[1]) / Number(slashRat[2]);
  const negNum = raw.match(/^\(- (\d+(?:\.\d+)?)\)$/);
  if (negNum) return -Number(negNum[1]);
  const n = Number(raw);
  return Number.isNaN(n) ? raw : n;
}

// --- _refuteTrace ---------------------------------------------------------
//
// Post-pass refutation over a completed trace. For each flow
// whose pathFormula is non-null, ask `inst.checkPathSat`; drop flows
// with 'unsat' verdicts into `trace.refutedFlows`. Raises an
// `unsolvable-math` assumption when Z3 returns 'unknown' and an
// AssumptionTracker is supplied.
async function _refuteTrace(inst, trace, timeoutMsOrOpts, assumptionsArg) {
  let timeoutMs = timeoutMsOrOpts;
  let assumptions = assumptionsArg;
  let opts = null;
  if (timeoutMsOrOpts && typeof timeoutMsOrOpts === 'object') {
    opts = timeoutMsOrOpts;
    timeoutMs = timeoutMsOrOpts.timeoutMs;
    if (assumptions === undefined) assumptions = timeoutMsOrOpts.assumptions;
  }
  const signal = (opts && opts.signal) || null;
  checkAborted(signal);
  inst.stats.refuteCalls++;
  if (!trace || !trace.taintFlows || trace.taintFlows.length === 0) {
    return trace;
  }
  const kept = [];
  const refuted = trace.refutedFlows ? trace.refutedFlows.slice() : [];
  for (const flow of trace.taintFlows) {
    checkAborted(signal);
    const f = flow.pathFormula;
    if (!f) {
      kept.push(flow);
      inst.stats.keptFlows++;
      continue;
    }
    const verdict = await inst.checkPathSat(f, timeoutMs, opts);
    checkAborted(signal);
    if (verdict === 'unsat') {
      refuted.push(flow);
      inst.stats.refutedFlows++;
    } else {
      if (verdict === 'unknown') {
        inst.stats.unknownFlows++;
        if (assumptions) {
          const loc = (flow.sink && flow.sink.location) ||
            { file: '<solver>', line: 0, col: 0, pos: 0 };
          assumptions.raise(
            REASONS.UNSOLVABLE_MATH,
            f.incompatible
              ? 'SMT formula incompatible with solver sorts — kept flow conservatively'
              : 'Z3 returned unknown/timeout on path feasibility — kept flow conservatively',
            loc
          );
        }
      }
      kept.push(flow);
      inst.stats.keptFlows++;
    }
  }
  if (Object.isFrozen(trace)) {
    const outRefuted = refuted.length > 0 ? refuted : (trace.refutedFlows || []);
    return Object.freeze(Object.assign({}, trace, {
      taintFlows: Object.freeze(kept),
      refutedFlows: Object.freeze(outRefuted),
    }));
  }
  trace.taintFlows = kept;
  if (refuted.length > 0) trace.refutedFlows = refuted;
  return trace;
}


async function _solveWithBrowserInvariants(inst, candFormula, symbolTable, timeoutMs, signal) {
  checkAborted(signal);
  const modelOpts = signal ? { signal } : undefined;
  const inv = buildBrowserSourceInvariants(candFormula, symbolTable);
  if (inv) {
    let simpFormula = candFormula;
    const sl1Syms = [];
    const sl1OrigSyms = new Set();
    const candRoot = SMT.astOf(candFormula);
    if (candRoot && symbolTable && candFormula.sorts) {
      const sliceBySym = new Map();
      for (const symName of Object.keys(candFormula.sorts)) {
        if (candFormula.sorts[symName] !== 'String') continue;
        const meta = symbolTable[symName];
        if (!meta) continue;
        let pfx = null;
        if (meta.prop === 'hash' && meta.delivery === 'location-fragment') pfx = '#';
        else if (meta.prop === 'search' && meta.delivery === 'location-search' && !meta.queryParam) pfx = '?';
        else if (meta.prop === 'pathname' && meta.delivery === 'location-pathname') pfx = '/';
        if (!pfx) continue;
        const encSym = SMT._internals.quoteName(symName).slice(1, -1);
        sliceBySym.set(encSym, { symName, pfx, tailSym: null });
      }
      if (sliceBySym.size > 0) {
        let sorts = null;
        const extraEqs = [];
        const rewritten = SMT.rewriteSmtAst(candRoot, (n) => {
          if (n && n.op === 'str.substr' && Array.isArray(n.args) && n.args.length === 3 &&
              n.args[0] && n.args[0].sym !== undefined && n.args[0].piped &&
              n.args[1] && n.args[1].int === 1 &&
              n.args[2] && n.args[2].op === '-' && Array.isArray(n.args[2].args) && n.args[2].args.length === 2 &&
              n.args[2].args[1] && n.args[2].args[1].int === 1 &&
              n.args[2].args[0] && n.args[2].args[0].op === 'str.len' &&
              Array.isArray(n.args[2].args[0].args) && n.args[2].args[0].args.length === 1 &&
              n.args[2].args[0].args[0] && n.args[2].args[0].args[0].sym === n.args[0].sym &&
              n.args[2].args[0].args[0].piped) {
            const spec = sliceBySym.get(n.args[0].sym);
            if (spec) {
              if (!spec.tailSym) {
                spec.tailSym = '__sl1_' + sl1Syms.length;
                sl1Syms.push(spec.tailSym);
                sl1OrigSyms.add(spec.symName);
                if (!sorts) sorts = Object.assign(Object.create(null), candFormula.sorts);
                sorts[spec.tailSym] = 'String';
                const qSym = SMT._internals.quoteName(spec.symName);
                extraEqs.push('(= ' + qSym + ' (str.++ ' + SMT.mkConst(spec.pfx).expr + ' |' + spec.tailSym + '|))');
              }
              return { sym: spec.tailSym, piped: true };
            }
          }
          return n;
        });
        if (extraEqs.length > 0) {
          simpFormula = {
            expr: '(and ' + SMT.serializeSmtAst(rewritten) + ' ' + extraEqs.join(' ') + ')',
            sorts,
            isBool: true,
          };
        }
      }
    }
    let preferred;
    if (sl1Syms.length > 0) {
      const siblingInv = buildBrowserSourceInvariants(candFormula, symbolTable, sl1OrigSyms);
      preferred = siblingInv ? SMT.mkAnd(simpFormula, siblingInv) : simpFormula;
    } else {
      preferred = SMT.mkAnd(candFormula, inv);
    }
    if (preferred && !preferred.incompatible) {
      const prefRes = await inst.getModelWithStatus(preferred, timeoutMs, modelOpts);
      checkAborted(signal);
      if (prefRes && prefRes.status === 'sat' && prefRes.model) {
        if (sl1Syms.length > 0) {
          const clean = Object.create(null);
          for (const k of Object.keys(prefRes.model)) {
            if (k.startsWith('__sl1_')) continue;
            clean[k] = prefRes.model[k];
          }
          return { status: 'sat', model: clean };
        }
        return prefRes;
      }
      if (prefRes && prefRes.status === 'unknown' && sl1Syms.length === 0 &&
          candRoot && candFormula.sorts && symbolTable) {
        const stSorts = Object.assign(Object.create(null), candFormula.sorts);
        const pfxByEncSym = new Map();
        for (const symName of Object.keys(candFormula.sorts)) {
          if (candFormula.sorts[symName] !== 'String') continue;
          const meta = symbolTable[symName];
          if (!meta) continue;
          let pfx = null;
          if (meta.prop === 'hash' && meta.delivery === 'location-fragment') pfx = '#';
          else if (meta.prop === 'search' && meta.delivery === 'location-search' && !meta.queryParam) pfx = '?';
          else if (meta.prop === 'pathname' && meta.delivery === 'location-pathname') pfx = '/';
          else if (meta.delivery === 'postMessage:origin' || meta.delivery === 'referrer') pfx = 'https://';
          if (!pfx) continue;
          const qSym = SMT._internals.quoteName(symName);
          pfxByEncSym.set(qSym.slice(1, -1), { symName, tailName: null, pfx, qSym });
        }
        const pfxRewrites = [];
        const rewrittenPos = pfxByEncSym.size > 0
          ? _rewritePositiveContains(candRoot, pfxByEncSym, pfxRewrites, stSorts)
          : candRoot;
        if (pfxRewrites.length > 0) {
          const eqParts = pfxRewrites.map(rw =>
            '(= ' + rw.qSym + ' (str.++ ' + SMT.mkConst(rw.pfx).expr + ' |' + rw.tailName + '|))'
          );
          const pfxOrigSyms = new Set(pfxRewrites.map(rw => rw.symName));
          const sibInv = buildBrowserSourceInvariants(candFormula, symbolTable, pfxOrigSyms);
          let strongFormula = {
            expr: '(and ' + SMT.serializeSmtAst(rewrittenPos) + ' ' + eqParts.join(' ') + ')',
            sorts: stSorts,
            isBool: true,
          };
          if (sibInv) strongFormula = SMT.mkAnd(strongFormula, sibInv);
          const stRes = await inst.getModelWithStatus(strongFormula, timeoutMs, modelOpts);
          checkAborted(signal);
          if (stRes && stRes.status === 'sat' && stRes.model) {
            const clean = Object.create(null);
            for (const k of Object.keys(stRes.model)) {
              if (k.startsWith('__pfx_')) continue;
              clean[k] = stRes.model[k];
            }
            return { status: 'sat', model: clean };
          }
        }
      }
    }
  }
  return await inst.getModelWithStatus(candFormula, timeoutMs, modelOpts);
}

async function _resolveVirtualDecoderRoots(inst, initialWitness, initialSolveFormula, symbolTable, timeoutMs, signal) {
  checkAborted(signal);
  if (!initialWitness || !symbolTable) return null;

  const childToParent = buildChildToParentMap(null, symbolTable);
  let witness = initialWitness;
  let solveFormula = initialSolveFormula;
  let resolvedAny = false;

  for (let depth = 0; depth <= BOUNDS.WITNESS_DECODER_NESTING_LIMIT; depth++) {
    checkAborted(signal);
    const jsonGroups = Object.create(null);
    const splitGroups = Object.create(null);
    const regexGroups = Object.create(null);
    const virtualSyms = new Set();
    const symToVirtualRoot = Object.create(null);

    for (const sym of Object.keys(witness)) {
      const anc = walkSymbolAncestry(sym, childToParent);
      if (!anc.path.length) continue;
      const rMeta = symbolTable[anc.root];
      if (!rMeta) continue;
      if (rMeta.jsonRoot && rMeta.jsonSourceExpr) {
        virtualSyms.add(sym);
        symToVirtualRoot[sym] = anc.root;
        if (!jsonGroups[anc.root]) jsonGroups[anc.root] = { meta: rMeta, entries: [] };
        jsonGroups[anc.root].entries.push({ path: anc.path, value: witness[sym] });
      } else if (rMeta.splitRoot && rMeta.splitSourceExpr) {
        virtualSyms.add(sym);
        symToVirtualRoot[sym] = anc.root;
        if (!splitGroups[anc.root]) splitGroups[anc.root] = { meta: rMeta, parts: Object.create(null), maxIdx: -1 };
        const meta = symbolTable[sym];
        const idx = (meta && typeof meta.splitIndex === 'number') ? meta.splitIndex : Number(anc.path[0]);
        if (Number.isInteger(idx) && idx >= 0) {
          splitGroups[anc.root].parts[idx] = String(witness[sym]);
          if (idx > splitGroups[anc.root].maxIdx) splitGroups[anc.root].maxIdx = idx;
        }
      } else if (rMeta.regexRoot && rMeta.reSourceExpr) {
        virtualSyms.add(sym);
        symToVirtualRoot[sym] = anc.root;
        if (!regexGroups[anc.root]) regexGroups[anc.root] = { meta: rMeta, caps: Object.create(null) };
        const meta = symbolTable[sym];
        const idx = (meta && typeof meta.reGroupIndex === 'number') ? meta.reGroupIndex : Number(anc.path[0]);
        if (Number.isInteger(idx) && idx >= 1) {
          regexGroups[anc.root].caps[idx] = String(witness[sym]);
        }
      }
    }

    if (solveFormula && solveFormula.sorts) {
      for (const sym of Object.keys(solveFormula.sorts)) {
        if (virtualSyms.has(sym)) continue;
        const anc = walkSymbolAncestry(sym, childToParent);
        if (!anc.path.length) continue;
        const rMeta = symbolTable[anc.root];
        if (rMeta && (
            (rMeta.jsonRoot && rMeta.jsonSourceExpr) ||
            (rMeta.splitRoot && rMeta.splitSourceExpr) ||
            (rMeta.regexRoot && rMeta.reSourceExpr))) {
          virtualSyms.add(sym);
          symToVirtualRoot[sym] = anc.root;
        }
      }
    }

    const allJsonRoots = Object.keys(jsonGroups);
    const allSplitRoots = Object.keys(splitGroups);
    const allRegexRoots = Object.keys(regexGroups);
    if (allJsonRoots.length === 0 && allSplitRoots.length === 0 && allRegexRoots.length === 0) {
      return resolvedAny ? { status: 'sat', model: witness } : null;
    }

    const dependedRoots = new Set();
    const markDeps = (srcSorts) => {
      if (!srcSorts) return;
      for (const s of Object.keys(srcSorts)) {
        const anc = walkSymbolAncestry(s, childToParent);
        if (anc.path.length && (jsonGroups[anc.root] || splitGroups[anc.root] || regexGroups[anc.root])) {
          dependedRoots.add(anc.root);
        }
      }
    };
    for (const r of allJsonRoots) markDeps(jsonGroups[r].meta.jsonSourceSorts);
    for (const r of allSplitRoots) markDeps(splitGroups[r].meta.splitSourceSorts);
    for (const r of allRegexRoots) markDeps(regexGroups[r].meta.reSourceSorts);

    const jsonRoots = allJsonRoots.filter(r => !dependedRoots.has(r));
    const splitRoots = allSplitRoots.filter(r => !dependedRoots.has(r));
    const regexRoots = allRegexRoots.filter(r => !dependedRoots.has(r));
    const activeRootSet = new Set(jsonRoots.concat(splitRoots, regexRoots));
    if (activeRootSet.size === 0) {
      for (const r of allJsonRoots) { jsonRoots.push(r); activeRootSet.add(r); }
      for (const r of allSplitRoots) { splitRoots.push(r); activeRootSet.add(r); }
      for (const r of allRegexRoots) { regexRoots.push(r); activeRootSet.add(r); }
    }

    const activeVirtualSyms = new Set();
    for (const sym of virtualSyms) {
      const vr = symToVirtualRoot[sym];
      if (vr && activeRootSet.has(vr)) activeVirtualSyms.add(sym);
    }

    const sorts = Object.assign(Object.create(null), (solveFormula && solveFormula.sorts) || Object.create(null));
    const pipedSubstMap = new Map();
    const unpipedSubstMap = new Map();
    for (const sym of activeVirtualSyms) {
      const sort = sorts[sym] || 'String';
      delete sorts[sym];
      const encSym = SMT._internals.quoteName(sym).slice(1, -1);
      const rawVal = Object.prototype.hasOwnProperty.call(witness, sym)
        ? witness[sym]
        : (sort === 'Int' ? 0 : (sort === 'Bool' ? false : ''));
      const constAst = SMT.astOf(SMT.mkConst(rawVal));
      pipedSubstMap.set(encSym, constAst);
      unpipedSubstMap.set(sym, constAst);
    }
    const solveRoot = SMT.astOf(solveFormula);
    const expr = solveRoot
      ? SMT.serializeSmtAst(SMT.rewriteSmtAst(solveRoot, (n) => {
          if (!n || n.sym === undefined) return n;
          if (n.piped) {
            if (pipedSubstMap.has(n.sym)) return pipedSubstMap.get(n.sym);
          } else {
            if (unpipedSubstMap.has(n.sym)) return unpipedSubstMap.get(n.sym);
          }
          return n;
        }))
      : 'true';

    const eqs = [];
    const relaxedEqs = [];
    let hasRelaxed = false;
    for (const root of jsonRoots) {
      const g = jsonGroups[root];
      const materialized = materializeNestedTree(g.entries);
      const encoded = JSON.stringify(materialized);
      const lit = SMT.mkConst(encoded).expr;
      const eq = '(= ' + g.meta.jsonSourceExpr + ' ' + lit + ')';
      eqs.push(eq);
      relaxedEqs.push(eq);
      const srcSorts = g.meta.jsonSourceSorts || {};
      for (const sk of Object.keys(srcSorts)) sorts[sk] = srcSorts[sk];
    }
    for (const root of splitRoots) {
      const g = splitGroups[root];
      const arr = [];
      for (let i = 0; i <= g.maxIdx; i++) {
        arr.push(Object.prototype.hasOwnProperty.call(g.parts, i) ? g.parts[i] : '');
      }
      const encoded = arr.join(g.meta.splitSep);
      const lit = SMT.mkConst(encoded).expr;
      const eq = '(= ' + g.meta.splitSourceExpr + ' ' + lit + ')';
      eqs.push(eq);
      relaxedEqs.push(eq);
      const srcSorts = g.meta.splitSourceSorts || {};
      for (const sk of Object.keys(srcSorts)) sorts[sk] = srcSorts[sk];
    }
    const regexVerifiers = [];
    for (const root of regexRoots) {
      const g = regexGroups[root];
      const segs = g.meta.reSegments || [];
      let encoded = '';
      for (let si = 0; si < segs.length; si++) {
        const seg = segs[si];
        if (seg.kind === 'lit') encoded += seg.value;
        else if (seg.kind === 'noncap') encoded += seg.sample;
        else if (seg.kind === 'cap') {
          encoded += Object.prototype.hasOwnProperty.call(g.caps, seg.index)
            ? g.caps[seg.index]
            : seg.defaultSample;
        }
      }
      const cleanFlags = String(g.meta.reFlags || '').replace(/[gy]/g, '');
      if (typeof g.meta.rePattern !== 'string' || !/^[dimsuv]*$/.test(cleanFlags)) {
        return { status: 'unknown', model: null };
      }
      // The program's regex is only run natively when the engine's regex
      // front end proves it free of super-linear backtracking.
      const reParsed = RX.parseRegex(g.meta.rePattern, cleanFlags);
      if (!reParsed.ok || !RX.executionProfile(reParsed).safe) {
        return { status: 'unknown', model: null };
      }
      const reProfile = RX.executionProfile(reParsed);
      const jsRe = new RegExp(g.meta.rePattern, cleanFlags);
      const checkMatch = (str) => {
        if (RX.estimatedSteps(reProfile, str.length) > RX.NATIVE_REGEX_STEP_BUDGET) return false;
        const m = jsRe.exec(str);
        if (!m) return false;
        for (const k of Object.keys(g.caps)) {
          if (m[Number(k)] !== g.caps[k]) return false;
        }
        return true;
      };
      if (!checkMatch(encoded)) return { status: 'unknown', model: null };
      if (!g.meta.reAnchoredStart) {
        const rawSrc = g.meta.reSourceExpr.trim();
        const bareSym = (rawSrc.startsWith('|') && rawSrc.endsWith('|') && rawSrc.indexOf('|', 1) === rawSrc.length - 1)
          ? SMT._internals.unquoteName(rawSrc)
          : rawSrc;
        const srcMeta = symbolTable[bareSym];
        if (srcMeta) {
          let pfx = null;
          if (srcMeta.prop === 'hash' && srcMeta.delivery === 'location-fragment') pfx = '#';
          else if (srcMeta.prop === 'search' && srcMeta.delivery === 'location-search' && !srcMeta.queryParam) pfx = '?';
          else if (srcMeta.prop === 'pathname' && srcMeta.delivery === 'location-pathname') pfx = '/';
          else if (srcMeta.prop === 'href' && srcMeta.delivery === 'location-href') pfx = 'https://example.com/?';
          if (pfx && !encoded.startsWith(pfx) && checkMatch(pfx + encoded)) {
            encoded = pfx + encoded;
          }
        }
      }
      const lit = SMT.mkConst(encoded).expr;
      eqs.push('(= ' + g.meta.reSourceExpr + ' ' + lit + ')');
      if (!g.meta.reAnchoredStart) {
        hasRelaxed = true;
        relaxedEqs.push('(str.suffixof ' + lit + ' ' + g.meta.reSourceExpr + ')');
        regexVerifiers.push({ sourceExpr: g.meta.reSourceExpr, checkMatch });
      } else if (!g.meta.reAnchoredEnd) {
        hasRelaxed = true;
        relaxedEqs.push('(str.prefixof ' + lit + ' ' + g.meta.reSourceExpr + ')');
        regexVerifiers.push({ sourceExpr: g.meta.reSourceExpr, checkMatch });
      } else {
        relaxedEqs.push('(= ' + g.meta.reSourceExpr + ' ' + lit + ')');
      }
      const srcSorts = g.meta.reSourceSorts || {};
      for (const sk of Object.keys(srcSorts)) sorts[sk] = srcSorts[sk];
    }

    let nextFormula = { expr: '(and ' + expr + ' ' + eqs.join(' ') + ')', sorts, isBool: true };
    let step2 = await inst.solveWithBrowserInvariants(nextFormula, symbolTable, timeoutMs, signal);
    checkAborted(signal);
    if ((!step2 || step2.status !== 'sat' || !step2.model) && hasRelaxed) {
      const relaxedFormula = { expr: '(and ' + expr + ' ' + relaxedEqs.join(' ') + ')', sorts, isBool: true };
      const r2 = await inst.solveWithBrowserInvariants(relaxedFormula, symbolTable, timeoutMs, signal);
      checkAborted(signal);
      if (r2 && r2.status === 'sat' && r2.model) {
        let allMatch = true;
        for (const rv of regexVerifiers) {
          const concreteSrc = SMT.evalSmtString(rv.sourceExpr, r2.model);
          if (concreteSrc === null || !rv.checkMatch(concreteSrc)) {
            allMatch = false;
            break;
          }
        }
        if (allMatch) {
          nextFormula = relaxedFormula;
          step2 = r2;
        }
      }
    }
    if (!step2 || step2.status !== 'sat' || !step2.model) {
      return step2 || { status: 'unknown', model: null };
    }

    const merged = Object.create(null);
    for (const k of Object.keys(witness)) {
      if (!activeVirtualSyms.has(k)) merged[k] = witness[k];
    }
    for (const k of Object.keys(step2.model)) {
      if (!activeVirtualSyms.has(k)) merged[k] = step2.model[k];
    }

    witness = merged;
    solveFormula = nextFormula;
    resolvedAny = true;
  }

  return resolvedAny ? { status: 'sat', model: witness } : null;
}

// High-level engine witness solver: conjoins virtual source guards (split /
// regex capture invariants), solves with browser prefix invariants + slice(1)
// strengthening, and resolves any virtual decoder roots back to concrete
// input source witnesses. When `options.witness` is supplied, resolves virtual
// decoder roots for that already-solved witness directly.
async function _solveWitness(inst, formula, options) {
  const opts = (options && typeof options === 'object') ? options : {};
  const symbolTable = opts.symbolTable || null;
  const timeoutMs = opts.timeoutMs != null ? opts.timeoutMs : 5000;
  const signal = opts.signal || null;
  checkAborted(signal);
  if (opts.witness && typeof opts.witness === 'object') {
    if (!symbolTable) return { status: 'sat', model: opts.witness };
    const resolved = await _resolveVirtualDecoderRoots(inst, opts.witness, formula, symbolTable, timeoutMs, signal);
    return resolved || { status: 'sat', model: opts.witness };
  }
  if (!formula) return { status: 'sat', model: Object.create(null) };
  const virtualGuards = addVirtualSourceGuards(formula, symbolTable);
  const fullFormula = virtualGuards ? SMT.mkAnd(formula, virtualGuards) : formula;
  if (!fullFormula || fullFormula.incompatible) {
    return { status: 'incompatible', model: null };
  }
  let res = await inst.solveWithBrowserInvariants(fullFormula, symbolTable, timeoutMs, signal);
  checkAborted(signal);
  if (res && res.status === 'sat' && res.model && symbolTable) {
    const resolved = await _resolveVirtualDecoderRoots(inst, res.model, fullFormula, symbolTable, timeoutMs, signal);
    if (resolved) res = resolved;
  }
  return res;
}

function _resolveTimeoutAndOpts(timeoutMsOrOpts, optsArg) {
  if (timeoutMsOrOpts && typeof timeoutMsOrOpts === 'object') {
    return {
      timeoutMs: timeoutMsOrOpts.timeoutMs,
      opts: timeoutMsOrOpts,
    };
  }
  const opts = (optsArg && typeof optsArg === 'object') ? optsArg : null;
  const timeoutMs = timeoutMsOrOpts !== undefined
    ? timeoutMsOrOpts
    : (opts ? opts.timeoutMs : undefined);
  return { timeoutMs, opts };
}

// --- SmtSolver interface guard & instance-scoped factory ------------------

// Check whether `obj` conforms to the pluggable `SmtSolver` contract
// (`checkPathSat`, `getModelWithStatus`, `solveWitness`, `refuteTrace`,
// and optional lifecycle hooks `resetCache` / `release`).
function isSolverInterface(obj) {
  return !!(
    obj &&
    typeof obj === 'object' &&
    typeof obj.checkPathSat === 'function' &&
    typeof obj.getModelWithStatus === 'function' &&
    typeof obj.solveWitness === 'function' &&
    typeof obj.refuteTrace === 'function' &&
    (obj.resetCache === undefined || typeof obj.resetCache === 'function') &&
    (obj.release === undefined || typeof obj.release === 'function')
  );
}

// createZ3Solver(options?) — create an isolated, instance-scoped `SmtSolver`.
//
// Each instance owns its own:
//   * Z3 `Context` & persistent `Solver` handle (sharing the 33 MB WASM
//     runtime by default unless `options.initZ3` or `options.z3Provider` is
//     supplied)
//   * FIFO async mutex (`withSolverLock`) & `activeSolver` / `solverEpoch`
//   * declaration table (`declaredSorts`) & periodic recycle counter
//   * LRU satisfiability cache (`satCache`, bounded by `options.cacheLimit`)
//   * refutation / check telemetry (`getStats()`)
//
// Call `solver.release()` when done to free the Z3 Solver handle and remove
// the instance from the global watchdog-reset registry.
function createZ3Solver(options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError('createZ3Solver: options must be a plain object');
  }
  const cfg = options || {};
  if (cfg.initZ3 !== undefined && cfg.initZ3 !== null && typeof cfg.initZ3 !== 'function') {
    throw new TypeError('createZ3Solver: options.initZ3 must be a function');
  }
  if (cfg.contextName !== undefined && (typeof cfg.contextName !== 'string' || !cfg.contextName)) {
    throw new TypeError('createZ3Solver: options.contextName must be a non-empty string');
  }
  if (cfg.cacheLimit !== undefined && (typeof cfg.cacheLimit !== 'number' || !Number.isFinite(cfg.cacheLimit) || cfg.cacheLimit < 0)) {
    throw new TypeError('createZ3Solver: options.cacheLimit must be a non-negative finite number');
  }
  if (cfg.recycleUses !== undefined && (typeof cfg.recycleUses !== 'number' || !Number.isFinite(cfg.recycleUses) || cfg.recycleUses <= 0)) {
    throw new TypeError('createZ3Solver: options.recycleUses must be a positive finite number');
  }
  if (cfg.recycleDecls !== undefined && (typeof cfg.recycleDecls !== 'number' || !Number.isFinite(cfg.recycleDecls) || cfg.recycleDecls <= 0)) {
    throw new TypeError('createZ3Solver: options.recycleDecls must be a positive finite number');
  }
  const customInitZ3 = typeof cfg.initZ3 === 'function' ? cfg.initZ3 : null;
  const customProvider = cfg.z3Provider !== undefined ? cfg.z3Provider : null;
  const contextName = cfg.contextName || ('jsanalyze-' + (++_nextInstanceId));
  const cacheLimit = cfg.cacheLimit !== undefined ? Math.floor(cfg.cacheLimit) : SAT_CACHE_LIMIT;
  const recycleUses = cfg.recycleUses !== undefined ? Math.floor(cfg.recycleUses) : SHARED_SOLVER_RECYCLE_USES;
  const recycleDecls = cfg.recycleDecls !== undefined ? Math.floor(cfg.recycleDecls) : SHARED_SOLVER_RECYCLE_DECLS;

  let instanceZ3 = null;
  let instanceRuntimeEpoch = -1;
  let customInitPromise = null;
  let sharedSolver = null;
  let sharedSolverUses = 0;
  const declaredSorts = new Map();     // symName -> 'Int' | 'String' | 'Bool'
  const withSolverLock = _makeFifoLock();
  let activeSolver = null;             // solver currently executing inside withSolverLock
  let solverEpoch = 0;                 // incremented on every invalidation / reset
  const satCache = new Map();          // (declKey + '\n' + assertText) -> 'sat' | 'unsat'
  const stats = {
    checks: 0,
    cacheHits: 0,
    cacheMisses: 0,
    models: 0,
    refuteCalls: 0,
    refutedFlows: 0,
    keptFlows: 0,
    unknownFlows: 0,
  };

  function satCacheGet(key) {
    if (!satCache.has(key)) return undefined;
    const v = satCache.get(key);
    satCache.delete(key);
    satCache.set(key, v);
    return v;
  }

  function satCachePut(key, verdict) {
    if (cacheLimit <= 0) return;
    satCache.set(key, verdict);
    if (satCache.size > cacheLimit) {
      const oldest = satCache.keys().next().value;
      if (oldest !== undefined) satCache.delete(oldest);
    }
  }

  function invalidateSharedSolver() {
    solverEpoch++;
    const s = sharedSolver;
    sharedSolver = null;
    sharedSolverUses = 0;
    declaredSorts.clear();
    if (s) {
      if (s === activeSolver) {
        // Defer releasing an in-flight solver until its locked `finally` finishes.
        s._stale = true;
      } else if (typeof s.release === 'function') {
        s.release();
      }
    }
  }

  function resetRuntime() {
    instanceZ3 = null;
    instanceRuntimeEpoch = -1;
    customInitPromise = null;
    invalidateSharedSolver();
  }

  const instanceControl = { resetRuntime };
  _liveInstances.add(instanceControl);

  async function acquireZ3() {
    if (!_liveInstances.has(instanceControl)) {
      _liveInstances.add(instanceControl);
    }
    if (customProvider !== null) {
      if (instanceZ3) return instanceZ3;
      const provided = typeof customProvider === 'function'
        ? await customProvider()
        : customProvider;
      instanceZ3 = _normalizeZ3Handle(provided, contextName, null, false);
      return instanceZ3;
    }
    if (customInitZ3 !== null) {
      if (instanceZ3) return instanceZ3;
      if (!customInitPromise) {
        const p = Promise.resolve().then(() => customInitZ3());
        const wrapped = p.then(
          (res) => res,
          (err) => {
            if (customInitPromise === wrapped) customInitPromise = null;
            throw err;
          }
        );
        customInitPromise = wrapped;
      }
      const api = await customInitPromise;
      instanceZ3 = _normalizeZ3Handle(api, contextName, null, false);
      return instanceZ3;
    }
    const rt = await _initZ3Runtime();
    if (instanceZ3 && instanceRuntimeEpoch === rt.epoch) {
      return instanceZ3;
    }
    const handle = _normalizeZ3Handle(rt.api, contextName, rt.withLock, true);
    if (rt.epoch === _sharedRuntimeEpoch) {
      instanceZ3 = handle;
      instanceRuntimeEpoch = rt.epoch;
    }
    return handle;
  }

  // Emit declare-const lines for every sort in `formula.sorts`
  // that isn't already installed on this instance's shared solver.
  // Returns null if any sym has a conflicting prior sort (caller resets solver).
  function computePendingDecls(formula) {
    if (!formula || !formula.sorts) return '';
    let pending = '';
    for (const name in formula.sorts) {
      const sort = formula.sorts[name] || 'Int';
      const prev = declaredSorts.get(name);
      if (prev === sort) continue;
      if (prev && prev !== sort) return null;  // sort conflict: reset solver
      pending += '(declare-const ' + SMT._internals.quoteName(name) + ' ' + sort + ')\n';
    }
    return pending;
  }

  function recordDecls(formula) {
    if (!formula || !formula.sorts) return;
    for (const name in formula.sorts) {
      const sort = formula.sorts[name] || 'Int';
      declaredSorts.set(name, sort);
    }
  }

  function createSharedSolver(z3) {
    const s = new z3.Solver();
    if (typeof s.fromString === 'function') {
      s.fromString(JS_UNARY_STR_PREAMBLE);
    }
    return s;
  }

  function resetSharedSolver(z3) {
    const prev = sharedSolver;
    sharedSolver = createSharedSolver(z3);
    sharedSolverUses = 0;
    declaredSorts.clear();
    if (prev) {
      if (prev === activeSolver) {
        prev._stale = true;
      } else if (typeof prev.release === 'function') {
        prev.release();
      }
    }
  }

  // Install missing declarations and per-check timeout on this instance's
  // `sharedSolver`. Must be called inside `withSolverLock`.
  function prepareSharedSolver(z3, formula, effectiveTimeout, forceReset) {
    if (!sharedSolver || forceReset ||
        sharedSolverUses >= recycleUses ||
        declaredSorts.size >= recycleDecls) {
      resetSharedSolver(z3);
    }
    let pending = computePendingDecls(formula);
    if (pending === null) {
      resetSharedSolver(z3);
      pending = computePendingDecls(formula);
    }
    if (pending && typeof sharedSolver.fromString === 'function') {
      sharedSolver.fromString(pending);
      recordDecls(formula);
    }
    if (typeof sharedSolver.set === 'function') {
      sharedSolver.set('timeout', effectiveTimeout);
    }
    return sharedSolver;
  }

  async function checkPathSatRaw(formula, assertText, timeoutMs, signal) {
    checkAborted(signal);
    const asserted = formula.isBool ? formula.expr : SMT._internals.toBool(formula);
    const effectiveTimeout = (typeof timeoutMs === 'number' && timeoutMs > 0)
      ? Math.floor(timeoutMs)
      : 0;
    return withSolverLock(async () => {
      checkAborted(signal);
      const z3 = await acquireZ3();
      checkAborted(signal);
      const ctxRef = z3.Context;
      const isolated = Z3_ISOLATED_OP_RE.test(asserted);
      let solver = null;
      let pushed = false;
      let completed = false;
      let result;
      try {
        solver = prepareSharedSolver(z3, formula, effectiveTimeout, isolated);
        activeSolver = solver;
        if (!isolated && typeof solver.push === 'function') {
          solver.push();
          pushed = true;
        }
        solver.fromString(assertText);
        const runCheck = () => {
          if (z3.onSetTimeout) z3.onSetTimeout(effectiveTimeout);
          return solver.check();
        };
        result = z3.withRuntimeLock
          ? await z3.withRuntimeLock(runCheck)
          : await runCheck();
        if (sharedSolver === solver) sharedSolverUses++;
        completed = true;
      } finally {
        activeSolver = null;
        if (solver && solver._stale) {
          if (typeof solver.release === 'function') solver.release();
        } else if (!completed || isolated) {
          invalidateSharedSolver();
        } else if (pushed && solver && sharedSolver === solver && typeof solver.pop === 'function') {
          solver.pop();
        }
        void ctxRef;
      }

      if (result === 'unsat') return 'unsat';
      if (result === 'sat') return 'sat';
      return 'unknown';
    });
  }

  // Ask Z3 whether `formula` is satisfiable. Returns:
  //   'sat'     — a model exists; the path is feasible
  //   'unsat'   — no model; the path is statically dead
  //   'unknown' — timeout, sort conflict, or unhandled fragment
  async function checkPathSat(formula, timeoutMsOrOpts, optsArg) {
    const { timeoutMs, opts } = _resolveTimeoutAndOpts(timeoutMsOrOpts, optsArg);
    const signal = (opts && opts.signal) || null;
    checkAborted(signal);
    stats.checks++;
    if (!formula) return 'sat';                    // null = top, trivially SAT
    if (formula.incompatible || formula.witnessOnly) {
      return 'unknown';
    }

    const asserted = formula.isBool
      ? formula.expr
      : SMT._internals.toBool(formula);

    // Fully concrete boolean constants resolve without Z3.
    if (asserted === 'true') return 'sat';
    if (asserted === 'false') return 'unsat';

    const noCache = !!(opts && opts.noCache);
    const assertText = '(assert ' + asserted + ')\n';
    const cacheKey = _buildDeclSignature(formula) + '\n' + assertText;
    if (!noCache) {
      const hit = satCacheGet(cacheKey);
      if (hit !== undefined) {
        stats.cacheHits++;
        return hit;
      }
    }
    stats.cacheMisses++;

    const epoch = solverEpoch;
    // Formulas containing custom JS string/URL ops (`js.toLowerCase`, `js.trim`,
    // `js.urlProtocol`, `js.atob`, `js.decodeURIComponent`, `js.jsonStringifyInner`,
    // etc.) are lowered into a single sound over-approximating SMT formula with
    // universal range/WHATWG axioms and checked in ONE `check()` call (zero
    // `model()` allocations, 100% sound for UNSAT refutation).
    if (JS_CUSTOM_OP_RE.test(asserted)) {
      const lowered = _lowerCustomJsOpsForRefutation(asserted, formula.sorts || Object.create(null));
      const verdict = await checkPathSatRaw(lowered.formula, lowered.assertText, timeoutMs, signal);
      checkAborted(signal);
      if (!noCache && (verdict === 'sat' || verdict === 'unsat') && solverEpoch === epoch) {
        satCachePut(cacheKey, verdict);
      }
      return verdict;
    }

    const verdict = await checkPathSatRaw(formula, assertText, timeoutMs, signal);
    checkAborted(signal);
    if (!noCache && (verdict === 'sat' || verdict === 'unsat') && solverEpoch === epoch) {
      satCachePut(cacheKey, verdict);
    }
    return verdict;
  }

  async function getModelRaw(formula, timeoutMs, signal) {
    checkAborted(signal);
    if (!formula) return { status: 'sat', model: Object.create(null) };
    if (formula.incompatible) {
      return { status: 'incompatible', model: null };
    }
    const asserted = formula.isBool
      ? formula.expr
      : SMT._internals.toBool(formula);
    if (asserted === 'true') return { status: 'sat', model: Object.create(null) };
    if (asserted === 'false') return { status: 'unsat', model: null };
    if (JS_CUSTOM_OP_RE.test(asserted)) {
      return { status: 'unknown', model: null };
    }

    const assertText = '(assert ' + asserted + ')\n';
    const effectiveTimeout = (typeof timeoutMs === 'number' && timeoutMs > 0)
      ? Math.floor(timeoutMs)
      : 0;

    // Map Z3's encoded symbol names (both unpiped inner text and pipe-quoted)
    // back to the original keys in `formula.sorts`. Never key by bare `origName`
    // so symbols like `"a|"` (`|a~p|`) and `"a~p"` (`|a~tp|`) cannot collide.
    const encodedToOrig = Object.create(null);
    if (formula.sorts) {
      for (const origName in formula.sorts) {
        const q = SMT._internals.quoteName(origName);
        encodedToOrig[q.slice(1, -1)] = origName;
        encodedToOrig[q] = origName;
      }
    }

    return withSolverLock(async () => {
      checkAborted(signal);
      const z3 = await acquireZ3();
      checkAborted(signal);
      const ctxRef = z3.Context;
      const isolated = Z3_ISOLATED_OP_RE.test(asserted);
      let solver = null;
      let pushed = false;
      let completed = false;
      let status = 'unknown';
      let out = null;
      try {
        solver = prepareSharedSolver(z3, formula, effectiveTimeout, isolated);
        activeSolver = solver;
        if (!isolated && typeof solver.push === 'function') {
          solver.push();
          pushed = true;
        }
        solver.fromString(assertText);
        const runCheck = () => {
          if (z3.onSetTimeout) z3.onSetTimeout(effectiveTimeout);
          return solver.check();
        };
        const verdict = z3.withRuntimeLock
          ? await z3.withRuntimeLock(runCheck)
          : await runCheck();
        if (sharedSolver === solver) sharedSolverUses++;
        if (verdict === 'sat') {
          status = 'sat';
          const model = solver.model();
          try {
            out = Object.create(null);
            for (const decl of model) {
              const rawName = String(typeof decl.name === 'function' ? decl.name() : decl.name);
              const origName = Object.prototype.hasOwnProperty.call(encodedToOrig, rawName)
                ? encodedToOrig[rawName]
                : SMT._internals.unquoteName(rawName);
              if (!formula.sorts || !Object.prototype.hasOwnProperty.call(formula.sorts, origName)) continue;
              const ast = model.eval(decl.call(), true);
              out[origName] = astToJs(ast, formula.sorts[origName]);
            }
          } finally {
            if (model && typeof model.release === 'function') {
              model.release();
            }
          }
        } else if (verdict === 'unsat') {
          status = 'unsat';
        } else {
          status = 'unknown';
        }
        completed = true;
      } finally {
        activeSolver = null;
        if (solver && solver._stale) {
          if (typeof solver.release === 'function') solver.release();
        } else if (!completed || isolated) {
          invalidateSharedSolver();
        } else if (pushed && solver && sharedSolver === solver && typeof solver.pop === 'function') {
          solver.pop();
        }
        void ctxRef;
      }
      return { status, model: out };
    });
  }

  // Ask Z3 to produce a satisfying assignment for `formula`.
  // Returns:
  //   { status: 'sat',          model: { [symName]: primitive } }
  //   { status: 'unsat',        model: null }
  //   { status: 'unknown',      model: null }
  //   { status: 'incompatible', model: null }
  async function getModelWithStatus(formula, timeoutMsOrOpts, optsArg) {
    const { timeoutMs, opts } = _resolveTimeoutAndOpts(timeoutMsOrOpts, optsArg);
    const signal = (opts && opts.signal) || null;
    checkAborted(signal);
    stats.models++;
    if (!formula) return { status: 'sat', model: Object.create(null) };
    if (formula.incompatible) {
      return { status: 'incompatible', model: null };
    }

    const asserted = formula.isBool
      ? formula.expr
      : SMT._internals.toBool(formula);
    if (asserted === 'true') return { status: 'sat', model: Object.create(null) };
    if (asserted === 'false') return { status: 'unsat', model: null };
    if (JS_CUSTOM_OP_RE.test(asserted)) {
      return await _solveWithCustomJsOps(
        inst,
        { expr: asserted, sorts: formula.sorts || Object.create(null), isBool: true },
        timeoutMs, opts
      );
    }
    return await getModelRaw(formula, timeoutMs, signal);
  }

  async function getModel(formula, timeoutMsOrOpts, optsArg) {
    const res = await getModelWithStatus(formula, timeoutMsOrOpts, optsArg);
    return res.status === 'sat' ? res.model : null;
  }

  async function solveWithBrowserInvariants(candFormula, symbolTable, timeoutMs, signal) {
    return await _solveWithBrowserInvariants(inst, candFormula, symbolTable, timeoutMs, signal);
  }

  async function solveWitness(formula, options) {
    return await _solveWitness(inst, formula, options);
  }

  async function refuteTrace(trace, timeoutMsOrOpts, assumptionsArg) {
    return await _refuteTrace(inst, trace, timeoutMsOrOpts, assumptionsArg);
  }

  // Hard reset of this solver instance's SAT cache and persistent Solver handle.
  function resetCache() {
    satCache.clear();
    invalidateSharedSolver();
  }

  // Release this solver instance's Z3 handle (respecting in-flight `_activeSolver`
  // deferral), clear its cache, and unregister from the live-instance Set.
  function release() {
    _liveInstances.delete(instanceControl);
    satCache.clear();
    resetRuntime();
  }

  function getStats() {
    return {
      checks: stats.checks,
      cacheHits: stats.cacheHits,
      cacheMisses: stats.cacheMisses,
      cacheSize: satCache.size,
      cacheLimit,
      models: stats.models,
      refuteCalls: stats.refuteCalls,
      refutedFlows: stats.refutedFlows,
      keptFlows: stats.keptFlows,
      unknownFlows: stats.unknownFlows,
      solverEpoch,
    };
  }

  const inst = {
    stats,
    checkPathSat,
    getModelRaw,
    getModelWithStatus,
    solveWithBrowserInvariants,
  };

  const handle = Object.freeze({
    checkPathSat,
    getModel,
    getModelWithStatus,
    solveWithBrowserInvariants,
    solveWitness,
    refuteTrace,
    resetCache,
    release,
    getStats,
  });
  _solverInitMap.set(handle, acquireZ3);
  return handle;
}

// --- Lazy default solver instance & module exports -------------------------

const _solverInitMap = new WeakMap();
let _defaultSolver = null;
function getDefaultSolver() {
  if (!_defaultSolver) {
    _defaultSolver = createZ3Solver({ contextName: 'jsanalyze' });
  }
  return _defaultSolver;
}

function _initZ3() {
  return _solverInitMap.get(getDefaultSolver())();
}

function checkPathSat(formula, timeoutMs, opts) {
  return getDefaultSolver().checkPathSat(formula, timeoutMs, opts);
}

function getModel(formula, timeoutMs, opts) {
  return getDefaultSolver().getModel(formula, timeoutMs, opts);
}

function getModelWithStatus(formula, timeoutMs, opts) {
  return getDefaultSolver().getModelWithStatus(formula, timeoutMs, opts);
}

function solveWithBrowserInvariants(candFormula, symbolTable, timeoutMs, signal) {
  return getDefaultSolver().solveWithBrowserInvariants(candFormula, symbolTable, timeoutMs, signal);
}

function solveWitness(formula, options) {
  return getDefaultSolver().solveWitness(formula, options);
}

function refuteTrace(trace, timeoutMs, assumptions) {
  return getDefaultSolver().refuteTrace(trace, timeoutMs, assumptions);
}

// resetCache() — hard reset of the default solver instance's cache and
// shared Solver handle. Safe to call at any time.
function resetCache() {
  if (_defaultSolver) _defaultSolver.resetCache();
}

// resetZ3Instance() — tear down the cached Z3 WASM/runtime handle and reset
// every live `createZ3Solver` instance so a subsequent check re-initialises
// cleanly (used by the browser watchdog to recover instead of permanently
// locking out).
function resetZ3Instance() {
  _sharedRuntime = null;
  _sharedRuntimePromise = null;
  _sharedRuntimeEpoch++;
  for (const ctrl of _liveInstances) {
    ctrl.resetRuntime();
  }
}

module.exports = {
  createZ3Solver,
  isSolverInterface,
  setZ3Init,
  _initZ3,
  checkPathSat,
  getModel,
  getModelWithStatus,
  solveWithBrowserInvariants,
  solveWitness,
  refuteTrace,
  resetCache,
  resetZ3Instance,
  _internals: {
    astToJs,
    decodeZ3StringEscapes,
    buildUrlOpAxioms,
    _liveInstanceCount: () => _liveInstances.size,
  },
};
