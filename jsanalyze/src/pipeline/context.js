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
 * Create a mutable per-analyze budget tracker for `options.budget` (or the
 * default `DEFAULT_ANALYSIS_TIMEOUT_MS` safety net when omitted).
 * Returns `null` when explicitly disabled (`budget: null` / `budget: false` / `{}`).
 * @param {{ timeoutMs?: number, worklistSteps?: number, isDefault?: boolean } | null | undefined} budgetOpt
 * @returns {object | null}
 */
function createBudgetState(budgetOpt, profiler) {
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
    isDefault: !!budgetOpt.isDefault,
    steps: 0,
    exceeded: null,
    profiler: profiler || null,
  };
}

/**
 * Create a per-unit budget slice from a global budget when an analysis has
 * multiple independent walk units, preventing an early unit from starving
 * later units (e.g. a classic `<script>` bundle starving `<script type="module">`).
 * Returns `globalBudget` unchanged when `shareFraction >= 1`, or `null` if the
 * global budget is already exhausted.
 * @param {object | null | undefined} globalBudget
 * @param {number} shareFraction
 * @returns {object | null}
 */
function createUnitBudgetSlice(globalBudget, shareFraction) {
  if (!globalBudget || !(shareFraction > 0 && shareFraction < 1)) return globalBudget || null;
  const now = Date.now();
  let unitTimeoutMs = null;
  let unitDeadlineMs = null;
  if (globalBudget.deadlineMs != null) {
    const remMs = globalBudget.deadlineMs - now;
    if (remMs <= 0) {
      checkBudget(globalBudget, null, null, false);
      return null;
    }
    unitTimeoutMs = Math.max(1, Math.floor(remMs * shareFraction));
    unitDeadlineMs = now + unitTimeoutMs;
  }
  let unitStepLimit = null;
  if (globalBudget.stepLimit != null) {
    const remSteps = globalBudget.stepLimit - globalBudget.steps;
    if (remSteps <= 0) {
      checkBudget(globalBudget, null, null, false);
      return null;
    }
    unitStepLimit = Math.max(1, Math.floor(remSteps * shareFraction));
  }
  return {
    startedAt: now,
    timeoutMs: unitTimeoutMs,
    deadlineMs: unitDeadlineMs,
    stepLimit: unitStepLimit,
    isDefault: globalBudget.isDefault,
    steps: 0,
    exceeded: null,
    profiler: globalBudget.profiler,
  };
}

function captureTimeoutStack(budget, now) {
  const prof = budget && budget.profiler;
  if (!prof || prof.timeoutStack || !Array.isArray(prof.timeStack)) return;
  const clip = (s) => {
    const str = String(s == null ? '' : s);
    return str.length > 160 ? str.slice(0, 160) + '…' : str;
  };
  prof.timeoutStack = Object.freeze(prof.timeStack.map((f) => Object.freeze({
    fnId: f.st.fnId,
    fnName: f.st.name,
    blockId: f.lastBlockId != null ? f.lastBlockId : null,
    elapsedMs: now - f.startedAt,
    recPass: f.recPass != null ? f.recPass : null,
    argsFp: f.recFp ? clip(f.recFp) : null,
  })));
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
    const now = Date.now();
    budget.exceeded = Object.freeze({
      kind: 'worklist-steps',
      limit: budget.stepLimit,
      observed: budget.steps,
      fnId: (fn && fn.id) || null,
      fnName: (fn && fn.name) || '<anonymous>',
      blockId: blockId != null ? blockId : null,
      loc: Object.freeze(budgetLocForFn(fn)),
    });
    captureTimeoutStack(budget, now);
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
      captureTimeoutStack(budget, now);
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
    summaryMisses: 0,
    hitKinds: new Map(),
    widenings: 0,
    maxVariantsAtBlock: 0,
    maxDisjunctWidth: 0,
    maxDisjunctSample: null,
    maxCallDepth: 0,
    byFn: new Map(),
    timeStack: [],
    callEdges: new Map(),
    opaqueCallMeta: new Map(),
    opaqueOrigins: new Map(),
    precisionEvents: new Map(),
    computedWriteEvents: new Map(),
    missReasons: new Map(),
    storeSkips: new Map(),
    recFixpoints: [],
    recNonCutoffReasons: new Map(),
    timeoutStack: null,
  };
}

function snapshotProfilerStack(profiler, maxFrames) {
  if (!profiler || !Array.isArray(profiler.timeStack) || profiler.timeStack.length === 0) {
    return Object.freeze([]);
  }
  const lim = typeof maxFrames === 'number' && maxFrames > 0 ? maxFrames : 10;
  const slice = profiler.timeStack.slice(-lim);
  const out = new Array(slice.length);
  for (let i = 0; i < slice.length; i++) {
    const f = slice[i];
    out[i] = Object.freeze({
      fnId: f.st ? f.st.fnId : null,
      name: f.st ? f.st.name : null,
      blockId: f.lastBlockId != null ? f.lastBlockId : null,
    });
  }
  return Object.freeze(out);
}

function summarizeProfileValue(v, maxVariants) {
  if (!v) return 'null';
  if (typeof v === 'string') return v;
  const k = v.kind;
  if (k === 'bottom') return 'bot';
  if (k === 'top') return 'top';
  if (k === 'concrete') {
    if (typeof v.value === 'string') return 'c:' + JSON.stringify(v.value.length > 24 ? v.value.slice(0, 24) + '...' : v.value);
    if (v.value === undefined) return 'c:undefined';
    if (v.value === null) return 'c:null';
    return 'c:' + String(v.value);
  }
  if (k === 'interval') return 'Int[' + v.lo + ',' + v.hi + ']';
  if (k === 'strPattern') return 'Pat(' + (v.prefix || '') + '*' + (v.suffix || '') + ')';
  if (k === 'oneOf') {
    const n = Array.isArray(v.values) ? v.values.length : 0;
    const head = n > 0 ? v.values.slice(0, 4).map(x => typeof x === 'string' ? JSON.stringify(x) : String(x)).join(',') : '';
    return 'OneOf(' + n + ')[' + head + (n > 4 ? ',...' : '') + ']';
  }
  if (k === 'object') return 'Obj(' + (v.objId || v.typeName || '?') + ')';
  if (k === 'closure') return 'Clos(' + (v.functionId || v.fnId || '?') + ')';
  if (k === 'boundMethod') return 'BM(' + (v.ownerType || '?') + '.' + (v.methodName || '?') + ')';
  if (k === 'keyList') return 'KL(' + (v.objId || '?') + ')';
  if (k === 'opaque') {
    const tnStr = (v.typeNames && v.typeNames.size > 1)
      ? ('TN[' + Array.from(v.typeNames).sort().join(',') + ']')
      : (v.typeName || '?');
    const flags = (v.jsonDecoded ? ':JD' : (v.jsonOrProto ? ':JP' : '')) +
      (v.objectOrNull ? ':ON' : '') + (v.notArray ? ':NA' : '') +
      (v.domCell ? ':DOM(' + v.domCell + ')' : '') +
      (v.strPattern ? ':SP' : '') +
      (v.labels && v.labels.size > 0 ? ':T' : '') +
      (v.sanitizedFor && v.sanitizedFor.size > 0 ? ':SAN(' + v.sanitizedFor.size + ')' : '');
    return 'O:' + tnStr + flags;
  }
  if (k === 'disjunct' && Array.isArray(v.variants)) {
    const lim = typeof maxVariants === 'number' && maxVariants > 0 ? maxVariants : 6;
    const head = v.variants.slice(0, lim).map(x => summarizeProfileValue(x, 6)).join('|');
    return 'Disj(' + v.variants.length + ')[' + head + (v.variants.length > lim ? '|...' : '') + ']';
  }
  return String(k || '?');
}

function profilerRecordOpaqueCall(profiler, loc, op, calleeVal, thisArgVal, argVals) {
  if (!profiler || !loc) return;
  const locKey = (loc.file || '<unknown>') + ':' + (loc.line || 0) + ':' + (loc.col || 0) + ':' + (loc.pos || 0);
  const slot = op === 'GET_GLOBAL' ? 'global' : 'call';
  const k = locKey + '|' + slot;
  if (!profiler.opaqueCallMeta.has(k)) {
    const stack = profiler.timeStack.length > 0
      ? Object.freeze(profiler.timeStack.slice(-8).map(f => f.st.name))
      : Object.freeze([]);
    const callStack = snapshotProfilerStack(profiler, 10);
    const argsSummary = Array.isArray(argVals)
      ? Object.freeze(argVals.slice(0, 6).map(a => summarizeProfileValue(a, 8)))
      : null;
    profiler.opaqueCallMeta.set(k, {
      op: op || null,
      step: profiler.totalSteps,
      callee: calleeVal !== undefined ? summarizeProfileValue(calleeVal, 8) : null,
      thisArg: thisArgVal !== undefined ? summarizeProfileValue(thisArgVal, 8) : null,
      args: argsSummary,
      stack,
      callStack,
    });
  }
}

function profilerRecordOpaqueOrigin(profiler, loc, fn, blockId, op, resultVal, inputSummaries) {
  if (!profiler || !loc) return;
  const file = loc.file || '<unknown>';
  const line = loc.line || 0;
  const col = loc.col || 0;
  const pos = loc.pos || 0;
  const key = file + ':' + pos + ':' + (op || '?');
  const existing = profiler.opaqueOrigins.get(key);
  if (existing) {
    existing.count++;
    return;
  }
  profiler.opaqueOrigins.set(key, {
    file,
    line,
    col,
    pos,
    op: op || null,
    step: profiler.totalSteps,
    fnId: (fn && fn.id) || null,
    fnName: (fn && fn.name) || null,
    blockId: blockId != null ? blockId : null,
    result: summarizeProfileValue(resultVal, 10),
    inputs: Array.isArray(inputSummaries) ? Object.freeze(inputSummaries.slice(0, 6)) : Object.freeze([]),
    callStack: snapshotProfilerStack(profiler, 10),
    count: 1,
  });
}

function profilerRecordPrecisionEvent(profiler, flag, loc, targetVal, keyVal, detail) {
  if (!profiler || !flag || profiler.precisionEvents.has(flag)) return;
  const topFrame = profiler.timeStack.length > 0
    ? profiler.timeStack[profiler.timeStack.length - 1]
    : null;
  profiler.precisionEvents.set(flag, Object.freeze({
    flag,
    step: profiler.totalSteps,
    fnId: topFrame && topFrame.st ? topFrame.st.fnId : null,
    fnName: topFrame && topFrame.st ? topFrame.st.name : null,
    file: (loc && loc.file) || '<unknown>',
    line: (loc && loc.line) || 0,
    col: (loc && loc.col) || 0,
    pos: (loc && loc.pos) || 0,
    target: targetVal !== undefined ? summarizeProfileValue(targetVal, 8) : null,
    key: keyVal !== undefined ? summarizeProfileValue(keyVal, 8) : null,
    detail: detail == null ? null : (typeof detail === 'string' ? detail : summarizeProfileValue(detail, 12)),
    callStack: snapshotProfilerStack(profiler, 10),
  }));
}

function profilerRecordComputedWrite(profiler, kind, cellId, keyVal, val, loc) {
  if (!profiler || !cellId) return;
  const tainted = !!(val && val.labels && val.labels.size > 0);
  const disjunctWidth = (val && val.kind === 'disjunct' && Array.isArray(val.variants))
    ? val.variants.length
    : (val ? 1 : 0);
  const wildcardKey = !keyVal ||
    (keyVal.kind === 'opaque' && !keyVal.strPattern && !keyVal.singletonKeyId && !keyVal.keyDerive);
  if (kind !== 'untrackedWrite' && !tainted && disjunctWidth < 4 && !wildcardKey) return;
  const file = (loc && loc.file) || '<unknown>';
  const line = (loc && loc.line) || 0;
  const col = (loc && loc.col) || 0;
  const pos = (loc && loc.pos) || 0;
  const mapKey = kind + '|' + cellId + '|' + file + ':' + pos;
  const existing = profiler.computedWriteEvents.get(mapKey);
  if (existing) {
    existing.count++;
    if (tainted) existing.tainted = true;
    if (disjunctWidth > existing.maxDisjunctWidth) {
      existing.maxDisjunctWidth = disjunctWidth;
      existing.val = summarizeProfileValue(val, 8);
    }
    if (wildcardKey) existing.wildcardKey = true;
    return;
  }
  const topFrame = profiler.timeStack.length > 0
    ? profiler.timeStack[profiler.timeStack.length - 1]
    : null;
  profiler.computedWriteEvents.set(mapKey, {
    kind,
    cellId,
    step: profiler.totalSteps,
    fnId: topFrame && topFrame.st ? topFrame.st.fnId : null,
    fnName: topFrame && topFrame.st ? topFrame.st.name : null,
    file,
    line,
    col,
    pos,
    key: summarizeProfileValue(keyVal, 8),
    val: summarizeProfileValue(val, 8),
    tainted,
    wildcardKey,
    maxDisjunctWidth: disjunctWidth,
    callStack: snapshotProfilerStack(profiler, 10),
    count: 1,
  });
}

function normalizeOpName(op) {
  return typeof op === 'string' ? op.replace(/_/g, '').toLowerCase() : '';
}

function createProbeCollector(probeSpecs) {
  if (!Array.isArray(probeSpecs) || probeSpecs.length === 0) return null;
  const matchers = new Array(probeSpecs.length);
  for (let i = 0; i < probeSpecs.length; i++) {
    const spec = probeSpecs[i];
    matchers[i] = {
      probeIndex: i,
      file: spec.file != null ? spec.file : null,
      pos: spec.pos != null ? spec.pos : null,
      line: spec.line != null ? spec.line : null,
      fnName: spec.fnName != null ? spec.fnName : null,
      fnId: spec.fnId != null ? spec.fnId : null,
      opNorm: spec.op != null ? normalizeOpName(spec.op) : null,
      maxSamples: spec.maxSamples != null ? spec.maxSamples : 32,
      samples: 0,
    };
  }
  return {
    matchers,
    records: [],
    stepSeq: 0,
  };
}

function matchProbes(collector, loc, fn, op) {
  if (!collector) return null;
  let hits = null;
  const ms = collector.matchers;
  const opNorm = op != null ? normalizeOpName(op) : '';
  for (let i = 0; i < ms.length; i++) {
    const m = ms[i];
    if (m.samples >= m.maxSamples) continue;
    if (m.file !== null && (!loc || loc.file !== m.file)) continue;
    if (m.pos !== null && (!loc || loc.pos !== m.pos)) continue;
    if (m.line !== null && (!loc || loc.line !== m.line)) continue;
    if (m.fnId !== null && (!fn || fn.id !== m.fnId)) continue;
    if (m.fnName !== null && (!fn || fn.name !== m.fnName)) continue;
    if (m.opNorm !== null && opNorm !== m.opNorm) continue;
    if (!hits) hits = [];
    hits.push(m);
  }
  return hits;
}

function probeCallStack(ctx) {
  if (ctx && ctx.profiler) return snapshotProfilerStack(ctx.profiler, 10);
  const fns = ctx && ctx.walk && Array.isArray(ctx.walk.fnStack) ? ctx.walk.fnStack : null;
  if (!fns || fns.length === 0) return Object.freeze([]);
  const slice = fns.slice(-10);
  const out = new Array(slice.length);
  for (let i = 0; i < slice.length; i++) {
    const f = slice[i];
    out[i] = Object.freeze({
      fnId: (f && f.id) || (typeof f === 'string' ? f : null),
      name: (f && f.name) || null,
      blockId: null,
    });
  }
  return Object.freeze(out);
}

function recordProbeObservation(collector, hits, ctx, loc, fn, blockId, entry) {
  if (!collector || !hits || hits.length === 0) return;
  const step = ctx && ctx.profiler ? ctx.profiler.totalSteps : ++collector.stepSeq;
  const callStack = probeCallStack(ctx);
  const baseLoc = loc
    ? { file: loc.file || '<unknown>', line: loc.line || 0, col: loc.col || 0, pos: loc.pos || 0 }
    : { file: '<unknown>', line: 0, col: 0, pos: 0 };
  for (let i = 0; i < hits.length; i++) {
    const m = hits[i];
    if (m.samples >= m.maxSamples) continue;
    m.samples++;
    collector.records.push(Object.assign({
      probeIndex: m.probeIndex,
      step,
      location: baseLoc,
      fnId: (fn && fn.id) || null,
      fnName: (fn && fn.name) || null,
      blockId: blockId != null ? blockId : null,
      callStack,
    }, entry));
  }
}

function finalizeProbes(collector, remapLocation, inlineOrigin) {
  if (!collector) return null;
  const out = new Array(collector.records.length);
  for (let i = 0; i < collector.records.length; i++) {
    const r = collector.records[i];
    const remapped = (inlineOrigin && r.location && inlineOrigin[r.location.file])
      ? remapLocation(r.location, inlineOrigin)
      : r.location;
    out[i] = Object.freeze(Object.assign({}, r, {
      location: Object.freeze(remapped),
    }));
  }
  return Object.freeze(out);
}

function fnStatKey(fn) {
  const id = (fn && fn.id) ? fn.id : '<unknown>';
  const loc = (fn && (fn.location || fn.loc)) || null;
  const file = (loc && loc.file) || '<unknown>';
  return file !== '<unknown>' ? (file + ':' + id) : id;
}

function getOrCreateFnStat(profiler, fn) {
  const key = fnStatKey(fn);
  let st = profiler.byFn.get(key);
  if (!st) {
    const loc = (fn && (fn.location || fn.loc)) || null;
    st = {
      fnId: (fn && fn.id) ? fn.id : '<unknown>',
      name: (fn && fn.name) || '<anonymous>',
      file: (loc && loc.file) || '<unknown>',
      line: (loc && loc.line) || 0,
      steps: 0,
      calls: 0,
      summaryHits: 0,
      summaryMisses: 0,
      hitKinds: new Map(),
      missReasons: new Map(),
      storeSkips: new Map(),
      recNonCutoffReasons: new Map(),
      callers: new Map(),
      lastStoredKeys: null,
      sampleMissDiff: null,
      sampleHeapCellDiff: null,
      samplePassMetaDiff: null,
      sampleDynIdxBypass: null,
      sampleGuardDiff: null,
      widenings: 0,
      maxVariants: 0,
      maxVariantsBlockId: null,
      maxExitVariants: 0,
      maxDepth: 0,
      selfMs: 0,
      inclMs: 0,
      activeCount: 0,
      blocks: new Map(),
    };
    profiler.byFn.set(key, st);
  }
  return st;
}

function getOrCreateCallEdge(profiler, parentSt, childSt) {
  const pk = parentSt.file !== '<unknown>' ? (parentSt.file + ':' + parentSt.fnId) : parentSt.fnId;
  const ck = childSt.file !== '<unknown>' ? (childSt.file + ':' + childSt.fnId) : childSt.fnId;
  const key = pk + '->' + ck;
  let edge = profiler.callEdges.get(key);
  if (!edge) {
    edge = {
      callerId: parentSt.fnId,
      callerName: parentSt.name,
      calleeId: childSt.fnId,
      calleeName: childSt.name,
      calls: 0,
      summaryHits: 0,
      totalMs: 0,
    };
    profiler.callEdges.set(key, edge);
  }
  return edge;
}

function getOrCreateBlockStat(fnStat, blockId) {
  let bs = fnStat.blocks.get(blockId);
  if (!bs) {
    bs = {
      blockId,
      steps: 0,
      maxVariants: 0,
      maxDisjunctWidth: 0,
      widenings: 0,
      mergeRejections: new Map(),
    };
    fnStat.blocks.set(blockId, bs);
  }
  return bs;
}

function profilerEnterFn(profiler, fn, depth, initialState, isResume) {
  if (!isResume) profiler.totalCalls++;
  if (depth > profiler.maxCallDepth) profiler.maxCallDepth = depth;
  const st = getOrCreateFnStat(profiler, fn);
  if (!isResume) st.calls++;
  st.activeCount++;
  if (depth > st.maxDepth) st.maxDepth = depth;
  let edge = null;
  if (profiler.timeStack.length > 0) {
    const parentSt = profiler.timeStack[profiler.timeStack.length - 1].st;
    edge = getOrCreateCallEdge(profiler, parentSt, st);
    if (!isResume) {
      edge.calls++;
      const ck = parentSt.fnId + ':' + parentSt.name;
      st.callers.set(ck, (st.callers.get(ck) || 0) + 1);
    }
  }
  let recPass = null;
  let recFp = null;
  const cs = initialState && initialState.callStack;
  if (cs && cs.length > 0) {
    const topCs = cs[cs.length - 1];
    if (topCs && topCs.funcId === st.fnId) {
      recPass = topCs.recFixpoint ? topCs.recFixpoint.pass : null;
      recFp = topCs.recFp || topCs.argsFp || null;
    }
  }
  const now = Date.now();
  profiler.timeStack.push({ st, edge, startedAt: now, childMs: 0, lastBlockId: null, recPass, recFp });
  return st;
}

function profilerLeaveFn(profiler, exitVariantCount) {
  const frame = profiler.timeStack.pop();
  if (!frame) return;
  const elapsed = Date.now() - frame.startedAt;
  const selfDelta = elapsed > frame.childMs ? elapsed - frame.childMs : 0;
  frame.st.selfMs += selfDelta;
  if (frame.edge) frame.edge.totalMs += elapsed;
  if (frame.st.activeCount > 0) frame.st.activeCount--;
  if (frame.st.activeCount === 0) frame.st.inclMs += elapsed;
  if (typeof exitVariantCount === 'number' && exitVariantCount > frame.st.maxExitVariants) {
    frame.st.maxExitVariants = exitVariantCount;
  }
  if (profiler.timeStack.length > 0) {
    profiler.timeStack[profiler.timeStack.length - 1].childMs += elapsed;
  }
}

function profilerRecordSummaryHit(profiler, fn, hitKind) {
  profiler.summaryHits++;
  const st = getOrCreateFnStat(profiler, fn);
  st.summaryHits++;
  if (hitKind) {
    st.hitKinds.set(hitKind, (st.hitKinds.get(hitKind) || 0) + 1);
    profiler.hitKinds.set(hitKind, (profiler.hitKinds.get(hitKind) || 0) + 1);
  }
  if (profiler.timeStack.length > 0) {
    const parentSt = profiler.timeStack[profiler.timeStack.length - 1].st;
    const edge = getOrCreateCallEdge(profiler, parentSt, st);
    edge.summaryHits++;
  }
}

function profilerRecordSummaryStore(profiler, fn, keyParts) {
  if (!profiler || !keyParts) return;
  const st = getOrCreateFnStat(profiler, fn);
  st.lastStoredKeys = keyParts;
}

function describeCellDiffForProfile(cellId, curCell, cachedCell, fieldNames) {
  if (curCell === cachedCell) return null;
  if (!curCell || !cachedCell) {
    return Object.freeze({
      cellId,
      diff: !curCell ? 'cur:absent vs cached:present' : 'cur:present vs cached:absent',
    });
  }
  if (curCell.kind !== cachedCell.kind) {
    return Object.freeze({ cellId, diff: 'kind:' + cachedCell.kind + '->' + curCell.kind });
  }
  const hasOwn = Object.prototype.hasOwnProperty;
  const cf = curCell.fields || null;
  const pf = cachedCell.fields || null;
  if (Array.isArray(fieldNames) && fieldNames.length > 0) {
    for (let i = 0; i < fieldNames.length; i++) {
      const k = fieldNames[i];
      const a = cf && hasOwn.call(cf, k) ? cf[k] : undefined;
      const b = pf && hasOwn.call(pf, k) ? pf[k] : undefined;
      if (a !== b) {
        const sa = summarizeProfileValue(a);
        const sb = summarizeProfileValue(b);
        if (sa !== sb) {
          return Object.freeze({ cellId, diff: 'field:' + k + ' cached=' + sb + ' cur=' + sa });
        }
        return Object.freeze({ cellId, diff: 'field:' + k + ' meta/formula diff (' + sa + ')' });
      }
    }
    return Object.freeze({ cellId, diff: 'fields:' + fieldNames.slice(0, 4).join(',') + ' equiv-diff' });
  }
  if (cf || pf) {
    const keys = new Set();
    if (cf) for (const k in cf) keys.add(k);
    if (pf) for (const k in pf) keys.add(k);
    let firstMetaDiff = null;
    for (const k of keys) {
      const a = cf && hasOwn.call(cf, k) ? cf[k] : undefined;
      const b = pf && hasOwn.call(pf, k) ? pf[k] : undefined;
      if (a !== b) {
        const sa = summarizeProfileValue(a);
        const sb = summarizeProfileValue(b);
        if (sa !== sb) {
          return Object.freeze({ cellId, diff: 'field:' + k + ' cached=' + sb + ' cur=' + sa });
        }
        if (!firstMetaDiff) firstMetaDiff = 'field:' + k + ' meta/formula diff (' + sa + ')';
      }
    }
    if (firstMetaDiff) return Object.freeze({ cellId, diff: firstMetaDiff });
  }
  if (!!curCell.nullProto !== !!cachedCell.nullProto) {
    return Object.freeze({ cellId, diff: 'nullProto:' + !!cachedCell.nullProto + '->' + !!curCell.nullProto });
  }
  if (!!curCell.isSummary !== !!cachedCell.isSummary) {
    return Object.freeze({ cellId, diff: 'isSummary:' + !!cachedCell.isSummary + '->' + !!curCell.isSummary });
  }
  const cm = curCell.meta || null;
  const pm = cachedCell.meta || null;
  if (cm !== pm) {
    const mKeys = new Set();
    if (cm) for (const k in cm) mKeys.add(k);
    if (pm) for (const k in pm) mKeys.add(k);
    for (const k of mKeys) {
      const a = cm && hasOwn.call(cm, k) ? cm[k] : undefined;
      const b = pm && hasOwn.call(pm, k) ? pm[k] : undefined;
      if (a !== b) {
        return Object.freeze({ cellId, diff: 'meta:' + k + ' cached=' + summarizeProfileValue(b) + ' cur=' + summarizeProfileValue(a) });
      }
    }
  }
  const cma = curCell.maybeAbsentFields;
  const pma = cachedCell.maybeAbsentFields;
  if (cma !== pma) {
    const cs = cma ? cma.size : 0;
    const ps = pma ? pma.size : 0;
    if (cs !== ps) return Object.freeze({ cellId, diff: 'maybeAbsent:' + ps + '->' + cs });
  }
  return Object.freeze({ cellId, diff: 'cell-meta/proto/formula-diff' });
}

function profilerNeedsMissDetail(profiler, fn, kind) {
  if (!profiler || !fn) return false;
  const st = profiler.byFn.get(fnStatKey(fn));
  if (!st) return true;
  if (kind === 'heapCellDiff') return !st.sampleHeapCellDiff;
  if (kind === 'passMetaDiff') return !st.samplePassMetaDiff;
  if (kind === 'dynIdxBypass') return !st.sampleDynIdxBypass;
  if (kind === 'guard') return !st.sampleGuardDiff;
  return false;
}

function profilerRecordSummaryMiss(profiler, fn, reason, curKeyParts, detail) {
  profiler.summaryMisses++;
  const st = getOrCreateFnStat(profiler, fn);
  st.summaryMisses++;
  let effReason = reason;
  if (effReason === 'argsOrPathMiss' && curKeyParts && st.lastStoredKeys) {
    const prev = st.lastStoredKeys;
    const clip = (s) => {
      const str = String(s == null ? '' : s);
      return str.length > 160 ? str.slice(0, 160) + '…' : str;
    };
    if (curKeyParts.argsFp !== prev.argsFp) {
      effReason = 'argsDiff';
      if (!st.sampleMissDiff) {
        st.sampleMissDiff = Object.freeze({ field: 'args', prev: clip(prev.argsFp), cur: clip(curKeyParts.argsFp) });
      }
    } else if (curKeyParts.epochKey !== prev.epochKey) {
      effReason = 'epochDiff';
      if (!st.sampleMissDiff) {
        st.sampleMissDiff = Object.freeze({ field: 'epoch', prev: clip(prev.epochKey), cur: clip(curKeyParts.epochKey) });
      }
    } else if (curKeyParts.pathKey !== prev.pathKey) {
      effReason = 'pathDiff';
      if (!st.sampleMissDiff) {
        st.sampleMissDiff = Object.freeze({ field: 'path', prev: clip(prev.pathKey), cur: clip(curKeyParts.pathKey) });
      }
    } else if (curKeyParts.siteId !== prev.siteId) {
      effReason = 'siteDiff';
      if (!st.sampleMissDiff) {
        st.sampleMissDiff = Object.freeze({ field: 'site', prev: clip(prev.siteId), cur: clip(curKeyParts.siteId) });
      }
    } else if (curKeyParts.forInKey !== prev.forInKey) {
      effReason = 'forInKeyDiff';
      if (!st.sampleMissDiff) {
        st.sampleMissDiff = Object.freeze({ field: 'forInKey', prev: clip(prev.forInKey), cur: clip(curKeyParts.forInKey) });
      }
    } else if (prev.inPassCache) {
      effReason = 'passCacheCleared';
    } else if (curKeyParts.heapTag !== prev.heapTag) {
      effReason = 'heapTagDiff';
    } else {
      effReason = 'keyMissOther';
    }
  }
  if (detail) {
    if ((effReason === 'heapCellDiff' || effReason === 'structCellDiff') && !st.sampleHeapCellDiff) {
      st.sampleHeapCellDiff = typeof detail === 'object' ? detail : Object.freeze({ cellId: null, diff: String(detail) });
    } else if (effReason === 'passMetaDiff' && !st.samplePassMetaDiff) {
      st.samplePassMetaDiff = String(detail);
    } else if (effReason === 'dynIdxBypass' && !st.sampleDynIdxBypass) {
      st.sampleDynIdxBypass = String(detail);
    } else if ((effReason === 'mutCountDiff' || effReason === 'deadGcDiff' || effReason === 'stackAllocDiff' ||
        effReason === 'structFixedOid' || effReason === 'structOtherAlias' || effReason === 'structMutJsonEsc') && !st.sampleGuardDiff) {
      st.sampleGuardDiff = String(detail);
    }
  }
  if (effReason) {
    st.missReasons.set(effReason, (st.missReasons.get(effReason) || 0) + 1);
    profiler.missReasons.set(effReason, (profiler.missReasons.get(effReason) || 0) + 1);
  }
}

function profilerRecordRecNonCutoff(profiler, fn, reason) {
  if (!profiler || !reason) return;
  const st = getOrCreateFnStat(profiler, fn);
  st.recNonCutoffReasons.set(reason, (st.recNonCutoffReasons.get(reason) || 0) + 1);
  profiler.recNonCutoffReasons.set(reason, (profiler.recNonCutoffReasons.get(reason) || 0) + 1);
}

function profilerRecordSummaryStoreSkip(profiler, fn, reason) {
  if (!profiler || !reason) return;
  const st = getOrCreateFnStat(profiler, fn);
  st.storeSkips.set(reason, (st.storeSkips.get(reason) || 0) + 1);
  profiler.storeSkips.set(reason, (profiler.storeSkips.get(reason) || 0) + 1);
}

function profilerRecordRecFixpoint(profiler, fn, pass, converged, reason) {
  if (!profiler) return;
  const ts = profiler.timeStack;
  const caller = ts.length > 0 ? (ts[ts.length - 1].st.fnId + ':' + ts[ts.length - 1].st.name) : null;
  profiler.recFixpoints.push(Object.freeze({
    fnId: (fn && fn.id) || '<unknown>',
    fnName: (fn && fn.name) || '<anonymous>',
    caller,
    pass,
    converged: !!converged,
    reason: reason || null,
  }));
}

function profilerRecordStep(profiler, fn, blockId) {
  profiler.totalSteps++;
  if (blockId != null && profiler.timeStack.length > 0) {
    profiler.timeStack[profiler.timeStack.length - 1].lastBlockId = blockId;
  }
  const st = fn ? profiler.byFn.get(fnStatKey(fn)) : null;
  if (!st) return;
  st.steps++;
  if (blockId != null) {
    const bs = getOrCreateBlockStat(st, blockId);
    bs.steps++;
  }
}

function profilerRecordBlock(profiler, fn, blockId, liveVariantCount, isWidening, mergeDiag, disjunctWidth, disjunctReg, disjunctVal) {
  const st = fn ? profiler.byFn.get(fnStatKey(fn)) : null;
  const dw = typeof disjunctWidth === 'number' ? disjunctWidth : 0;
  if (isWidening) {
    profiler.widenings++;
    if (st) st.widenings++;
  }
  if (liveVariantCount > profiler.maxVariantsAtBlock) {
    profiler.maxVariantsAtBlock = liveVariantCount;
  }
  if (dw > profiler.maxDisjunctWidth) {
    profiler.maxDisjunctWidth = dw;
    if (disjunctVal && disjunctVal.kind === 'disjunct' && Array.isArray(disjunctVal.variants)) {
      profiler.maxDisjunctSample = Object.freeze({
        fnId: st ? st.fnId : ((fn && fn.id) || '<unknown>'),
        fnName: st ? st.name : ((fn && fn.name) || '<anonymous>'),
        blockId,
        reg: disjunctReg || null,
        width: dw,
        sample: Object.freeze(disjunctVal.variants.slice(0, 16).map(v => summarizeProfileValue(v))),
      });
    }
  }
  if (!st) return;
  if (liveVariantCount > st.maxVariants) {
    st.maxVariants = liveVariantCount;
    st.maxVariantsBlockId = blockId;
  }
  const hasRej = !!(mergeDiag && mergeDiag.reason);
  if (liveVariantCount > 1 || isWidening || hasRej || dw > 2) {
    const bs = getOrCreateBlockStat(st, blockId);
    if (liveVariantCount > bs.maxVariants) bs.maxVariants = liveVariantCount;
    if (dw > bs.maxDisjunctWidth) bs.maxDisjunctWidth = dw;
    if (isWidening) bs.widenings++;
    if (hasRej) {
      let entry = bs.mergeRejections.get(mergeDiag.reason);
      if (!entry) {
        entry = {
          count: 0,
          sampleKey: mergeDiag.key || null,
          samplePair: mergeDiag.samplePair || null,
        };
        bs.mergeRejections.set(mergeDiag.reason, entry);
      }
      entry.count++;
      if (!entry.sampleKey && mergeDiag.key) entry.sampleKey = mergeDiag.key;
      if (!entry.samplePair && mergeDiag.samplePair) entry.samplePair = mergeDiag.samplePair;
    }
  }
}

function finalizeProfilerStats(profiler, budget, trace, inlineOrigin) {
  const mapFile = (f) => (inlineOrigin && f && inlineOrigin[f]) ? inlineOrigin[f] : f;
  const freezeCountMap = (m) => {
    const o = Object.create(null);
    for (const [k, v] of m.entries()) o[k] = v;
    return Object.freeze(o);
  };
  const hotspots = Array.from(profiler.byFn.values())
    .sort((a, b) => (b.steps - a.steps) || (b.inclMs - a.inclMs) || (b.selfMs - a.selfMs) || (b.calls - a.calls))
    .map(s => Object.freeze({
      fnId: s.fnId,
      name: s.name,
      file: s.file,
      line: s.line,
      steps: s.steps,
      calls: s.calls,
      summaryHits: s.summaryHits,
      summaryMisses: s.summaryMisses,
      hitKinds: freezeCountMap(s.hitKinds),
      missReasons: freezeCountMap(s.missReasons),
      storeSkips: freezeCountMap(s.storeSkips),
      recNonCutoffReasons: freezeCountMap(s.recNonCutoffReasons),
      callers: freezeCountMap(s.callers),
      sampleMissDiff: s.sampleMissDiff || null,
      sampleHeapCellDiff: s.sampleHeapCellDiff || null,
      samplePassMetaDiff: s.samplePassMetaDiff || null,
      sampleDynIdxBypass: s.sampleDynIdxBypass || null,
      sampleGuardDiff: s.sampleGuardDiff || null,
      widenings: s.widenings,
      maxVariants: s.maxVariants,
      maxVariantsBlockId: s.maxVariantsBlockId,
      maxExitVariants: s.maxExitVariants,
      maxDepth: s.maxDepth,
      selfMs: s.selfMs,
      inclMs: s.inclMs,
    }));

  const callEdges = Array.from(profiler.callEdges.values())
    .sort((a, b) => (b.totalMs - a.totalMs) || (b.calls - a.calls) || (b.summaryHits - a.summaryHits))
    .map(e => Object.freeze({
      callerId: e.callerId,
      callerName: e.callerName,
      calleeId: e.calleeId,
      calleeName: e.calleeName,
      calls: e.calls,
      summaryHits: e.summaryHits,
      totalMs: e.totalMs,
    }));

  const hotBlocksRaw = [];
  for (const s of profiler.byFn.values()) {
    for (const bs of s.blocks.values()) {
      if (bs.maxVariants <= 1 && bs.widenings === 0 && bs.mergeRejections.size === 0 && bs.maxDisjunctWidth <= 2) continue;
      const rejObj = Object.create(null);
      for (const [reason, info] of bs.mergeRejections.entries()) {
        const rec = { count: info.count, sampleKey: info.sampleKey };
        if (info.samplePair) rec.samplePair = Object.freeze(info.samplePair.slice());
        rejObj[reason] = Object.freeze(rec);
      }
      hotBlocksRaw.push(Object.freeze({
        fnId: s.fnId,
        fnName: s.name,
        blockId: bs.blockId,
        file: s.file,
        line: s.line,
        steps: bs.steps,
        maxVariants: bs.maxVariants,
        maxDisjunctWidth: bs.maxDisjunctWidth,
        widenings: bs.widenings,
        mergeRejections: Object.freeze(rejObj),
      }));
    }
  }
  hotBlocksRaw.sort((a, b) => (b.maxVariants - a.maxVariants) || (b.steps - a.steps) || (b.widenings - a.widenings));

  const assumptionsByReason = Object.create(null);
  const opaqueMap = new Map();
  const traceAssumptions = (trace && Array.isArray(trace.assumptions)) ? trace.assumptions : [];
  for (let i = 0; i < traceAssumptions.length; i++) {
    const a = traceAssumptions[i];
    if (!a || !a.reason) continue;
    assumptionsByReason[a.reason] = (assumptionsByReason[a.reason] || 0) + 1;
    if (a.reason === 'opaque-call') {
      const loc = a.location || {};
      const file = loc.file || '<unknown>';
      const line = loc.line || 0;
      const col = loc.col || 0;
      const pos = loc.pos || 0;
      const details = a.details || '';
      const oKey = file + ':' + line + ':' + col + ':' + details;
      let oEnt = opaqueMap.get(oKey);
      if (!oEnt) {
        const locKey = file + ':' + line + ':' + col + ':' + pos;
        const slot = details.startsWith('global identifier ') ? 'global' : 'call';
        const meta = profiler.opaqueCallMeta.get(locKey + '|' + slot) ||
          profiler.opaqueCallMeta.get(locKey + '|call') ||
          profiler.opaqueCallMeta.get(locKey + '|global') || null;
        oEnt = {
          file,
          line,
          col,
          pos,
          details,
          op: meta ? meta.op : null,
          step: meta && meta.step != null ? meta.step : null,
          callee: meta ? meta.callee : null,
          thisArg: meta ? meta.thisArg : null,
          args: meta ? meta.args : null,
          stack: meta && meta.stack ? meta.stack : Object.freeze([]),
          callStack: meta && meta.callStack ? meta.callStack : Object.freeze([]),
          count: 0,
        };
        opaqueMap.set(oKey, oEnt);
      }
      oEnt.count++;
    }
  }
  const opaqueCalls = Array.from(opaqueMap.values())
    .sort((a, b) => (b.count - a.count) || (a.pos - b.pos))
    .map(o => Object.freeze(o));
  const opaqueOrigins = Array.from(profiler.opaqueOrigins.values())
    .sort((a, b) => (a.step - b.step) || (a.pos - b.pos))
    .map(o => Object.freeze(o));
  const precisionEvents = Object.freeze(Array.from(profiler.precisionEvents.values()));
  const computedWriteEvents = Object.freeze(
    Array.from(profiler.computedWriteEvents.values())
      .sort((a, b) =>
        (Number(b.tainted) - Number(a.tainted)) ||
        (b.maxDisjunctWidth - a.maxDisjunctWidth) ||
        (b.count - a.count) ||
        (a.step - b.step)
      )
      .map(e => Object.freeze(Object.assign({}, e, { file: mapFile(e.file) })))
  );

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
      summaryMisses: profiler.summaryMisses,
      summaryHitKinds: freezeCountMap(profiler.hitKinds),
      summaryMissReasons: freezeCountMap(profiler.missReasons),
      summaryStoreSkips: freezeCountMap(profiler.storeSkips),
      recFixpoints: Object.freeze(profiler.recFixpoints.slice()),
      recNonCutoffReasons: freezeCountMap(profiler.recNonCutoffReasons),
      timeoutStack: profiler.timeoutStack || null,
      widenings: profiler.widenings,
      maxVariantsAtBlock: profiler.maxVariantsAtBlock,
      maxDisjunctWidth: profiler.maxDisjunctWidth,
      maxDisjunctSample: profiler.maxDisjunctSample,
      maxCallDepth: profiler.maxCallDepth,
    }),
    cache: Object.freeze({
      moduleHits: profiler.cache.moduleHits,
      moduleMisses: profiler.cache.moduleMisses,
      externalHits: profiler.cache.externalHits,
      externalMisses: profiler.cache.externalMisses,
    }),
    budgetExceeded: (budget && budget.exceeded) || null,
    assumptionsByReason: Object.freeze(assumptionsByReason),
    precisionEvents,
    computedWriteEvents,
    opaqueOrigins: Object.freeze(opaqueOrigins),
    opaqueCalls: Object.freeze(opaqueCalls),
    callEdges: Object.freeze(callEdges),
    hotBlocks: Object.freeze(hotBlocksRaw),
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
  const typeDB = (options && options.typeDB !== undefined) ? options.typeDB : DEFAULT_TYPEDB;
  const taintEnabled = !options || options.taint !== false;
  const closedWorld = (options && options.closedWorld !== undefined) ? options.closedWorld : undefined;
  const signal = (env && env.signal) || (options && options.signal) || null;
  const budget = (env && env.budget) || null;
  const profiler = (env && env.profiler) || null;
  const probes = (env && env.probes) || null;

  const contextUrl = (options && typeof options.contextUrl === 'string' && options.contextUrl)
    ? options.contextUrl
    : null;

  const config = Object.freeze({
    module,
    typeDB,
    taintEnabled,
    closedWorld,
    contextUrl,
    smtTimeoutMs: env.smtTimeoutMs,
    accept: env.accept,
    htmlDomIndex: env.htmlDomIndex || null,
    externalImportSites: env.externalImportSites || null,
    signal,
    budget,
    profiler,
    probes,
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

  // Sealed per-run collector dedup indices.
  const dedup = Object.seal({
    emittedFlowsByKey: new Map(),
    unconstrainedFlows: new WeakSet(),
    pendingDetachedAnchorFlows: new Map(),
    activatedAnchorCells: new Set(),
    taintEscapesByKey: new Map(),
    callsByKey: new Map(),
    domMutationsByKey: new Map(),
    stringLiteralKeys: new Set(),
  });

  // Sealed job-generation, alias-group & refinement tracking owned by
  // `src/generations.js` (replaces 12 flat ctx._* fields).
  const gens = Object.seal({
    current: new Set(),        // base names of per-invocation symbols
    instances: new Map(),      // instance name -> base name
    cells: new Set(),          // heap cell ids some callback job wrote
    clean: new WeakSet(),      // cell objects known to hold no family symbol
    cleanLeave: new WeakSet(), // cell objects known to hold no @prev: instance symbol
    renamed: new WeakMap(),    // instantiated cell object -> original cell object
    jobKey: null,
    jobInvalidated: null,
    jobSensitiveFns: new Set(),
    aliasGroups: new Map(),
    aliasGroupOf: new Map(),
    mutatedGroups: new Set(),
    mutatedSyms: new Set(),
    refinedGroups: new Set(),
    refinedUnnamed: false,
    refinedUnnamedJson: false,
    refinedUnnamedDom: false,
    refinedNamedAny: false,
    refinedNamedDom: false,
    refinedNamedJson: false,
    refinedObj: false,
    hasRefinements: false,
    refinementEpoch: new WeakMap(),
    refinementScope: new WeakMap(),
    liveMaps: new Set(),
    scopedMutBumps: 0,
    objMutBumps: 0,
    lastGlobalMut: 0,
    maxRefinementEpoch: new WeakMap(),
    liveRefCacheEpoch: -1,
    liveRefCache: null,
  });

  // Sealed callback, event, channel & promise registries (replaces 13 flat ctx._* fields).
  const events = Object.seal({
    registeredCallbacks: [],
    registeredCallbackKeys: new Set(),
    registeredCallbackBySite: new Map(),
    registeredCallbackByBaseSite: new Map(),
    entryClassesDone: new Set(),
    promiseResolveBoxes: new Map(),
    awaitReads: null,
    channelListeners: new Map(),
    channelMessages: new Map(),
    channelFired: new Set(),
    customEventListeners: new Map(),
    dispatchedEvents: new Map(),
    emittedEventArgs: new Map(),
    dispatchedFired: new Set(),
  });

  // Sealed CommonJS module cache for opt-in `platform: 'node'` runs.
  const cjs = Object.seal({
    cache: new Map(),
  });

  // Sealed symbolic-source & delivery metadata tables (replaces 6 flat ctx._* fields).
  const symbols = Object.seal({
    table: Object.create(null),
    cache: new Map(),
    children: Object.create(null),
    deliveryByLabel: Object.create(null),
    deliveryByAssumptionId: Object.create(null),
    originSymsByEvent: Object.create(null),
  });

  // Sealed allocation, escape, singleton-identity & heap-id tables (replaces 14 flat ctx._* fields).
  const alloc = Object.seal({
    escapedObjIds: new Set(),
    escapedArgsIds: new Set(),
    singletonObjIds: new Set(),
    multiAllocObjIds: new Set(),
    singletonSymIds: new Set(),
    multiAllocSymIds: new Set(),
    singletonFnCells: new Set(),
    multiAllocFnCells: new Set(),
    fnCellOwnerFrame: new Map(),
    fnIdOwnerFrame: new Map(),
    fnIdFirstCell: new Map(),
    multiInstFnIds: new Set(),
    seenSingletonKeyIds: new Set(),
    multiSingletonKeyIds: new Set(),
    singletonKeyPatterns: new Map(),
    fnMintedSkIds: new Map(),
    nextExactHoleId: 0,
    rootHeapIds: new WeakMap(),
    rootHeapIdSeq: 0,
    heapIdMap: new WeakMap(),
    nextHeapId: 1,
    birthHeap: new Map(),
    lastLiveHolder: new Map(),
    recCutoffAssumptionIds: new Set(),
    leakedRecencyIds: new Set(),
  });

  // Sealed opaque-object & JSON-escape mutation flags (replaces 13 flat ctx._* fields).
  const opaque = Object.seal({
    metaMutated: false,
    integrityMutated: false,
    nonEnumMutated: false,
    toStringTagMutated: false,
    arrayNonIdxMutated: false,
    arraySparseMutated: false,
    jsonPropDeleted: false,
    jsonPropDeletedEpoch: 0,
    jsonPropMutated: false,
    jsonPropCallableWritten: false,
    jsonPropCallableKeys: null,
    jsonPropCallableKeysEpoch: 0,
    jsonTreeMutated: false,
    jsonOrProtoMutated: false,
    jsonOrProtoExoticWritten: false,
    jsonEscapedObjIds: new Set(),
    jsonEscapedLastCell: new Map(),
    jsonEscapedVer: 0,
    verifiedPureTries: new WeakMap(),
    verifiedEscapedPureCells: new WeakMap(),
    jsonOrProtoEscapedObjIds: new Set(),
    jsonOrProtoEscapedLastCell: new Map(),
    jsonOrProtoEscapedVer: 0,
    verifiedProtoTries: new WeakMap(),
    verifiedEscapedProtoCells: new WeakMap(),
  });

  // Sealed prototype-pollution, accessor & method-tampering state (replaces 9 flat ctx._* fields).
  const tamper = Object.seal({
    epoch: 0,
    methodNames: new Set(),
    receivers: new Set(),
    mutatedLastIndexRegexes: new Set(),
    accessorSlotKeys: new Set(),
    accessorSlotKeysWildcard: false,
    hasAccessor: false,
    accessorPropNames: new Set(),
    accessorPropWildcard: false,
    hasProxy: false,
    builtinProtoTouched: false,
    protoWrites: null,
    protoReadCache: null,
  });

  // Sealed monotonic epoch & sequence counters (replaces 15 flat ctx._* fields).
  // `userInvoke` is bumped on every user-function invocation (incl. implicit
  // accessor / ToPrimitive / Proxy-trap calls) so the worklist can tell an
  // instruction ran analysed code that may have written to opaque objects.
  const epochs = Object.seal({
    flowEmit: 0,
    flowChanged: 0,
    recRollback: 0,
    pathObs: 0,
    pathPruned: 0,
    sinkObs: 0,
    sideOutput: 0,
    mutSeq: 0,
    mutCount: 0,
    userInvoke: 0,
    promise: 0,
    arrShrink: 0,
    baseUrlSym: 0,
    ownKeyCellUid: 0,
    recFrameId: 0,
    fnAct: 0,
    dispatchedEvent: 0,
    channelMsg: 0,
    generatorMeta: 0,
    siteAlloc: 0,
    forInKeyUsed: 0,
    domSubtreeInvalidated: 0,
    actKeyOwnerMint: 0,
    seTokMint: 0,
  });

  // Sealed per-run auxiliary metadata & DOM type caches (replaces 6 flat ctx._* fields).
  const caches = Object.seal({
    domType: new Map(),
    domNodeType: new Map(),
    domNodeOrStyleType: new Map(),
    typeDbHasNonClassDomTokenList: undefined,
    nodeWebIdlNames: null,
    dynamicFn: null,
    filterMeta: null,
    joinedSplitMeta: null,
    ownKeyCellUids: null,
    hasOwnWrapperSpecs: null,
    toPrimitive: null,
    getIndex: null,
    getProp: null,
    regExpLastIndexCells: null,
    taintReachPrev: null,
    propTaintReachPrev: null,
  });

  // Sealed whole-program walk, call-stack, generator & summary-tracking tables
  // (replaces 22 flat ctx._* fields).
  const walk = Object.seal({
    walkDepth: 0,
    inRecPass1: 0,
    activeRecScopes: [],
    activeArgsCount: new Map(),
    invokedFns: new Set(),
    syncInvokedZeroArgFns: new Set(),
    generatorMeta: new Map(),
    entryDynIdxKeys: null,
    entryDynIdxHitKeys: null,
    calledParamAssumptions: new Set(),
    calledParamAssumptionIds: Object.create(null),
    fnMayBe: Object.create(null),
    reachedBlocks: new Set(),
    fnStack: [],
    fnActStack: [],
    closureEnvAllocLog: [],
    fnParamSregMap: null,
    callerRegsStack: [],
    valIdBaseHeap: null,
    liveValIdCount: 0,
    liveTopState: null,
    inTopLevelWalk: false,
    activeTopScriptFile: null,
    currentScriptReads: 0,
    callbackFixpointWidening: false,
    paramIdSet: new Set(),
    stepSeq: 0,
    activeSlice: null,
    resumeCallIn: null,
    resumeCallOut: null,
    activeScheduleItem: null,
    pausedColdCalleeFns: null,
    yieldedForColdCallee: null,
    exploredWidenedScalars: new WeakMap(),
    callbackProgress: null,
    taintSites: new Map(),
    ctrlTaintedFns: new Map(),
    fnCallees: new Map(),
  });

  // Sealed transient per-instruction / re-entrancy / cancellation step slots
  // (replaces 15 flat ctx._* fields).
  const step = Object.seal({
    currentFnId: null,
    currentInstr: null,
    currentCallInstr: null,
    curInstrId: null,
    instrThrew: false,
    instrSliced: false,
    callSplitStates: null,
    stateAssumptionIds: null,
    activeCtrlTaintLabels: null,
    inCustomIter: false,
    inToPrimitive: false,
    currentGeneratorNextArg: null,
    currentGeneratorThrowArg: null,
    inLoopBlock: false,
    preservedOpaqueDynKey: null,
    idxProtoDedup: null,
    propProtoDedup: null,
    lastAbortYieldAt: Date.now(),
  });

  // Sealed per-call dynamic execution frame slots (save/restored via
  // `src/transfer/frame-env.js`; replaces 22 flat frame fields on `ctx`).
  const frame = Object.seal({
    path: null,
    blockId: null,
    fromBlock: null,
    activeForInKey: null,
    thisValue: null,
    newTarget: null,
    liveSlots: null,
    slotReadLog: null,
    branchTestSyms: null,
    calleeCalledFns: null,
    calleeCalledMemberKeys: null,
    calleeCalledUnknownMemberFns: null,
    ancRootHeapUsedFns: null,
    ancRecFpUsedFns: null,
    ancNonCutoffStructFps: null,
    ancExtraAncNeededFns: null,
    envCells: null,
    effectiveArgs: null,
    argsIds: null,
    generatorYields: null,
    handlerContext: null,
    callbackTrigger: null,
    restEntry: null,
    sameValRegPairs: null,
    deadGcObjIds: null,
    unaliasedObjIds: null,
    stackAllocObjIds: null,
    recvAllocObjIds: null,
    usedRecvAllowDeepFalse: false,
    siteAllocDepthFns: null,
    siteCtxFlags: 0,
    usedEnvCellFns: null,
    taintReachChecks: null,
    shrunkArrLength: false,
    lenReadShrinkEpoch: null,
    recencyPreHeap: null,
    recencyAllocs: null,
    recencyCleanHeaps: null,
    rolledOverRecencyIds: null,
    discardReturn: false,
    saveOnlyRegOrigin: null,
    blockStrongOverwritten: null,
    observedPromiseBox: false,
    observedSingletonId: false,
    emittedFlows: null,
    emittedFlowCalls: 0,
  });

  return Object.seal({
    // Structured read-only / sealed group handles
    config,
    outputs,
    dedup,
    gens,
    events,
    cjs,
    symbols,
    alloc,
    opaque,
    tamper,
    epochs,
    caches,
    walk,
    step,
    frame,

    // 1. Immutable configuration (flat aliases for zero-overhead hot reads)
    module,
    typeDB,
    taintEnabled,
    closedWorld,
    contextUrl,
    smtTimeoutMs: env.smtTimeoutMs,
    accept: env.accept,
    htmlDomIndex: env.htmlDomIndex || null,
    externalImportSites: env.externalImportSites || null,
    signal,
    budget,
    profiler,
    probes,

    // 2. Engine hooks & callbacks
    analyseFunction,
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

    // 4. Monotonic IDs
    nextObjId: 0,
    nextSymId: env.nextSymId || 0,
    nextFlowId: env.nextFlowId || 1,
  });
}

module.exports = {
  createAbortError,
  checkAborted,
  createBudgetState,
  createUnitBudgetSlice,
  checkBudget,
  createProfiler,
  summarizeProfileValue,
  profilerEnterFn,
  profilerLeaveFn,
  profilerRecordSummaryHit,
  profilerRecordSummaryStore,
  profilerRecordSummaryMiss,
  profilerRecordSummaryStoreSkip,
  profilerRecordRecFixpoint,
  profilerRecordRecNonCutoff,
  profilerNeedsMissDetail,
  describeCellDiffForProfile,
  profilerRecordStep,
  profilerRecordBlock,
  profilerRecordOpaqueCall,
  profilerRecordOpaqueOrigin,
  profilerRecordPrecisionEvent,
  profilerRecordComputedWrite,
  createProbeCollector,
  matchProbes,
  recordProbeObservation,
  finalizeProbes,
  finalizeProfilerStats,
  createAnalysisContext,
};
