// transfer/effects.js — explicit per-function transitive EffectSummary and
// structured `ctx` epoch snapshots.
//
// Replaces scattered ad-hoc flags (`_readsGlobalHeap`, `_hasNestedClosureCall`,
// inline epoch strings) with a single iterative call-graph fixed-point summary
// over IR modules, driving both k-CFA summary-cache keying and callback purity
// verification uniformly.
//
// Strictly iterative, zero silent catches, zero external dependencies.

'use strict';

const { OP } = require('../ir.js');
const { freezeSet } = require('../immutable.js');
const D = require('../domain.js');
const { getFunctionById } = require('./primitives.js');

function hasOwn(obj, k) {
  return obj != null && Object.prototype.hasOwnProperty.call(obj, k);
}

/**
 * @typedef {object} EffectSummary
 * @property {boolean} usesThis
 * @property {boolean} readsGlobalHeap
 * @property {boolean} writesGlobalHeap
 * @property {boolean} readsClosureSlots
 * @property {boolean} writesClosureSlots
 * @property {boolean} mutatesHeap
 * @property {boolean} accessesProps
 * @property {boolean} invokesDynamic
 * @property {boolean} hasNestedFunc
 * @property {boolean} pure
 * @property {ReadonlySet<string> | null} usedSlotKeys
 */

/**
 * @typedef {object} EpochSnapshot
 * @property {number} mutSeq
 * @property {number} mutCount
 * @property {number} tamperEpoch
 * @property {number} promiseEpoch
 * @property {boolean} hasPromiseBoxes
 * @property {number} flowEmitCount
 * @property {boolean} builtinProtoTouched
 * @property {string} jobInvalidatedKey
 * @property {string} tamperedMethodsKey
 */

/**
 * Compute frozen transitive `EffectSummary` records for every function in `mod`
 * via a strictly iterative fixed-point over direct static call edges.
 *
 * @param {object} mod
 * @returns {Map<string, Readonly<EffectSummary>>}
 */
const NON_CALLBACK_GLOBAL_METHODS = Object.freeze({
  Object: new Set(['defineProperty', 'defineProperties', 'getPrototypeOf', 'setPrototypeOf', 'hasOwn', 'keys', 'values', 'entries', 'getOwnPropertyNames', 'getOwnPropertySymbols', 'getOwnPropertyDescriptor', 'getOwnPropertyDescriptors', 'create', 'assign', 'freeze', 'seal', 'preventExtensions', 'isFrozen', 'isSealed', 'isExtensible', 'is', 'fromEntries']),
  Array: new Set(['isArray', 'of']),
  Math: new Set(['abs', 'acos', 'acosh', 'asin', 'asinh', 'atan', 'atan2', 'atanh', 'cbrt', 'ceil', 'clz32', 'cos', 'cosh', 'exp', 'expm1', 'floor', 'fround', 'hypot', 'imul', 'log', 'log1p', 'log10', 'log2', 'max', 'min', 'pow', 'random', 'round', 'sign', 'sin', 'sinh', 'sqrt', 'tan', 'tanh', 'trunc']),
  Number: new Set(['isFinite', 'isInteger', 'isNaN', 'isSafeInteger', 'parseFloat', 'parseInt']),
  Date: new Set(['now', 'parse', 'UTC']),
});

function computeModuleEffectSummaries(mod) {
  if (!mod || !Array.isArray(mod.functions)) return new Map();
  if (mod._effectSummaries instanceof Map) return mod._effectSummaries;

  const byId = new Map();
  for (let i = 0; i < mod.functions.length; i++) {
    const fn = mod.functions[i];
    if (fn && fn.id) byId.set(fn.id, fn);
  }

  // Pass 0: collect per-function `OP.FUNC` (and `OP.COPY` of `OP.FUNC`) register
  // -> `functionId` maps, per-slotKey all observed live registers, and any
  // module-wide `OP.SET_GLOBAL` names.
  const funcRegByFn = new Map(); // fnId -> Map<reg, targetFnId>
  const slotRegsByFn = new Map(); // defFnId -> Map<slotKey, Set<reg>>
  const setGlobalNames = new Set();

  const recordSlotReg = (defFnId, slotKey, reg) => {
    if (!defFnId || !slotKey || !reg) return;
    let sm = slotRegsByFn.get(defFnId);
    if (!sm) { sm = new Map(); slotRegsByFn.set(defFnId, sm); }
    let set = sm.get(slotKey);
    if (!set) { set = new Set(); sm.set(slotKey, set); }
    set.add(reg);
  };

  for (const [fnId, fn] of byId) {
    const fmap = new Map();
    if (fn._finalSlotRegs) {
      for (const sk in fn._finalSlotRegs) {
        if (hasOwn(fn._finalSlotRegs, sk)) recordSlotReg(fnId, sk, fn._finalSlotRegs[sk]);
      }
    }
    if (fn.cfg && fn.cfg.blocks) {
      for (const [, blk] of fn.cfg.blocks) {
        const instrs = blk.instructions || [];
        for (let i = 0; i < instrs.length; i++) {
          const ins = instrs[i];
          if (ins.op === OP.FUNC && ins.dest != null && ins.functionId) {
            fmap.set(ins.dest, ins.functionId);
          } else if (ins.op === OP.SET_GLOBAL && ins.name) {
            setGlobalNames.add(ins.name);
          }
          if (ins.liveBindings) {
            for (const sk in ins.liveBindings) {
              if (hasOwn(ins.liveBindings, sk)) recordSlotReg(fnId, sk, ins.liveBindings[sk]);
            }
          }
          if (ins.op === OP.FUNC && Array.isArray(ins.captures)) {
            for (let ci = 0; ci < ins.captures.length; ci++) {
              const cap = ins.captures[ci];
              if (!cap || !cap.slotKey) continue;
              if (cap.outerReg) recordSlotReg(fnId, cap.slotKey, cap.outerReg);
              if (cap.finalOuterReg) recordSlotReg(fnId, cap.slotKey, cap.finalOuterReg);
            }
          }
        }
      }
      // Propagate `OP.COPY` of `OP.FUNC` registers iteratively within `fn`.
      let copyChanged = true;
      while (copyChanged) {
        copyChanged = false;
        for (const [, blk] of fn.cfg.blocks) {
          const instrs = blk.instructions || [];
          for (let i = 0; i < instrs.length; i++) {
            const ins = instrs[i];
            if (ins.op === OP.COPY && ins.dest != null && ins.src != null) {
              const tid = fmap.get(ins.src);
              if (tid && !fmap.has(ins.dest)) {
                fmap.set(ins.dest, tid);
                copyChanged = true;
              }
            }
          }
        }
      }
    }
    funcRegByFn.set(fnId, fmap);
  }

  // Resolve whether a capture entry `c` statically denotes a single immutable
  // `OP.FUNC` target (e.g. a hoisted function declaration that is never
  // reassigned or boxed). Returns `targetFnId` or `null`.
  function staticCapturedFunctionId(c) {
    if (!c || c.boxed || !c.definingFn || !c.definingFn.id || !c.slotKey || !c.outerReg) {
      return null;
    }
    const defFn = c.definingFn;
    const defId = defFn.id;
    if (c.name && setGlobalNames.has(c.name)) return null;
    const defFmap = funcRegByFn.get(defId);
    if (!defFmap) return null;
    const targetId = defFmap.get(c.outerReg);
    if (!targetId || !byId.has(targetId)) return null;
    const finalReg = defFn._finalSlotRegs && hasOwn(defFn._finalSlotRegs, c.slotKey)
      ? defFn._finalSlotRegs[c.slotKey]
      : null;
    if (finalReg && defFmap.get(finalReg) !== targetId) return null;
    const sm = slotRegsByFn.get(defId);
    const observed = sm && sm.get(c.slotKey);
    if (observed) {
      for (const reg of observed) {
        if (defFmap.get(reg) !== targetId) return null;
      }
    }
    return targetId;
  }

  // Local pass: collect direct instruction effects and statically resolved
  // call edges per function.
  const local = new Map();
  const directEdges = new Map(); // fnId -> Set<calleeFnId>
  const localSlotKeys = new Map(); // fnId -> Set<slotKey>

  for (const [fnId, fn] of byId) {
    const funcRegToId = new Map(funcRegByFn.get(fnId) || []);
    const capturedRegs = new Set();
    const slotKeys = new Set();
    let hasNonStaticCapture = false;

    if (Array.isArray(fn.captures)) {
      for (let i = 0; i < fn.captures.length; i++) {
        const c = fn.captures[i];
        if (!c || c.innerReg == null) continue;
        capturedRegs.add(c.innerReg);
        if (c.slotKey) slotKeys.add(c.slotKey);
        const staticTarget = staticCapturedFunctionId(c);
        if (staticTarget) {
          funcRegToId.set(c.innerReg, staticTarget);
        } else {
          hasNonStaticCapture = true;
        }
      }
    }
    if (fn.selfReg != null) {
      funcRegToId.set(fn.selfReg, fnId);
    }

    const eff = {
      usesThis: false,
      readsGlobalHeap: false,
      writesGlobalHeap: false,
      readsClosureSlots: hasNonStaticCapture,
      writesClosureSlots: false,
      mutatesHeap: false,
      accessesProps: false,
      invokesDynamic: false,
      callsDynamicUserFn: false,
      hasNestedFunc: false,
    };
    const edges = new Set();
    const globalNameByReg = new Map();

    if (fn.cfg && fn.cfg.blocks) {
      // Propagate `OP.COPY` of captured static function registers too.
      let copyChanged = true;
      while (copyChanged) {
        copyChanged = false;
        for (const [, blk] of fn.cfg.blocks) {
          const instrs = blk.instructions || [];
          for (let i = 0; i < instrs.length; i++) {
            const ins = instrs[i];
            if (ins.op === OP.COPY && ins.dest != null && ins.src != null) {
              const tid = funcRegToId.get(ins.src);
              if (tid && !funcRegToId.has(ins.dest)) {
                funcRegToId.set(ins.dest, tid);
                copyChanged = true;
              }
            }
          }
        }
      }

      for (const [, blk] of fn.cfg.blocks) {
        const instrs = blk.instructions || [];
        for (let i = 0; i < instrs.length; i++) {
          const ins = instrs[i];
          const op = ins.op;
          if (op === OP.GET_THIS) {
            eff.usesThis = true;
          } else if (op === OP.GET_GLOBAL) {
            eff.readsGlobalHeap = true;
            if (ins.dest != null && typeof ins.name === 'string') {
              globalNameByReg.set(ins.dest, ins.name);
            }
          } else if (op === OP.SET_GLOBAL) {
            eff.readsGlobalHeap = true;
            eff.writesGlobalHeap = true;
            eff.mutatesHeap = true;
          } else if (op === OP.FUNC) {
            eff.hasNestedFunc = true;
            if (Array.isArray(ins.captures) && ins.captures.length > 0) {
              eff.readsClosureSlots = true;
              for (let ci = 0; ci < ins.captures.length; ci++) {
                const cap = ins.captures[ci];
                if (cap && cap.slotKey) slotKeys.add(cap.slotKey);
              }
            }
          } else if (op === OP.GET_PROP || op === OP.GET_INDEX) {
            eff.accessesProps = true;
          } else if (op === OP.SET_PROP || op === OP.SET_INDEX ||
                     op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
            eff.accessesProps = true;
            eff.mutatesHeap = true;
            if (capturedRegs.has(ins.object)) {
              eff.writesClosureSlots = true;
            }
          } else if (op === OP.CALL || op === OP.NEW) {
            const targetId = (op === OP.CALL && ins.thisArg == null && ins.callee != null)
              ? funcRegToId.get(ins.callee)
              : null;
            if (targetId && byId.has(targetId)) {
              edges.add(targetId);
            } else {
              // Indirect, method, constructor, or external call: conservatively
              // assume it may read globals/closures or mutate heap. Note: we do
              // NOT set `writesGlobalHeap` or `writesClosureSlots` on unknown
              // method calls (e.g. `c.toUpperCase()`) so callback purity checks
              // still run dynamic verification instead of false-rejecting pure
              // string helpers.
              eff.invokesDynamic = true;
              eff.readsGlobalHeap = true;
              eff.readsClosureSlots = true;
              eff.mutatesHeap = true;
              const recvGlobal = (op === OP.CALL && ins.thisArg != null) ? globalNameByReg.get(ins.thisArg) : null;
              const knownSafeMethods = (recvGlobal && !setGlobalNames.has(recvGlobal))
                ? NON_CALLBACK_GLOBAL_METHODS[recvGlobal]
                : null;
              if (!(knownSafeMethods && typeof ins.methodName === 'string' && knownSafeMethods.has(ins.methodName))) {
                eff.callsDynamicUserFn = true;
              }
            }
          }
        }
      }
    }

    eff.staticFuncRegs = funcRegToId;
    local.set(fnId, eff);
    directEdges.set(fnId, edges);
    localSlotKeys.set(fnId, slotKeys);
  }

  // Iterative fixed-point propagation along direct static call edges.
  let changed = true;
  while (changed) {
    changed = false;
    for (const [fnId, eff] of local) {
      const edges = directEdges.get(fnId);
      if (!edges || edges.size === 0) continue;
      const myKeys = localSlotKeys.get(fnId);
      for (const calleeId of edges) {
        const ce = local.get(calleeId);
        if (!ce) continue;
        if (ce.readsGlobalHeap && !eff.readsGlobalHeap) { eff.readsGlobalHeap = true; changed = true; }
        if (ce.writesGlobalHeap && !eff.writesGlobalHeap) { eff.writesGlobalHeap = true; changed = true; }
        if (ce.readsClosureSlots && !eff.readsClosureSlots) { eff.readsClosureSlots = true; changed = true; }
        if (ce.writesClosureSlots && !eff.writesClosureSlots) { eff.writesClosureSlots = true; changed = true; }
        if (ce.mutatesHeap && !eff.mutatesHeap) { eff.mutatesHeap = true; changed = true; }
        if (ce.accessesProps && !eff.accessesProps) { eff.accessesProps = true; changed = true; }
        if (ce.invokesDynamic && !eff.invokesDynamic) { eff.invokesDynamic = true; changed = true; }
        if (ce.callsDynamicUserFn && !eff.callsDynamicUserFn) { eff.callsDynamicUserFn = true; changed = true; }
        if (ce.hasNestedFunc && !eff.hasNestedFunc) { eff.hasNestedFunc = true; changed = true; }
        if (!eff.callsDynamicUserFn) {
          const cKeys = localSlotKeys.get(calleeId);
          if (cKeys && cKeys.size > 0) {
            for (const sk of cKeys) {
              if (!myKeys.has(sk)) { myKeys.add(sk); changed = true; }
            }
          }
        }
      }
    }
  }

  const frozen = new Map();
  for (const [fnId, eff] of local) {
    eff.pure = !eff.readsGlobalHeap && !eff.writesGlobalHeap &&
      !eff.readsClosureSlots && !eff.writesClosureSlots &&
      !eff.mutatesHeap && !eff.invokesDynamic;
    const frozenSlots = freezeSet(localSlotKeys.get(fnId));
    eff.usedSlotKeys = eff.callsDynamicUserFn ? null : frozenSlots;
    frozen.set(fnId, Object.freeze(eff));
  }
  mod._effectSummaries = frozen;
  return frozen;
}

const CONSERVATIVE_SUMMARY = Object.freeze({
  usesThis: true,
  readsGlobalHeap: true,
  writesGlobalHeap: true,
  readsClosureSlots: true,
  writesClosureSlots: true,
  mutatesHeap: true,
  accessesProps: true,
  invokesDynamic: true,
  callsDynamicUserFn: true,
  hasNestedFunc: true,
  pure: false,
  usedSlotKeys: null,
});

// Record closure slot keys transitively reachable by an installed getter,
// setter, or Proxy trap so callers that access heap properties (`eff.accessesProps`)
// keep those live outer lexical slots visible in `ctx.frame.liveSlots` and
// `effLiveSlotsKey` without copying unrelated slots.
function noteAccessorClosures(ctx, val) {
  if (!ctx || ctx.tamper.accessorSlotKeysWildcard || !val) return;
  const stack = [val];
  const seen = new Set();
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object' || seen.has(v)) continue;
    seen.add(v);
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
      continue;
    }
    if (v.boundCall && v.boundCall.target) {
      stack.push(v.boundCall.target);
      continue;
    }
    if (v.kind === D.V.CLOSURE && v.functionId) {
      const fn = ctx.module ? getFunctionById(ctx.module, v.functionId) : null;
      const eff = fn ? effectSummaryOf(ctx, fn) : null;
      if (!eff || eff.usedSlotKeys === null) {
        ctx.tamper.accessorSlotKeysWildcard = true;
        return;
      }
      if (!ctx.tamper.accessorSlotKeys) ctx.tamper.accessorSlotKeys = new Set();
      for (const sk of eff.usedSlotKeys) ctx.tamper.accessorSlotKeys.add(sk);
      if (Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          const c = v.captures[i];
          if (c && c.slotKey) ctx.tamper.accessorSlotKeys.add(c.slotKey);
        }
      }
      continue;
    }
    if (v.kind === D.V.OPAQUE || v.kind === D.V.TOP) {
      ctx.tamper.accessorSlotKeysWildcard = true;
      return;
    }
  }
}

// O(1) lookup of the transitive EffectSummary for `fn` (lazily computed per module).
function effectSummaryOf(ctx, fn) {
  if (!fn || !fn.id) return CONSERVATIVE_SUMMARY;
  const mod = ctx && ctx.module;
  if (!mod) return CONSERVATIVE_SUMMARY;
  const map = computeModuleEffectSummaries(mod);
  return map.get(fn.id) || CONSERVATIVE_SUMMARY;
}

// Structured snapshot of every non-heap side-channel mutation epoch on `ctx`.
// Single source of truth used by both summary-cache keying and callback purity.
// Monotonic Set/counter cache keyed per `ctx` avoids O(N log N) Set sorting and
// tag concatenation on every function call while remaining exact across every
// mutation or `_jobInvalidated` save/restore.
const _epochSnapCache = new WeakMap();
const _EMPTY_EPOCH_SNAP = Object.freeze({
  mutSeq: 0,
  mutCount: 0,
  tamperEpoch: 0,
  promiseEpoch: 0,
  hasPromiseBoxes: false,
  flowEmitCount: 0,
  builtinProtoTouched: false,
  opaqueNonEnumMutated: false,
  jobInvalidatedKey: '',
  tamperedMethodsKey: '',
  _tagBase: '',
  _tagMc: '',
});

function snapshotEpochs(ctx) {
  if (!ctx) return _EMPTY_EPOCH_SNAP;
  const mutSeq = (ctx.epochs && ctx.epochs.mutSeq) || 0;
  const mutCount = (ctx.epochs && ctx.epochs.mutCount) || 0;
  const tamperEpoch = (ctx.tamper && ctx.tamper.epoch) || 0;
  const hasPromiseBoxes = !!(ctx.events && ctx.events.promiseResolveBoxes.size > 0);
  const promiseEpoch = hasPromiseBoxes ? ((ctx.epochs && ctx.epochs.promise) || 0) : 0;
  const flowEmitCount = (ctx.epochs && ctx.epochs.flowEmit) || 0;
  const builtinProtoTouched = !!(ctx.tamper && ctx.tamper.builtinProtoTouched);
  const opaqueNonEnumMutated = !!(ctx.opaque && ctx.opaque.nonEnumMutated);
  const opaqueArraySparseMutated = !!(ctx.opaque && ctx.opaque.arraySparseMutated);
  const opaqueJsonTreeMutated = !!(ctx.opaque && ctx.opaque.jsonTreeMutated);
  const jiRef = (ctx.gens && ctx.gens.jobInvalidated) || null;
  const jiSize = jiRef ? jiRef.size : 0;
  const tmRef = (ctx.tamper && ctx.tamper.methodNames) || null;
  const tmSize = tmRef ? tmRef.size : 0;
  let rec = _epochSnapCache.get(ctx);
  if (rec &&
      rec.mutSeq === mutSeq &&
      rec.mutCount === mutCount &&
      rec.tamperEpoch === tamperEpoch &&
      rec.promiseEpoch === promiseEpoch &&
      rec.hasPromiseBoxes === hasPromiseBoxes &&
      rec.flowEmitCount === flowEmitCount &&
      rec.builtinProtoTouched === builtinProtoTouched &&
      rec.opaqueNonEnumMutated === opaqueNonEnumMutated &&
      rec.opaqueArraySparseMutated === opaqueArraySparseMutated &&
      rec.opaqueJsonTreeMutated === opaqueJsonTreeMutated &&
      rec.jiRef === jiRef &&
      rec.jiSize === jiSize &&
      rec.tmRef === tmRef &&
      rec.tmSize === tmSize) {
    return rec.snap;
  }
  const jobInvalidatedKey = (rec && rec.jiRef === jiRef && rec.jiSize === jiSize)
    ? rec.snap.jobInvalidatedKey
    : (jiSize > 0 ? Array.from(jiRef).sort().join(',') : '');
  const tamperedMethodsKey = (rec && rec.tmRef === tmRef && rec.tmSize === tmSize)
    ? rec.snap.tamperedMethodsKey
    : (tmSize > 0 ? Array.from(tmRef).sort().join(',') : '');
  const tagBase = (hasPromiseBoxes ? '|pe=' + promiseEpoch : '') +
    (jobInvalidatedKey ? '|inv=' + jobInvalidatedKey : '') +
    (tamperedMethodsKey ? '|tm=' + tamperedMethodsKey : '') +
    (tamperEpoch ? '|te=' + tamperEpoch : '') +
    (builtinProtoTouched ? '|bp=1' : '') +
    (opaqueNonEnumMutated ? '|one=1' : '') +
    (opaqueArraySparseMutated ? '|oas=1' : '') +
    (opaqueJsonTreeMutated ? '|ojt=1' : '');
  const tagMc = mutCount
    ? ((hasPromiseBoxes ? '|pe=' + promiseEpoch : '') +
        (jobInvalidatedKey ? '|inv=' + jobInvalidatedKey : '') +
        (tamperedMethodsKey ? '|tm=' + tamperedMethodsKey : '') +
        (tamperEpoch ? '|te=' + tamperEpoch : '') +
        '|mc=' + mutCount +
        (builtinProtoTouched ? '|bp=1' : '') +
        (opaqueNonEnumMutated ? '|one=1' : '') +
        (opaqueArraySparseMutated ? '|oas=1' : '') +
        (opaqueJsonTreeMutated ? '|ojt=1' : ''))
    : tagBase;
  const snap = Object.freeze({
    mutSeq,
    mutCount,
    tamperEpoch,
    promiseEpoch,
    hasPromiseBoxes,
    flowEmitCount,
    builtinProtoTouched,
    opaqueNonEnumMutated,
    opaqueArraySparseMutated,
    opaqueJsonTreeMutated,
    jobInvalidatedKey,
    tamperedMethodsKey,
    _tagBase: tagBase,
    _tagMc: tagMc,
  });
  if (!rec) {
    rec = {
      mutSeq, mutCount, tamperEpoch, promiseEpoch, hasPromiseBoxes,
      flowEmitCount, builtinProtoTouched, opaqueNonEnumMutated, opaqueArraySparseMutated,
      opaqueJsonTreeMutated, jiRef, jiSize, tmRef, tmSize, snap,
    };
    _epochSnapCache.set(ctx, rec);
  } else {
    rec.mutSeq = mutSeq;
    rec.mutCount = mutCount;
    rec.tamperEpoch = tamperEpoch;
    rec.promiseEpoch = promiseEpoch;
    rec.hasPromiseBoxes = hasPromiseBoxes;
    rec.flowEmitCount = flowEmitCount;
    rec.builtinProtoTouched = builtinProtoTouched;
    rec.opaqueNonEnumMutated = opaqueNonEnumMutated;
    rec.opaqueArraySparseMutated = opaqueArraySparseMutated;
    rec.opaqueJsonTreeMutated = opaqueJsonTreeMutated;
    rec.jiRef = jiRef;
    rec.jiSize = jiSize;
    rec.tmRef = tmRef;
    rec.tmSize = tmSize;
    rec.snap = snap;
  }
  return snap;
}

function epochsChanged(before, after, opts) {
  if (before === after) return false;
  if (!before || !after) return true;
  if (before.mutSeq !== after.mutSeq) return true;
  if (before.mutCount !== after.mutCount) return true;
  if (before.tamperEpoch !== after.tamperEpoch) return true;
  if (before.promiseEpoch !== after.promiseEpoch) return true;
  if (before.builtinProtoTouched !== after.builtinProtoTouched) return true;
  if (before.opaqueNonEnumMutated !== after.opaqueNonEnumMutated) return true;
  if (before.opaqueArraySparseMutated !== after.opaqueArraySparseMutated) return true;
  if (before.opaqueJsonTreeMutated !== after.opaqueJsonTreeMutated) return true;
  if (before.jobInvalidatedKey !== after.jobInvalidatedKey) return true;
  if (before.tamperedMethodsKey !== after.tamperedMethodsKey) return true;
  if (opts && opts.includeFlows && before.flowEmitCount !== after.flowEmitCount) return true;
  return false;
}

function epochCacheTag(ep, includeMutCount) {
  if (!ep) return '';
  if (ep._tagBase !== undefined) return includeMutCount ? ep._tagMc : ep._tagBase;
  return (ep.hasPromiseBoxes ? '|pe=' + ep.promiseEpoch : '') +
    (ep.jobInvalidatedKey ? '|inv=' + ep.jobInvalidatedKey : '') +
    (ep.tamperedMethodsKey ? '|tm=' + ep.tamperedMethodsKey : '') +
    (ep.tamperEpoch ? '|te=' + ep.tamperEpoch : '') +
    (includeMutCount && ep.mutCount ? '|mc=' + ep.mutCount : '') +
    (ep.builtinProtoTouched ? '|bp=1' : '') +
    (ep.opaqueNonEnumMutated ? '|one=1' : '') +
    (ep.opaqueArraySparseMutated ? '|oas=1' : '') +
    (ep.opaqueJsonTreeMutated ? '|ojt=1' : '');
}

module.exports = {
  computeModuleEffectSummaries,
  effectSummaryOf,
  noteAccessorClosures,
  snapshotEpochs,
  epochsChanged,
  epochCacheTag,
};
