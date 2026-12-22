// transfer/construct.js — `new` / constructor transfer semantics & Web-API
// constructors (URL, URLSearchParams, Headers, FormData, Blob, File, Request,
// RegExp, Map, Set, Error, Proxy, DOMParser, user classes/constructors).
// Wired via dependency injection from src/transfer.js (zero circular requires).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const SMT = require('../smt.js');
const TDB = require('../typedb.js');
const { REASONS } = require('../assumptions.js');
const { pushFrameEnv, popFrameEnv } = require('./frame-env.js');
const { getFunctionById, markEscapedArgsValue, noteObjectAllocation } = require('./primitives.js');
const { effectSummaryOf, snapshotEpochs, epochCacheTag } = require('./effects.js');
const { checkBudget, profilerRecordSummaryHit, profilerRecordSummaryMiss, profilerRecordOpaqueCall } = require('../pipeline/context.js');

// WeakMap metadata attached to expanded argument arrays produced by
// `expandSpreadArgs` when an unknown-length iterable was spread. Keeps
// `effectiveArgs` a plain JS Array while allowing formal-parameter binding,
// `...rest`, and `arguments` to preserve widened element taint and min length.
const _spreadTailMeta = new WeakMap();

function withSpreadTail(args, tail, tailStart, minLen) {
  _spreadTailMeta.set(args, Object.freeze({ tail, tailStart, minLen }));
  return args;
}

function getSpreadTail(args) {
  return (args && _spreadTailMeta.get(args)) || null;
}

// ECMA-262 §7.1.22 ToIndex classification for ArrayBuffer / TypedArray / DataView.
function classifyToIndex(v) {
  if (!v || v.kind === D.V.BOTTOM || (v.kind === D.V.CONCRETE && v.value === undefined)) {
    return { kind: 'exact', value: 0, large: false };
  }
  if (v.kind === D.V.CONCRETE) {
    if (typeof v.value === 'bigint' || typeof v.value === 'symbol') {
      return { kind: 'throw', errType: 'TypeError' };
    }
    const n = Number(v.value);
    if (Number.isNaN(n)) return { kind: 'exact', value: 0, large: false };
    if (!Number.isFinite(n)) return { kind: 'throw', errType: 'RangeError' };
    const tr = Math.trunc(n);
    if (tr < 0 || tr > Number.MAX_SAFE_INTEGER) {
      return { kind: 'throw', errType: 'RangeError' };
    }
    return { kind: 'exact', value: tr, large: tr > 2147483647 };
  }
  if (v.kind === D.V.OPAQUE && (v.typeName === 'BigInt' || v.typeName === 'Symbol')) {
    return { kind: 'throw', errType: 'TypeError' };
  }
  if (v.kind === D.V.INTERVAL) {
    if (v.hi < 0 || v.lo > Number.MAX_SAFE_INTEGER) {
      return { kind: 'throw', errType: 'RangeError' };
    }
    return { kind: 'unknown', mayThrow: v.lo < 0 || v.hi > 2147483647 };
  }
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
    let allThrow = true;
    let errType = null;
    let anyMayThrow = false;
    let sharedExact = null;
    let allExactSame = true;
    for (let i = 0; i < v.variants.length; i++) {
      const sub = classifyToIndex(v.variants[i]);
      if (sub.kind === 'throw') {
        if (errType === null) errType = sub.errType;
        else if (errType !== sub.errType) errType = 'Error';
        anyMayThrow = true;
        allExactSame = false;
      } else {
        allThrow = false;
        if (sub.kind === 'exact') {
          if (sub.large) anyMayThrow = true;
          if (sharedExact === null) sharedExact = sub.value;
          else if (sharedExact !== sub.value) allExactSame = false;
        } else {
          allExactSame = false;
          if (sub.mayThrow) anyMayThrow = true;
        }
      }
    }
    if (allThrow) return { kind: 'throw', errType: errType || 'RangeError' };
    if (allExactSame && sharedExact !== null) {
      return { kind: 'exact', value: sharedExact, large: anyMayThrow };
    }
    return { kind: 'unknown', mayThrow: anyMayThrow };
  }
  return { kind: 'unknown', mayThrow: true };
}

function isPrimWeakKey(v) {
  if (!v) return true;
  if (v.kind === D.V.CONCRETE) {
    return v.value === null || typeof v.value !== 'object';
  }
  if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) return true;
  if (v.kind === D.V.OPAQUE) {
    return v.typeName === 'String' || v.typeName === 'Number' ||
      v.typeName === 'Boolean' || v.typeName === 'BigInt' ||
      (v.typeName === 'Symbol' && v.symbolName && v.symbolName.startsWith('for:'));
  }
  return false;
}

function isDefinitelyNonIterablePrim(v, allowString) {
  if (!v) return true;
  if (v.kind === D.V.CONCRETE) {
    if (v.value === null || v.value === undefined) return true;
    if (typeof v.value === 'string') return !allowString;
    if (typeof v.value === 'object') return false;
    return true;
  }
  if (v.kind === D.V.INTERVAL) return true;
  if (v.kind === D.V.STR_PATTERN) return !allowString;
  if (v.kind === D.V.OPAQUE) {
    if (v.typeName === 'String') return !allowString;
    return v.typeName === 'Number' || v.typeName === 'Boolean' ||
      v.typeName === 'BigInt' || v.typeName === 'Symbol';
  }
  return false;
}

function createConstruct(deps) {
  const {
    ERROR_CTORS, hasOwn, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, extractValueFormula, instrLoc,
    getAnalyseFunction, buildArgsFingerprint, resolveUserFunctionByName,
    resolveCaptureValue, buildMergedLiveSlots, readLiveSlotFrame,
    recordCallSite, recordStringLiteralArgs, maybeEmitSinkFlowForCall,
    resolveCallReturnViaDB, applyCallWrites, invokeCalleeValue, unwrapBoundCall,
    buildConcreteRegExpValue, constructLiveUrl,
    isArrayCell, isMapCell, isSetCell, isGeneratorCell, mapKeyForValue, weakKeyForValue,
    collectSetElements, collectMapEntries, collectWebPairEntries,
    dedupPushSetItem, computeSetSize, computeMapSize,
    inspectArrayCell, allocArrayFromValues,
    siteObjId, markMayThrow, markDefiniteThrow, resolveProxyChain,
    promiseBoxFor, promiseResolverValues, withPromiseBox, settlePromiseBox,
    recordCallTaintEscapes, unresolvedCalleeReason, isNonCallableValue, replaceHeapCell,
    writeHeapCell, initHeapCell, noteCodeFromData, tryCompileDynamicFunction, materializeCustomIterable,
    coerceObjectToPrimitive, coerceTypedArrayWriteVal, applyOpaqueCallArgEffects,
  } = deps;

  const TYPED_ARRAY_BPE = Object.freeze({
    Int8Array: 1, Uint8Array: 1, Uint8ClampedArray: 1,
    Int16Array: 2, Uint16Array: 2, Float16Array: 2,
    Int32Array: 4, Uint32Array: 4, Float32Array: 4,
    Float64Array: 8, BigInt64Array: 8, BigUint64Array: 8,
  });

  function buildErrorObject(ctx, state, instr, ctorName, args, loc) {
    const isAgg = ctorName === 'AggregateError';
    const errorsArg = isAgg ? args[0] : null;
    const msgArg = isAgg ? args[1] : args[0];
    const optArg = isAgg ? args[2] : args[1];
  
    const fields = Object.create(null);
    fields.name = D.concrete(ctorName, 'string', loc);
    if (msgArg && msgArg.kind !== D.V.BOTTOM &&
        !(msgArg.kind === D.V.CONCRETE && msgArg.value === undefined)) {
      if (msgArg.kind === D.V.CONCRETE) {
        let mv = D.concrete(String(msgArg.value), 'string', loc, msgArg.labels);
        if (msgArg.assumptionIds) mv = D.withAssumptionIds(mv, msgArg.assumptionIds);
        if (msgArg.sanitizedFor) mv = D.withSanitizedFor(mv, msgArg.sanitizedFor);
        if (msgArg.formula) mv = D.withFormula(mv, msgArg.formula);
        fields.message = mv;
      } else {
        fields.message = msgArg;
      }
    } else {
      fields.message = D.concrete('', 'string', loc);
    }
    fields.stack = D.opaque([], 'String', loc);
    if (isAgg && errorsArg) {
      fields.errors = errorsArg;
    }
    if (optArg && optArg.kind !== D.V.BOTTOM) {
      let causeVal = null;
      for (const ov of D.disjunctVariants(unwrapPromiseValue(optArg))) {
        if (ov && ov.kind === D.V.OBJECT && ov.objId) {
          const oc = D.overlayGet(state.heap, ov.objId);
          if (oc && oc.fields && oc.fields.cause !== undefined) {
            causeVal = causeVal ? D.join(causeVal, oc.fields.cause) : oc.fields.cause;
          }
        }
      }
      if (causeVal) fields.cause = causeVal;
    }
  
    const objId = siteObjId(ctx, state, instr, 'err');
    const cell = Object.freeze({
      kind: 'Object',
      fields: Object.freeze(fields),
      typeName: ctorName,
      origin: loc,
    });
    state = writeHeapCell(state, objId, cell);
    let ref = D.objectRef(objId, ctorName, loc);
    const reached = collectReachableHeapTaint(state, args);
    if (reached.labels.size > 0) {
      ref = D.withLabels(ref, reached.labels);
      if (reached.chainIds.length > 0) ref = D.withAssumptionIds(ref, reached.chainIds);
    }
    return { state, value: ref };
  }

  async function applyNew(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const ctorValue = unwrapPromiseValue(D.getReg(state, instr.ctor));
    const rawArgValues = instr.args.map(r => D.getReg(state, r));
    const spreadRes = await expandSpreadArgs(ctx, state, instr, rawArgValues, instr.spreadAt, loc);
    state = spreadRes.state;
    if (spreadRes.threw) return D.setReg(state, instr.dest, D.bottom());
    const effectiveArgs = spreadRes.args;
    const res = await applyConstructValue(ctx, state, instr, ctorValue, effectiveArgs, loc);
    return D.setReg(res.state, instr.dest, res.value);
  }

  async function applyConstructValue(ctx, state, instr, ctorValue, effectiveArgs, loc, newTargetVal) {
    const origCtorValue = ctorValue;
    // Bound function constructor (`new (C.bind(thisArg, ...boundArgs))(...args)`):
    // per ECMA-262 §10.4.1.2 `[[Construct]]`, bound `thisArg` is ignored, bound
    // arguments are prepended, and `newTarget` becomes the unwrapped target
    // unless a distinct `newTargetVal` was supplied (e.g. via `Reflect.construct`).
    if (ctorValue && ctorValue.boundCall) {
      const ub = unwrapBoundCall(ctorValue, null, effectiveArgs);
      if (ub.callee && ub.callee !== ctorValue) {
        const nextNewTarget = (newTargetVal && newTargetVal !== origCtorValue) ? newTargetVal : ub.callee;
        return await applyConstructValue(ctx, state, instr, ub.callee, ub.args, loc, nextNewTarget);
      }
    }
    if (ctorValue && ctorValue.kind === D.V.DISJUNCT && Array.isArray(ctorValue.variants) &&
        ctorValue.variants.length > 0) {
      state = D.freezeState(state);
      const savedInstrThrew = ctx._instrThrew;
      let outState = null;
      let outVal = null;
      let allThrew = true;
      let anyThrew = false;
      for (let vi = 0; vi < ctorValue.variants.length; vi++) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          outVal = D.top(loc);
          allThrew = false;
          break;
        }
        const cv = ctorValue.variants[vi];
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        if (isNonCallableValue(state, cv) ||
            (cv.kind === D.V.OBJECT && cv.objId === 'builtin:Function.prototype')) {
          anyThrew = true;
          const thSt = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          outState = outState ? D.joinStates(outState, thSt, ctx.typeDB) : thSt;
          continue;
        }
        ctx._instrThrew = false;
        const nextNT = (newTargetVal && newTargetVal !== origCtorValue) ? newTargetVal : cv;
        const r2 = await applyConstructValue(ctx, state, instr, cv, effectiveArgs, loc, nextNT);
        const vDefThrew = !!(ctx._instrThrew || D.isDefiniteThrow(r2.state));
        if (vDefThrew) anyThrew = true;
        else allThrew = false;
        outState = outState ? D.joinStates(outState, r2.state, ctx.typeDB) : r2.state;
        if (!vDefThrew && r2.value && r2.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, r2.value, ctx.typeDB) : r2.value;
        }
      }
      ctx._instrThrew = allThrew ? true : savedInstrThrew;
      if (anyThrew && !allThrew && outState) {
        outState = D.setDefiniteThrow(outState, false);
        outState = D.setMayThrow(outState, true);
      }
      if (outState) {
        return { state: outState, value: allThrew ? D.bottom() : (outVal || D.opaque([], 'Object', loc)) };
      }
      return { state, value: D.opaque([], 'Object', loc) };
    }
    if (ctorValue && (isNonCallableValue(state, ctorValue) ||
        (ctorValue.kind === D.V.OBJECT && ctorValue.objId === 'builtin:Function.prototype'))) {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state, value: D.bottom() };
    }
    const effectiveNewTarget = newTargetVal || origCtorValue;
    // Wave 12b: record every `new X(...)` as a call site too.
    // Consumers (fetch-trace, csp-derive) filter trace.calls
    // by callee name — `new WebSocket(...)`, `new Function(...)`,
    // etc. need to appear there alongside plain calls.
    // Synthesize a minimal instr shape so recordCallSite
    // produces a consistent record: the ctor's name goes into
    // `calleeName` (matching the legacy engine's flat-callable
    // view).
    const ctorBuiltin = TDB.builtinNameOf(ctx.typeDB, ctorValue);
    const newInstr = {
      _id: instr._id,
      calleeName: (instr.op === OP.NEW && instr.calleeName) ? instr.calleeName : ctorBuiltin,
      methodName: null,
      thisArg: null,
      args: instr.args,
      spreadAt: instr.spreadAt,
    };
    recordCallSite(ctx, newInstr, ctorValue, null, effectiveArgs, loc, state, true);
    recordStringLiteralArgs(ctx, newInstr, ctorValue, null, effectiveArgs, loc);
    // `new Function(…, body)` with a body that was not a literal.
    noteCodeFromData(ctx, ctorValue, effectiveArgs, loc);
  
    // Classify constructor sinks (`new Function("a", h)`, `new Worker(h)`, etc.).
    maybeEmitSinkFlowForCall(ctx, newInstr, null, effectiveArgs, loc, ctorValue, true);

    // ECMA-262 §20.2.1.1.1 (`CreateDynamicFunction`): compile concrete
    // `new Function(...)` / `new AsyncFunction(...)` / `new GeneratorFunction(...)`
    // / `new AsyncGeneratorFunction(...)` directly into IR closures.
    const dynFnRes = tryCompileDynamicFunction(ctx, ctorValue, effectiveArgs, loc);
    if (dynFnRes) {
      if (dynFnRes.syntaxError) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'SyntaxError', loc), loc);
        return { state, value: D.bottom() };
      }
      return { state, value: dynFnRes.value };
    }
  
    // Proxy `construct` trap (`new proxy(...args)`):
    if (ctorValue && ctorValue.kind === D.V.OBJECT && ctorValue.objId) {
      const pCell = D.overlayGet(state.heap, ctorValue.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, ctorValue, 'construct');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (chain.revoked) state = markMayThrow(state);
        state = D.freezeState(state);
        let outState = null;
        let outVal = null;
        for (const tr of chain.traps) {
          const argArr = allocArrayFromValues(ctx, state, instr, 'pc', effectiveArgs, effectiveArgs.length, loc);
          const r = await invokeCalleeValue(
            ctx, argArr.state, instr, tr.trap, tr.handler,
            [tr.target, argArr.ref, effectiveNewTarget], loc
          );
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
        for (const tgt of chain.targets) {
          const r2 = await applyConstructValue(ctx, state, instr, tgt, effectiveArgs, loc, effectiveNewTarget);
          outState = outState ? D.joinStates(outState, r2.state, ctx.typeDB) : r2.state;
          outVal = outVal ? D.join(outVal, r2.value, ctx.typeDB) : r2.value;
        }
        if (outState) {
          return { state: outState, value: outVal || D.opaque([], 'Object', loc) };
        }
        return { state, value: D.opaque([], 'Object', loc) };
      }
    }

    // Builtin `new ArrayBuffer(byteLength)` / `new SharedArrayBuffer(byteLength)`.
    if (ctorBuiltin === 'ArrayBuffer' || ctorBuiltin === 'SharedArrayBuffer') {
      const lenArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const idx = classifyToIndex(lenArg);
      if (idx.kind === 'throw') {
        state = markDefiniteThrow(ctx, state, D.opaque([], idx.errType, loc), loc);
        return { state, value: D.bottom() };
      }
      if (idx.kind === 'unknown' ? idx.mayThrow : idx.large) {
        state = markMayThrow(state);
      }
      const byteLenVal = idx.kind === 'exact'
        ? D.withFormula(D.concrete(idx.value, 'number', loc), SMT.mkConst(idx.value))
        : D.interval(0, Infinity, loc, undefined, true);
      const abId = siteObjId(ctx, state, instr, 'ab');
      const abCell = Object.freeze({
        kind: 'ArrayBuffer',
        fields: Object.freeze({ byteLength: byteLenVal }),
        typeName: ctorBuiltin,
        origin: loc,
      });
      state = writeHeapCell(state, abId, abCell);
      return { state, value: D.objectRef(abId, ctorBuiltin, loc) };
    }

    // Builtin TypedArrays (`new Uint8Array(...)`, `new Int32Array(...)`, etc.).
    if (ctorBuiltin && hasOwn(TYPED_ARRAY_BPE, ctorBuiltin)) {
      const bpe = TYPED_ARRAY_BPE[ctorBuiltin];
      const arg0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const taId = siteObjId(ctx, state, instr, 'ta');
      const fields = Object.create(null);
      const taMeta = Object.create(null);
      fields.BYTES_PER_ELEMENT = D.concrete(bpe, 'number', loc);
      let elemLen = null;
      let bufRef = null;
      let byteOffset = D.concrete(0, 'number', loc);
      let taLabels = D.EMPTY_LABELS;
      let taIds = [];
      if (!arg0 || (arg0.kind === D.V.CONCRETE && arg0.value === undefined)) {
        elemLen = 0;
      } else if (arg0.kind === D.V.OBJECT && arg0.objId) {
        const ac = D.overlayGet(state.heap, arg0.objId);
        if (ac && (ac.kind === 'ArrayBuffer' || arg0.typeName === 'ArrayBuffer' || arg0.typeName === 'SharedArrayBuffer')) {
          bufRef = arg0;
          const offArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
          const lenArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
          const offRes = classifyToIndex(offArg);
          if (offRes.kind === 'throw') {
            state = markDefiniteThrow(ctx, state, D.opaque([], offRes.errType, loc), loc);
            return { state, value: D.bottom() };
          }
          if (offRes.kind === 'unknown' ? offRes.mayThrow : offRes.large) {
            state = markMayThrow(state);
          }
          const bufByteLen = (ac.fields && ac.fields.byteLength && ac.fields.byteLength.kind === D.V.CONCRETE &&
            typeof ac.fields.byteLength.value === 'number') ? ac.fields.byteLength.value : null;
          if (offRes.kind === 'exact') {
            if (offRes.value % bpe !== 0 || (bufByteLen !== null && offRes.value > bufByteLen)) {
              state = markDefiniteThrow(ctx, state, D.opaque([], 'RangeError', loc), loc);
              return { state, value: D.bottom() };
            }
            byteOffset = D.concrete(offRes.value, 'number', loc);
          } else {
            byteOffset = D.interval(0, Infinity, loc, undefined, true);
          }
          const hasLenArg = !!(lenArg && lenArg.kind !== D.V.BOTTOM &&
            !(lenArg.kind === D.V.CONCRETE && lenArg.value === undefined));
          if (hasLenArg) {
            const lenRes = classifyToIndex(lenArg);
            if (lenRes.kind === 'throw') {
              state = markDefiniteThrow(ctx, state, D.opaque([], lenRes.errType, loc), loc);
              return { state, value: D.bottom() };
            }
            if (lenRes.kind === 'unknown' ? lenRes.mayThrow : lenRes.large) {
              state = markMayThrow(state);
            }
            if (lenRes.kind === 'exact') {
              if (offRes.kind === 'exact' && bufByteLen !== null &&
                  offRes.value + lenRes.value * bpe > bufByteLen) {
                state = markDefiniteThrow(ctx, state, D.opaque([], 'RangeError', loc), loc);
                return { state, value: D.bottom() };
              }
              elemLen = lenRes.value;
            }
          } else if (offRes.kind === 'exact' && bufByteLen !== null) {
            if ((bufByteLen - offRes.value) % bpe !== 0) {
              state = markDefiniteThrow(ctx, state, D.opaque([], 'RangeError', loc), loc);
              return { state, value: D.bottom() };
            }
            elemLen = (bufByteLen - offRes.value) / bpe;
          }
          const isBigIntTa = ctorBuiltin === 'BigInt64Array' || ctorBuiltin === 'BigUint64Array';
          const zeroElem = isBigIntTa ? D.concrete(0n, 'bigint', loc) : D.concrete(0, 'number', loc);
          const acAny = D.cellMeta(ac, 'any');
          taMeta.any = acAny ? D.join(acAny, zeroElem) : zeroElem;
        } else if (ac && (isArrayCell(arg0, ac) || ac.kind === 'TypedArray')) {
          const info = inspectArrayCell(ac);
          let srcBackingAny = null;
          if (ac.kind === 'TypedArray' && ac.fields && ac.fields.buffer &&
              ac.fields.buffer.kind === D.V.OBJECT && ac.fields.buffer.objId) {
            const sbc = D.overlayGet(state.heap, ac.fields.buffer.objId);
            if (sbc && sbc.kind === 'ArrayBuffer') srcBackingAny = D.cellMeta(sbc, 'any') || null;
          }
          const taSpec = { typeName: ctorBuiltin };
          if (info.exactLen !== null) {
            elemLen = info.exactLen;
            for (let i = 0; i < info.exactLen; i++) {
              const ev = hasOwn(info.fields, String(i)) ? unwrapPromiseValue(info.fields[String(i)]) : D.concrete(0, 'number', loc);
              fields[String(i)] = (ev && ev.kind === D.V.CONCRETE && typeof ev.value === 'number')
                ? ev
                : (ev && ev.kind === D.V.CONCRETE
                  ? D.concrete(Number(ev.value) || 0, 'number', loc, ev.labels)
                  : (ev ? coerceTypedArrayWriteVal(taSpec, ev, loc) : D.concrete(0, 'number', loc)));
            }
          } else if (info.joinedElems) {
            taMeta.any = coerceTypedArrayWriteVal(taSpec, info.joinedElems, loc);
          }
          if (srcBackingAny) {
            const cSrc = coerceTypedArrayWriteVal(taSpec, srcBackingAny, loc);
            taMeta.any = taMeta.any ? D.join(taMeta.any, cSrc) : cSrc;
          }
          if (arg0.labels && arg0.labels.size > 0) taLabels = mergeLabelSets(taLabels, arg0.labels);
        } else {
          state = markMayThrow(state);
          const reached = collectReachableHeapTaint(state, [arg0]);
          if (reached.labels.size > 0) {
            taLabels = mergeLabelSets(taLabels, reached.labels);
            taIds = reached.chainIds.slice();
            taMeta.any = D.opaque(taIds, 'Number', loc, taLabels);
          }
        }
      } else {
        const idx = classifyToIndex(arg0);
        if (idx.kind === 'throw') {
          state = markDefiniteThrow(ctx, state, D.opaque([], idx.errType, loc), loc);
          return { state, value: D.bottom() };
        }
        if (idx.kind === 'exact') {
          elemLen = idx.value;
          if (idx.large) state = markMayThrow(state);
          const isBigIntTa = ctorBuiltin === 'BigInt64Array' || ctorBuiltin === 'BigUint64Array';
          taMeta.any = isBigIntTa ? D.concrete(0n, 'bigint', loc) : D.concrete(0, 'number', loc);
        } else {
          if (idx.mayThrow) state = markMayThrow(state);
          if (arg0.labels && arg0.labels.size > 0) {
            taLabels = mergeLabelSets(taLabels, arg0.labels);
            if (arg0.assumptionIds) taIds = arg0.assumptionIds.slice();
            taMeta.any = D.opaque(taIds, 'Number', loc, taLabels);
          }
        }
      }
      const lenVal = elemLen !== null
        ? D.withFormula(D.concrete(elemLen, 'number', loc), SMT.mkConst(elemLen))
        : D.interval(0, Infinity, loc, undefined, true);
      const byteLenVal = elemLen !== null
        ? D.withFormula(D.concrete(elemLen * bpe, 'number', loc), SMT.mkConst(elemLen * bpe))
        : D.interval(0, Infinity, loc, undefined, true);
      if (!bufRef) {
        let abAny = taMeta.any || null;
        for (const fk in fields) {
          if (!/^\d+$/.test(fk)) continue;
          const fv = fields[fk];
          if (fv && fv.labels && fv.labels.size > 0) {
            abAny = abAny ? D.join(abAny, fv) : fv;
          }
        }
        const abId = siteObjId(ctx, state, instr, 'tab');
        const abCellObj = {
          kind: 'ArrayBuffer',
          fields: Object.freeze({ byteLength: byteLenVal }),
          typeName: 'ArrayBuffer',
          origin: loc,
        };
        if (abAny) {
          abCellObj.meta = Object.freeze({
            any: abAny,
            writer: D.concrete(taId, 'string', loc),
          });
        }
        state = writeHeapCell(state, abId, Object.freeze(abCellObj));
        bufRef = D.objectRef(abId, 'ArrayBuffer', loc, taLabels);
      }
      fields.length = lenVal;
      fields.byteLength = byteLenVal;
      fields.byteOffset = byteOffset;
      fields.buffer = bufRef;
      const taCellObj = {
        kind: 'TypedArray',
        fields: Object.freeze(fields),
        typeName: ctorBuiltin,
        origin: loc,
      };
      if (Object.keys(taMeta).length > 0) taCellObj.meta = Object.freeze(taMeta);
      const taCell = Object.freeze(taCellObj);
      state = writeHeapCell(state, taId, taCell);
      let taRef = D.objectRef(taId, ctorBuiltin, loc, taLabels);
      if (taIds.length > 0) taRef = D.withAssumptionIds(taRef, taIds);
      return { state, value: taRef };
    }

    // Builtin `new DataView(buffer, byteOffset?, byteLength?)`.
    if (ctorBuiltin === 'DataView') {
      const bufArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const offArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const lenArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
      const isDefNonArrayBuffer = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return true;
        if (v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL ||
            v.kind === D.V.STR_PATTERN || v.kind === D.V.CLOSURE || v.kind === D.V.ONE_OF) {
          return true;
        }
        if (v.kind === D.V.OPAQUE) {
          return !!(v.typeName && v.typeName !== 'ArrayBuffer' && v.typeName !== 'SharedArrayBuffer');
        }
        if (v.kind === D.V.OBJECT && v.objId) {
          const bc = D.overlayGet(state.heap, v.objId);
          if (bc && bc.kind !== 'ArrayBuffer' && bc.kind !== 'Proxy' &&
              v.typeName !== 'ArrayBuffer' && v.typeName !== 'SharedArrayBuffer') {
            return true;
          }
        }
        return false;
      };
      const bufVars = bufArg ? D.disjunctVariants(bufArg) : [];
      if (bufVars.length === 0 || bufVars.every(isDefNonArrayBuffer)) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
      if (bufVars.some(v => isDefNonArrayBuffer(v) || v.kind === D.V.TOP ||
          (v.kind === D.V.OPAQUE && !v.typeName) ||
          (v.kind === D.V.OBJECT && v.objId && D.overlayGet(state.heap, v.objId)?.kind === 'Proxy'))) {
        state = markMayThrow(state);
      }
      const offRes = classifyToIndex(offArg);
      if (offRes.kind === 'throw') {
        state = markDefiniteThrow(ctx, state, D.opaque([], offRes.errType, loc), loc);
        return { state, value: D.bottom() };
      }
      if (offRes.kind === 'unknown' ? offRes.mayThrow : offRes.large) {
        state = markMayThrow(state);
      }
      let bufByteLen = null;
      if (bufVars.length === 1 && bufArg && bufArg.kind === D.V.OBJECT && bufArg.objId) {
        const bc = D.overlayGet(state.heap, bufArg.objId);
        if (bc && bc.kind === 'ArrayBuffer' && bc.fields && bc.fields.byteLength &&
            bc.fields.byteLength.kind === D.V.CONCRETE && typeof bc.fields.byteLength.value === 'number') {
          bufByteLen = bc.fields.byteLength.value;
        }
      }
      if (offRes.kind === 'exact' && bufByteLen !== null && offRes.value > bufByteLen) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'RangeError', loc), loc);
        return { state, value: D.bottom() };
      }
      const hasLenArg = !!(lenArg && lenArg.kind !== D.V.BOTTOM &&
        !(lenArg.kind === D.V.CONCRETE && lenArg.value === undefined));
      let byteLenVal = D.interval(0, Infinity, loc, undefined, true);
      if (hasLenArg) {
        const lenRes = classifyToIndex(lenArg);
        if (lenRes.kind === 'throw') {
          state = markDefiniteThrow(ctx, state, D.opaque([], lenRes.errType, loc), loc);
          return { state, value: D.bottom() };
        }
        if (lenRes.kind === 'unknown' ? lenRes.mayThrow : lenRes.large) {
          state = markMayThrow(state);
        }
        if (lenRes.kind === 'exact') {
          if (offRes.kind === 'exact' && bufByteLen !== null &&
              offRes.value + lenRes.value > bufByteLen) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'RangeError', loc), loc);
            return { state, value: D.bottom() };
          }
          byteLenVal = D.concrete(lenRes.value, 'number', loc);
        }
      } else if (offRes.kind === 'exact' && bufByteLen !== null) {
        byteLenVal = D.concrete(bufByteLen - offRes.value, 'number', loc);
      }
      const dvId = siteObjId(ctx, state, instr, 'dv');
      const dvCell = Object.freeze({
        kind: 'DataView',
        fields: Object.freeze({
          buffer: bufArg || D.opaque([], 'ArrayBuffer', loc),
          byteOffset: offRes.kind === 'exact'
            ? D.concrete(offRes.value, 'number', loc)
            : D.interval(0, Infinity, loc, undefined, true),
          byteLength: byteLenVal,
        }),
        typeName: 'DataView',
        origin: loc,
      });
      state = writeHeapCell(state, dvId, dvCell);
      return { state, value: D.objectRef(dvId, 'DataView', loc, bufArg && bufArg.labels) };
    }

    // Builtin `new Object(val?)` (ECMA-262 §20.1.1.1).
    if (ctorBuiltin === 'Object') {
      const allocEmptyObj = () => {
        const oid = siteObjId(ctx, state, instr, 'nobj');
        const cell = Object.freeze({
          kind: 'Object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Object',
          origin: loc,
        });
        state = writeHeapCell(state, oid, cell);
        return D.objectRef(oid, 'Object', loc);
      };
      if (effectiveArgs.length === 0) {
        return { state, value: allocEmptyObj() };
      }
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: allocEmptyObj() };
      }
      const variants = D.disjunctVariants(arg);
      let acc = null;
      let emptyRef = null;
      for (let i = 0; i < variants.length; i++) {
        const v = variants[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        const boxPrimitive = (boxKind, srcVal) => {
          const bid = siteObjId(ctx, state, instr, 'box_' + boxKind);
          const bFields = Object.create(null);
          let bNonEnum = null;
          let bMeta = null;
          if (boxKind === 'String') {
            if (srcVal && srcVal.kind === D.V.CONCRETE && typeof srcVal.value === 'string') {
              for (let si = 0; si < srcVal.value.length; si++) {
                bFields[String(si)] = D.concrete(srcVal.value[si], 'string', loc, srcVal.labels);
              }
              bFields.length = D.concrete(srcVal.value.length, 'number', loc);
              bNonEnum = D.freezeSet(['length']);
            } else {
              bFields.length = D.interval(0, Infinity, loc, undefined, true);
              bNonEnum = D.freezeSet(['length']);
              bMeta = Object.freeze({
                any: D.opaque((srcVal && srcVal.assumptionIds) || [], 'String', loc, srcVal && srcVal.labels),
                widened: D.concrete(true, 'boolean', loc),
              });
            }
          }
          const cellObj = {
            kind: boxKind,
            fields: Object.freeze(bFields),
            proto: 'builtin:' + boxKind + '.prototype',
            typeName: boxKind,
            origin: loc,
          };
          if (bNonEnum) cellObj.nonEnum = bNonEnum;
          if (bMeta) cellObj.meta = bMeta;
          state = writeHeapCell(state, bid, Object.freeze(cellObj));
          return D.objectRef(bid, boxKind, loc, srcVal && srcVal.labels);
        };
        let out;
        if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) {
          if (!emptyRef) emptyRef = allocEmptyObj();
          out = emptyRef;
        } else if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
                   v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
          out = v;
        } else if (v.kind === D.V.OPAQUE && v.typeName &&
                   v.typeName !== 'String' && v.typeName !== 'Number' &&
                   v.typeName !== 'Boolean' && v.typeName !== 'BigInt' && v.typeName !== 'Symbol') {
          out = v;
        } else if (v.kind === D.V.OPAQUE && !v.typeName && (v.jsonDecoded || v.jsonOrProto)) {
          const base = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
          if (v.jsonDecoded) {
            out = Object.freeze(Object.assign({}, base, { jsonDecoded: true }));
          } else if (!v.typeNames || v.typeNames.size === 0 || v.typeNames.has('Function')) {
            const objJp = Object.freeze(Object.assign({}, base, { jsonOrProto: true }));
            const fnJp = Object.freeze(Object.assign({}, D.opaque(v.assumptionIds || [], 'Function', loc, v.labels), { jsonOrProto: true }));
            out = D.disjunct([objJp, fnJp], loc);
          } else {
            out = Object.freeze(Object.assign({}, base, { jsonOrProto: true }));
          }
        } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          let oneAcc = null;
          let seenStr = false, seenNum = false, seenBool = false, seenNullish = false, seenOther = false;
          for (let oi = 0; oi < v.values.length; oi++) {
            const x = v.values[oi];
            if (x === null || x === undefined) seenNullish = true;
            else if (typeof x === 'string') seenStr = true;
            else if (typeof x === 'number') seenNum = true;
            else if (typeof x === 'boolean') seenBool = true;
            else seenOther = true;
          }
          if (seenNullish) { if (!emptyRef) emptyRef = allocEmptyObj(); oneAcc = oneAcc ? D.join(oneAcc, emptyRef, ctx.typeDB) : emptyRef; }
          if (seenStr) { const b = boxPrimitive('String', v); oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b; }
          if (seenNum) { const b = boxPrimitive('Number', v); oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b; }
          if (seenBool) { const b = boxPrimitive('Boolean', v); oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b; }
          if (seenOther || !oneAcc) { const b = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels); oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b; }
          out = oneAcc;
        } else {
          let boxKind = null;
          if (v.kind === D.V.CONCRETE) {
            if (typeof v.value === 'string') boxKind = 'String';
            else if (typeof v.value === 'number') boxKind = 'Number';
            else if (typeof v.value === 'boolean') boxKind = 'Boolean';
          } else if (v.kind === D.V.INTERVAL) boxKind = 'Number';
          else if (v.kind === D.V.STR_PATTERN) boxKind = 'String';
          else if (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean')) boxKind = v.typeName;
          out = boxKind ? boxPrimitive(boxKind, v) : D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
        }
        acc = acc ? D.join(acc, out, ctx.typeDB) : out;
      }
      return { state, value: acc || allocEmptyObj() };
    }

    // Builtin `new String(val?)` (ECMA-262 §22.1.1.1): returns a String Exotic
    // Object (`typeof === "object"`, `instanceof String === true`) carrying its
    // boxed `[[StringData]]` primitive in `meta.primitiveValue`.
    if (ctorBuiltin === 'String') {
      let primVal;
      if (effectiveArgs.length === 0) {
        primVal = D.withFormula(D.concrete('', 'string', loc), SMT.mkConst(''));
      } else {
        const rawArg = unwrapPromiseValue(effectiveArgs[0]);
        const isSym = (v) => !!(v && v.kind === D.V.OPAQUE && v.typeName === 'Symbol');
        if (isSym(rawArg)) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        let coerced = rawArg;
        if (coerced && (coerced.kind === D.V.OBJECT || coerced.kind === D.V.DISJUNCT)) {
          const cr = await coerceObjectToPrimitive(ctx, state, instr, coerced, 'string', loc);
          state = cr.state;
          if (cr.threw || D.isDefiniteThrow(state)) {
            return { state, value: D.bottom() };
          }
          if (cr.value && cr.value.kind !== D.V.BOTTOM) coerced = cr.value;
        }
        if (isSym(coerced)) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (coerced && coerced.kind === D.V.CONCRETE) {
          const s = String(coerced.value);
          primVal = D.withFormula(D.concrete(s, 'string', loc, coerced.labels), SMT.mkConst(s));
          if (coerced.assumptionIds && coerced.assumptionIds.length > 0) {
            primVal = D.withAssumptionIds(primVal, coerced.assumptionIds);
          }
          if (coerced.sanitizedFor) primVal = D.withSanitizedFor(primVal, coerced.sanitizedFor);
        } else if (coerced && coerced.kind === D.V.OPAQUE && coerced.typeName === 'String') {
          primVal = coerced;
        } else if (coerced && coerced.kind === D.V.STR_PATTERN) {
          primVal = coerced;
        } else {
          const reached = collectReachableHeapTaint(state, coerced ? [coerced] : []);
          primVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        }
      }
      const oid = siteObjId(ctx, state, instr, 'nstr');
      const fields = Object.create(null);
      if (primVal && primVal.kind === D.V.CONCRETE && typeof primVal.value === 'string') {
        fields.length = D.concrete(primVal.value.length, 'number', loc);
        if (primVal.value.length <= 256) {
          for (let ci = 0; ci < primVal.value.length; ci++) {
            fields[String(ci)] = D.concrete(primVal.value[ci], 'string', loc, primVal.labels);
          }
        }
      } else {
        fields.length = D.interval(0, Infinity, loc, undefined, true);
      }
      const meta = Object.create(null);
      meta.primitiveValue = primVal;
      const cell = Object.freeze({
        kind: 'Object',
        fields: Object.freeze(fields),
        meta: Object.freeze(meta),
        typeName: 'String',
        builtinBase: 'String',
        proto: 'builtin:String.prototype',
        origin: loc,
      });
      state = writeHeapCell(state, oid, cell);
      return { state, value: D.objectRef(oid, 'String', loc) };
    }

    // Builtin `new Array(...)`.
    if (ctorBuiltin === 'Array') {
      const spreadTail = getSpreadTail(effectiveArgs);
      if (spreadTail) {
        state = markMayThrow(state);
        const objId = siteObjId(ctx, state, instr, 'na');
        const fields = Object.create(null);
        for (let i = 0; i < spreadTail.tailStart && i < effectiveArgs.length; i++) {
          fields[String(i)] = effectiveArgs[i];
        }
        fields.length = D.interval(spreadTail.minLen, Infinity, loc, undefined, true);
        const anyVal = D.join(spreadTail.tail, D.concrete(undefined, undefined, loc));
        const cell = Object.freeze({
          kind: 'Array',
          fields: Object.freeze(fields),
          meta: Object.freeze({ widened: D.concrete(true, 'boolean', loc), any: anyVal }),
          typeName: 'Array',
          origin: loc,
        });
        state = writeHeapCell(state, objId, cell);
        return { state, value: D.objectRef(objId, 'Array', loc) };
      }
      if (effectiveArgs.length === 1) {
        const a0 = effectiveArgs[0];
        const vars = a0 ? D.disjunctVariants(a0) : [];
        let allInvalidNum = vars.length > 0;
        let allValidExactLen = vars.length > 0;
        let singleExactLen = null;
        let anyPossibleNum = false;
        let anyPossibleElem = false;
        let anyMayThrow = false;
        let elemJoined = null;
        let lenLo = Infinity;
        let lenHi = 0;
        for (let i = 0; i < vars.length; i++) {
          const v = vars[i];
          if (!v || v.kind === D.V.BOTTOM) continue;
          if (v.kind === D.V.CONCRETE && typeof v.value === 'number') {
            anyPossibleNum = true;
            if (Number.isInteger(v.value) && v.value >= 0 && v.value <= 0xFFFFFFFF) {
              allInvalidNum = false;
              if (singleExactLen === null) singleExactLen = v.value;
              else if (singleExactLen !== v.value) allValidExactLen = false;
              if (v.value < lenLo) lenLo = v.value;
              if (v.value > lenHi) lenHi = v.value;
            } else {
              allValidExactLen = false;
              anyMayThrow = true;
            }
          } else if (v.kind === D.V.INTERVAL) {
            anyPossibleNum = true;
            allValidExactLen = false;
            if (v.hi < 0 || v.lo > 0xFFFFFFFF) {
              anyMayThrow = true;
            } else {
              allInvalidNum = false;
              if (!v.isInt || v.lo < 0 || v.hi > 0xFFFFFFFF) anyMayThrow = true;
              const lo = Math.max(0, Math.floor(v.lo));
              const hi = Math.min(0xFFFFFFFF, Math.ceil(v.hi));
              if (lo < lenLo) lenLo = lo;
              if (hi > lenHi) lenHi = hi;
            }
          } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
            allValidExactLen = false;
            let allBad = true;
            for (let j = 0; j < v.values.length; j++) {
              const x = v.values[j];
              if (typeof x === 'number') {
                anyPossibleNum = true;
                if (Number.isInteger(x) && x >= 0 && x <= 0xFFFFFFFF) {
                  allBad = false;
                  if (x < lenLo) lenLo = x;
                  if (x > lenHi) lenHi = x;
                } else {
                  anyMayThrow = true;
                }
              } else {
                allBad = false;
                anyPossibleElem = true;
                const cv = D.concrete(x, undefined, loc, v.labels);
                elemJoined = elemJoined ? D.join(elemJoined, cv) : cv;
                if (1 < lenLo) lenLo = 1;
                if (1 > lenHi) lenHi = 1;
              }
            }
            if (!allBad) allInvalidNum = false;
          } else if (v.kind === D.V.TOP || (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Number'))) {
            allInvalidNum = false;
            allValidExactLen = false;
            anyPossibleNum = true;
            anyMayThrow = true;
            lenLo = 0;
            lenHi = 0xFFFFFFFF;
            if (v.kind === D.V.TOP || !v.typeName) {
              anyPossibleElem = true;
              elemJoined = elemJoined ? D.join(elemJoined, v) : v;
            }
          } else {
            // Provably non-number (String, Boolean, Object, Closure, Symbol, BigInt, null, undefined, STR_PATTERN)
            allInvalidNum = false;
            allValidExactLen = false;
            anyPossibleElem = true;
            elemJoined = elemJoined ? D.join(elemJoined, v) : v;
            if (1 < lenLo) lenLo = 1;
            if (1 > lenHi) lenHi = 1;
          }
        }
        if (allInvalidNum) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'RangeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (allValidExactLen && singleExactLen !== null) {
          const res = allocArrayFromValues(ctx, state, instr, 'na', [], singleExactLen, loc);
          return { state: res.state, value: res.ref };
        }
        if (anyPossibleNum) {
          if (anyMayThrow) state = markMayThrow(state);
          const objId = siteObjId(ctx, state, instr, 'na');
          const fields = Object.create(null);
          const undef = D.concrete(undefined, undefined, loc);
          const anyVal = anyPossibleElem && elemJoined ? D.join(elemJoined, undef) : undef;
          fields.length = D.interval(lenLo === Infinity ? 0 : lenLo, lenHi === 0 ? 0xFFFFFFFF : lenHi, loc, undefined, true);
          const naMeta = { widened: D.concrete(true, 'boolean', loc), any: anyVal };
          if (lenHi > 0 || lenLo === Infinity) {
            naMeta.hasHoles = D.concrete(true, 'boolean', loc);
          }
          const cellObj = {
            kind: 'Array',
            fields: Object.freeze(fields),
            meta: Object.freeze(naMeta),
            typeName: 'Array',
            origin: loc,
          };
          state = writeHeapCell(state, objId, Object.freeze(cellObj));
          return { state, value: D.objectRef(objId, 'Array', loc) };
        }
      }
      const res = allocArrayFromValues(ctx, state, instr, 'na', effectiveArgs, effectiveArgs.length, loc);
      return { state: res.state, value: res.ref };
    }
  
    // Builtin `new Map(entries?)` / `new WeakMap(entries?)`.
    if (ctorBuiltin === 'Map' || ctorBuiltin === 'WeakMap') {
      const kind = ctorBuiltin;
      const isWeak = kind === 'WeakMap';
      const objId = siteObjId(ctx, state, instr, isWeak ? 'nwm' : 'nm');
      const entries = Object.create(null);
      const meta = Object.create(null);
      let maybeAbsent = null;
      let definiteThrow = false;
      const addEntry = (ek, ev, isMaybe) => {
        if (isWeak) {
          const kVal = unwrapPromiseValue(ek);
          const kVars = kVal ? D.disjunctVariants(kVal) : [D.concrete(undefined, undefined, loc)];
          const multiK = isMaybe || kVars.length > 1;
          let allBadKey = kVars.length > 0;
          for (let ki = 0; ki < kVars.length; ki++) {
            const kv = kVars[ki];
            if (isPrimWeakKey(kv)) {
              state = markMayThrow(state);
              continue;
            }
            allBadKey = false;
            if (kv.kind === D.V.TOP || (kv.kind === D.V.OPAQUE && !kv.typeName)) {
              state = markMayThrow(state);
            }
            const slot = weakKeyForValue(kv);
            if (slot) {
              if (multiK) {
                entries[slot] = entries[slot] ? D.join(entries[slot], ev) : ev;
                if (!maybeAbsent) maybeAbsent = new Set();
                maybeAbsent.add(slot);
              } else {
                entries[slot] = ev;
                if (maybeAbsent) maybeAbsent.delete(slot);
              }
            } else {
              meta.any = meta.any ? D.join(meta.any, ev) : ev;
              meta.anyKeys = meta.anyKeys ? D.join(meta.anyKeys, kv) : kv;
            }
          }
          if (allBadKey && !isMaybe) definiteThrow = true;
          if (ek) meta.keys = meta.keys ? D.join(meta.keys, ek) : ek;
          return;
        }
        const slot = mapKeyForValue(ek);
        if (slot) {
          if (isMaybe) {
            entries[slot] = entries[slot] ? D.join(entries[slot], ev) : ev;
            if (!maybeAbsent) maybeAbsent = new Set();
            maybeAbsent.add(slot);
          } else {
            entries[slot] = ev;
            if (maybeAbsent) maybeAbsent.delete(slot);
          }
        } else {
          meta.any = meta.any ? D.join(meta.any, ev) : ev;
          const ak = ek || D.top(loc);
          meta.anyKeys = meta.anyKeys ? D.join(meta.anyKeys, ak) : ak;
        }
        if (ek) meta.keys = meta.keys ? D.join(meta.keys, ek) : ek;
      };
      const isDefNonObjectEntry = (pv) => !!(pv && (
        (pv.kind === D.V.CONCRETE && (pv.value === null || typeof pv.value !== 'object')) ||
        pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN ||
        (pv.kind === D.V.ONE_OF && Array.isArray(pv.values) && pv.values.length > 0) ||
        (pv.kind === D.V.OPAQUE && (
          pv.typeName === 'String' || pv.typeName === 'Number' ||
          pv.typeName === 'Boolean' || pv.typeName === 'BigInt' || pv.typeName === 'Symbol'
        ))
      ));
      const absorbPairValue = (entry, isMaybe) => {
        if (!entry || entry.kind === D.V.BOTTOM) return;
        const pVars = D.disjunctVariants(entry);
        const multiP = isMaybe || pVars.length > 1;
        let allBadEntry = pVars.length > 0;
        for (let pi = 0; pi < pVars.length; pi++) {
          let pv = pVars[pi];
          if (isDefNonObjectEntry(pv)) {
            state = markMayThrow(state);
            continue;
          }
          allBadEntry = false;
          if (!pv || pv.kind !== D.V.OBJECT || !pv.objId) {
            if (pv && (pv.kind === D.V.TOP || (pv.kind === D.V.OPAQUE && !pv.typeName))) {
              state = markMayThrow(state);
            }
            const reached = collectReachableHeapTaint(state, [pv]);
            if (reached.labels.size > 0 || (pv && pv.kind !== D.V.CONCRETE)) {
              const unk = D.opaque(reached.chainIds, null, loc, reached.labels);
              meta.any = meta.any ? D.join(meta.any, unk) : unk;
              meta.anyKeys = D.top(loc);
            }
            continue;
          }
          let ec = D.overlayGet(state.heap, pv.objId);
          if (ec && ec.kind === 'Proxy') {
            const ch = resolveProxyChain(state, pv, null);
            if (ch.revoked) state = markMayThrow(state);
            const tMulti = multiP || ch.targets.length > 1;
            for (let ti = 0; ti < ch.targets.length; ti++) {
              const pt = ch.targets[ti];
              const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
              if (ptc && ptc.fields) {
                addEntry(ptc.fields['0'], ptc.fields['1'] || D.concrete(undefined, undefined, loc), tMulti);
              }
            }
            continue;
          }
          if (ec && ec.fields) {
            addEntry(ec.fields['0'], ec.fields['1'] || D.concrete(undefined, undefined, loc), multiP);
          }
        }
        if (allBadEntry && !isMaybe) definiteThrow = true;
      };
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const initVars = initArg ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      let validInitCount = 0;
      let invalidInitCount = 0;
      for (let vi = 0; vi < initVars.length; vi++) {
        const iv = initVars[vi];
        if (!iv || iv.kind === D.V.BOTTOM || (iv.kind === D.V.CONCRETE && iv.value == null)) {
          validInitCount++;
          continue;
        }
        if (iv.kind === D.V.CONCRETE && typeof iv.value === 'string') {
          if (iv.value.length === 0) {
            validInitCount++;
          } else {
            state = markMayThrow(state);
            invalidInitCount++;
          }
          continue;
        }
        if (isDefinitelyNonIterablePrim(iv, false)) {
          state = markMayThrow(state);
          invalidInitCount++;
          continue;
        }
        validInitCount++;
        const web = collectWebPairEntries(ctx, state, iv, loc);
        if (web) {
          const wc = (iv.kind === D.V.OBJECT && iv.objId) ? D.overlayGet(state.heap, iv.objId) : null;
          for (let wi = 0; wi < web.entries.length; wi++) {
            const ent = web.entries[wi];
            const kName = (ent.key && ent.key.kind === D.V.CONCRETE && typeof ent.key.value === 'string') ? ent.key.value : null;
            const entMaybe = multiInit || !!(wc && kName && wc.maybeAbsentEntries && wc.maybeAbsentEntries.has(kName));
            addEntry(ent.key, ent.val, entMaybe);
          }
          if (web.hasTainted) {
            const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
            meta.any = meta.any ? D.join(meta.any, tv) : tv;
            meta.anyKeys = meta.anyKeys ? D.join(meta.anyKeys, tv) : tv;
            meta.keys = meta.keys ? D.join(meta.keys, tv) : tv;
          }
          const wcAny = wc ? D.cellMeta(wc, 'any') : null;
          if (wcAny) {
            meta.any = meta.any ? D.join(meta.any, wcAny) : wcAny;
            meta.anyKeys = D.top(loc);
          }
          continue;
        }
        if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && ic.kind === 'Map') {
            if (ic.entries) {
              for (const k in ic.entries) {
                if (isWeak && !k.startsWith('obj:') && !k.startsWith('fn:') && !k.startsWith('sym:') && !k.startsWith('jd:')) {
                  state = markMayThrow(state);
                  if (!multiInit && !(ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k))) {
                    definiteThrow = true;
                  }
                  continue;
                }
                entries[k] = entries[k] ? D.join(entries[k], ic.entries[k]) : ic.entries[k];
                if (k.startsWith('jd:')) {
                  const jdk = D.cellMeta(ic, 'jdKey:' + k);
                  if (jdk) meta['jdKey:' + k] = meta['jdKey:' + k] ? D.join(meta['jdKey:' + k], jdk) : jdk;
                }
                if (multiInit || (ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k))) {
                  if (!maybeAbsent) maybeAbsent = new Set();
                  maybeAbsent.add(k);
                }
              }
            }
            const icAny = D.cellMeta(ic, 'any');
            const icAnyKeys = D.cellMeta(ic, 'anyKeys');
            const icKeys = D.cellMeta(ic, 'keys');
            if (icAny) {
              meta.any = meta.any ? D.join(meta.any, icAny) : icAny;
              const ak = icAnyKeys || D.top(loc);
              meta.anyKeys = meta.anyKeys ? D.join(meta.anyKeys, ak) : ak;
              if (isWeak) state = markMayThrow(state);
            }
            if (icKeys) meta.keys = meta.keys ? D.join(meta.keys, icKeys) : icKeys;
          } else if (ic && isArrayCell(iv, ic) && ic.fields) {
            for (const k in ic.fields) {
              if (k === 'length' && ic.kind === 'Array') continue;
              const isMaybe = multiInit || !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
              absorbPairValue(ic.fields[k], isMaybe);
            }
            const arrAny = D.cellMeta(ic, 'any');
            if (arrAny) absorbPairValue(arrAny, true);
            if (D.cellMeta(ic, 'widened') || inspectArrayCell(ic).exactLen === null) {
              state = markMayThrow(state);
              if (!meta.any) {
                meta.any = D.opaque([], null, loc);
                meta.anyKeys = D.top(loc);
              }
            }
          } else if (ic && (isSetCell(iv, ic) || isGeneratorCell(iv, ic))) {
            const se = collectSetElements(ic);
            for (let si = 0; si < se.items.length; si++) {
              absorbPairValue(se.items[si], multiInit || !se.exact);
            }
            if (!se.exact) {
              state = markMayThrow(state);
              if (!meta.any) {
                meta.any = D.opaque([], null, loc);
                meta.anyKeys = D.top(loc);
              }
            }
          } else if (ic) {
            const customIt = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (customIt) {
              state = customIt.state;
              for (let ci = 0; ci < customIt.items.length; ci++) {
                absorbPairValue(customIt.items[ci], multiInit || !customIt.exact);
              }
              if (!customIt.exact) {
                state = markMayThrow(state);
                if (!meta.any) {
                  meta.any = D.opaque([], null, loc);
                  meta.anyKeys = D.top(loc);
                }
              }
            } else if (ic.fields) {
              state = markMayThrow(state);
              for (const k in ic.fields) {
                absorbPairValue(ic.fields[k], multiInit);
              }
            }
          }
        } else {
          state = markMayThrow(state);
          const reached = collectReachableHeapTaint(state, [iv]);
          const unk = D.opaque(reached.chainIds, null, loc, reached.labels);
          meta.any = meta.any ? D.join(meta.any, unk) : unk;
          meta.anyKeys = D.top(loc);
        }
      }
      if ((invalidInitCount > 0 && validInitCount === 0) || definiteThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
      const fields = Object.create(null);
      if (kind === 'Map') {
        fields.size = computeMapSize(entries, meta.any || null, maybeAbsent, loc, meta);
      }
      const cellObj = {
        kind, fields: Object.freeze(fields), typeName: kind, origin: loc,
      };
      if (Object.keys(entries).length > 0) cellObj.entries = Object.freeze(entries);
      if (Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
      if (maybeAbsent && maybeAbsent.size > 0) cellObj.maybeAbsentEntries = D.freezeSet(maybeAbsent);
      state = writeHeapCell(state, objId, Object.freeze(cellObj));
      return { state, value: D.objectRef(objId, kind, loc) };
    }
  
    // Builtin `new RegExp(pattern, flags?)` — fold concrete patterns/flags into a
    // concrete RegExp lattice value so `.test()`, `.exec()`, `.match()`, `.matchAll()`,
    // `.replace()`, and anchored validation/protocol guards work identically to literals.
    if (ctorBuiltin === 'RegExp') {
      const reVal = buildConcreteRegExpValue(effectiveArgs[0], effectiveArgs[1], loc);
      if (reVal) return { state, value: reVal };
      const patArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete('(?:)', 'string', loc);
      const flgArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete('', 'string', loc);
      const isSymVal = (v) => !!(v && ((v.kind === D.V.CONCRETE && typeof v.value === 'symbol') ||
        (v.kind === D.V.OPAQUE && v.typeName === 'Symbol')));
      if (isSymVal(patArg) || isSymVal(flgArg)) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
      state = D.addPendingThrown(state, D.opaque([], 'SyntaxError', loc));
      state = markMayThrow(state);
      const reId = siteObjId(ctx, state, instr, 'nre');
      const reFields = Object.create(null);
      reFields.source = (patArg && patArg.kind !== D.V.BOTTOM &&
          !(patArg.kind === D.V.CONCRETE && patArg.value === undefined))
        ? patArg
        : D.concrete('(?:)', 'string', loc);
      const hasConcFlags = !flgArg || (flgArg.kind === D.V.CONCRETE && (flgArg.value === undefined || typeof flgArg.value === 'string'));
      const flgStr = hasConcFlags && flgArg && typeof flgArg.value === 'string' ? flgArg.value : '';
      reFields.flags = (flgArg && flgArg.kind !== D.V.BOTTOM &&
          !(flgArg.kind === D.V.CONCRETE && flgArg.value === undefined))
        ? flgArg
        : D.concrete('', 'string', loc);
      if (hasConcFlags) {
        reFields.global = D.concrete(flgStr.indexOf('g') !== -1, 'boolean', loc);
        reFields.ignoreCase = D.concrete(flgStr.indexOf('i') !== -1, 'boolean', loc);
        reFields.multiline = D.concrete(flgStr.indexOf('m') !== -1, 'boolean', loc);
        reFields.dotAll = D.concrete(flgStr.indexOf('s') !== -1, 'boolean', loc);
        reFields.unicode = D.concrete(flgStr.indexOf('u') !== -1, 'boolean', loc);
        reFields.unicodeSets = D.concrete(flgStr.indexOf('v') !== -1, 'boolean', loc);
        reFields.sticky = D.concrete(flgStr.indexOf('y') !== -1, 'boolean', loc);
        reFields.hasIndices = D.concrete(flgStr.indexOf('d') !== -1, 'boolean', loc);
      }
      reFields.lastIndex = D.concrete(0, 'number', loc);
      state = writeHeapCell(state, reId, Object.freeze({
        kind: 'RegExp',
        fields: Object.freeze(reFields),
        typeName: 'RegExp',
        origin: loc,
      }));
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      let reRef = D.objectRef(reId, 'RegExp', loc);
      if (reached.labels.size > 0) {
        reRef = D.withLabels(reRef, reached.labels);
        if (reached.chainIds.length > 0) reRef = D.withAssumptionIds(reRef, reached.chainIds);
      }
      return { state, value: reRef };
    }
  
    // Builtin `new Set(iterable?)`.
    if (ctorBuiltin === 'Set') {
      const objId = siteObjId(ctx, state, instr, 'ns');
      const fields = Object.create(null);
      const entries = Object.create(null);
      const meta = Object.create(null);
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const initVars = initArg ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      let exact = !multiInit;
      const items = [];
      let validInitCount = 0;
      let invalidInitCount = 0;
      for (let vi = 0; vi < initVars.length; vi++) {
        const iv = initVars[vi];
        if (!iv || iv.kind === D.V.BOTTOM || (iv.kind === D.V.CONCRETE && iv.value == null)) {
          validInitCount++;
          continue;
        }
        if (isDefinitelyNonIterablePrim(iv, true)) {
          state = markMayThrow(state);
          invalidInitCount++;
          continue;
        }
        validInitCount++;
        const web = collectWebPairEntries(ctx, state, iv, loc);
        if (web) {
          for (let i = 0; i < web.entries.length; i++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'swp' + i, [web.entries[i].key, web.entries[i].val], 2, loc
            );
            state = pair.state;
            items.push(pair.ref);
          }
          if (web.hasTainted) {
            exact = false;
            const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
            const pair = allocArrayFromValues(ctx, state, instr, 'swpt', [tv, tv], 2, loc);
            state = pair.state;
            meta.any = meta.any ? D.join(meta.any, pair.ref) : pair.ref;
          }
          const wc = (iv.kind === D.V.OBJECT && iv.objId) ? D.overlayGet(state.heap, iv.objId) : null;
          if (wc && ((wc.maybeAbsentEntries && wc.maybeAbsentEntries.size > 0) || D.cellMeta(wc, 'any'))) {
            exact = false;
          }
        } else if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (isArrayCell(iv, ic)) {
            const info = inspectArrayCell(ic);
            if (info.exactLen !== null && !(ic.maybeAbsentFields && ic.maybeAbsentFields.size > 0)) {
              for (let i = 0; i < info.exactLen; i++) {
                const el = hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : D.concrete(undefined, undefined, loc);
                dedupPushSetItem(items, el, loc);
              }
            } else {
              exact = false;
              if (info.joinedElems) meta.any = meta.any ? D.join(meta.any, info.joinedElems) : info.joinedElems;
            }
          } else if (isSetCell(iv, ic) || isGeneratorCell(iv, ic)) {
            const se = collectSetElements(ic);
            if (!se.exact) exact = false;
            for (let i = 0; i < se.items.length; i++) dedupPushSetItem(items, se.items[i], loc);
          } else if (isMapCell(iv, ic)) {
            const me = collectMapEntries(ic, loc);
            if (me.hasDynamic || (ic.maybeAbsentEntries && ic.maybeAbsentEntries.size > 0)) exact = false;
            for (let i = 0; i < me.entries.length; i++) {
              const pair = allocArrayFromValues(
                ctx, state, instr, 'smp' + i, [me.entries[i].key, me.entries[i].val], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
          } else {
            const customIt = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (customIt) {
              state = customIt.state;
              if (!customIt.exact) exact = false;
              for (let i = 0; i < customIt.items.length; i++) dedupPushSetItem(items, customIt.items[i], loc);
            } else {
              exact = false;
              state = markMayThrow(state);
              const reached = collectReachableHeapTaint(state, [iv]);
              if (reached.labels.size > 0) {
                const unk = D.opaque(reached.chainIds, null, loc, reached.labels);
                meta.any = meta.any ? D.join(meta.any, unk) : unk;
              }
            }
          }
        } else if (iv.kind === D.V.CONCRETE && typeof iv.value === 'string') {
          for (const chStr of Array.from(iv.value)) {
            let ch = D.concrete(chStr, 'string', loc, iv.labels);
            if (iv.assumptionIds) ch = D.withAssumptionIds(ch, iv.assumptionIds);
            dedupPushSetItem(items, ch, loc);
          }
        } else {
          exact = false;
          if (iv.kind === D.V.TOP || (iv.kind === D.V.OPAQUE && !iv.typeName)) {
            state = markMayThrow(state);
          }
          const reached = collectReachableHeapTaint(state, [iv]);
          if (reached.labels.size > 0) {
            const unk = D.opaque(reached.chainIds, null, loc, reached.labels);
            meta.any = meta.any ? D.join(meta.any, unk) : unk;
          }
        }
      }
      if (invalidInitCount > 0 && validInitCount === 0) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
      for (let i = 0; i < items.length; i++) entries[String(i)] = items[i];
      if (!exact) meta.widened = D.concrete(true, 'boolean', loc);
      fields.size = computeSetSize(items, exact, loc);
      const cellObj = {
        kind: 'Set', fields: Object.freeze(fields), typeName: 'Set', origin: loc,
      };
      if (Object.keys(entries).length > 0) cellObj.entries = Object.freeze(entries);
      if (Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
      state = writeHeapCell(state, objId, Object.freeze(cellObj));
      return { state, value: D.objectRef(objId, 'Set', loc) };
    }

    // Builtin `new WeakSet(iterable?)`.
    if (ctorBuiltin === 'WeakSet') {
      const objId = siteObjId(ctx, state, instr, 'nws');
      const entries = Object.create(null);
      const meta = Object.create(null);
      let maybeAbsent = null;
      let definiteThrow = false;
      const absorbWeakItem = (rawItem, isMaybe) => {
        const item = unwrapPromiseValue(rawItem);
        if (!item || item.kind === D.V.BOTTOM) return;
        const vars = D.disjunctVariants(item);
        const multiV = isMaybe || vars.length > 1;
        let allInvalid = vars.length > 0;
        for (let i = 0; i < vars.length; i++) {
          const v = vars[i];
          if (isPrimWeakKey(v)) {
            state = markMayThrow(state);
            continue;
          }
          allInvalid = false;
          if (v.kind === D.V.TOP || (v.kind === D.V.OPAQUE && !v.typeName)) {
            state = markMayThrow(state);
          }
          const slot = weakKeyForValue(v);
          if (slot) {
            entries[slot] = D.concrete(true, 'boolean', loc);
            if (multiV) {
              if (!maybeAbsent) maybeAbsent = new Set();
              maybeAbsent.add(slot);
            }
          } else {
            meta.any = D.concrete(true, 'boolean', loc);
          }
        }
        if (allInvalid && !isMaybe) definiteThrow = true;
      };
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const initVars = initArg ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      let validInitCount = 0;
      let invalidInitCount = 0;
      for (let vi = 0; vi < initVars.length; vi++) {
        const iv = initVars[vi];
        if (!iv || iv.kind === D.V.BOTTOM || (iv.kind === D.V.CONCRETE && iv.value == null)) {
          validInitCount++;
          continue;
        }
        if (iv.kind === D.V.CONCRETE && typeof iv.value === 'string') {
          if (iv.value.length === 0) {
            validInitCount++;
          } else {
            state = markMayThrow(state);
            invalidInitCount++;
          }
          continue;
        }
        if (isDefinitelyNonIterablePrim(iv, false)) {
          state = markMayThrow(state);
          invalidInitCount++;
          continue;
        }
        validInitCount++;
        if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && isArrayCell(iv, ic)) {
            const info = inspectArrayCell(ic);
            if (info.exactLen !== null) {
              for (let i = 0; i < info.exactLen; i++) {
                const k = String(i);
                const isMaybe = multiInit || !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
                const ev = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
                absorbWeakItem(ev, isMaybe);
              }
            } else {
              state = markMayThrow(state);
              meta.any = D.concrete(true, 'boolean', loc);
            }
          } else if (ic && (isSetCell(iv, ic) || isGeneratorCell(iv, ic))) {
            const se = collectSetElements(ic);
            for (let i = 0; i < se.items.length; i++) absorbWeakItem(se.items[i], multiInit || !se.exact);
            if (!se.exact) {
              state = markMayThrow(state);
              meta.any = D.concrete(true, 'boolean', loc);
            }
          } else if (ic) {
            const customIt = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (customIt) {
              state = customIt.state;
              for (let i = 0; i < customIt.items.length; i++) absorbWeakItem(customIt.items[i], multiInit || !customIt.exact);
              if (!customIt.exact) {
                state = markMayThrow(state);
                meta.any = D.concrete(true, 'boolean', loc);
              }
            } else {
              state = markMayThrow(state);
              meta.any = D.concrete(true, 'boolean', loc);
            }
          }
        } else {
          state = markMayThrow(state);
          meta.any = D.concrete(true, 'boolean', loc);
        }
      }
      if ((invalidInitCount > 0 && validInitCount === 0) || definiteThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
      const cellObj = {
        kind: 'WeakSet', fields: Object.freeze(Object.create(null)), typeName: 'WeakSet', origin: loc,
      };
      if (Object.keys(entries).length > 0) cellObj.entries = Object.freeze(entries);
      if (Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
      if (maybeAbsent && maybeAbsent.size > 0) cellObj.maybeAbsentEntries = D.freezeSet(maybeAbsent);
      state = writeHeapCell(state, objId, Object.freeze(cellObj));
      return { state, value: D.objectRef(objId, 'WeakSet', loc) };
    }
  
    // Builtin `new Promise((resolve, reject) => ...)`.
    if (ctorBuiltin === 'Promise') {
      const execFn = effectiveArgs[0];
      // One box per allocation site (see "Promise boxes" in transfer.js):
      // the resolver functions are first-class and may be called long
      // after the executor returns, from any callback.
      const box = promiseBoxFor(ctx, siteObjId(ctx, state, instr, 'prom'));
      const { resolveFn, rejectFn } = promiseResolverValues(box, loc);
      if (execFn && execFn.kind !== D.V.BOTTOM) {
        const prevThrows = D.getThrows(state);
        const prevFlag = ctx._instrThrew;
        const callSt = D.clearThrows(state);
        ctx._instrThrew = false;
        const r = await invokeCalleeValue(
          ctx, callSt, instr, execFn,
          D.concrete(undefined, undefined, loc),
          [resolveFn, rejectFn], loc
        );
        const thrown = D.pendingThrown(r.state);
        ctx._instrThrew = prevFlag;
        state = D.withThrows(r.state, prevThrows);
        if (thrown && !box.value) {
          // An executor that throws rejects the promise.
          state = await settlePromiseBox(ctx, state, instr, box, true, thrown, loc);
        }
      }
      // The promise value points at the box, so a resolution that
      // happens later (timer, XHR handler, stored resolver) is seen by
      // every read of the promise. What is already known is also kept
      // on the value itself for the purely synchronous case.
      const known = (box.value || box.rejected)
        ? wrapPromiseValue(box.value, loc, box.rejected)
        : D.opaque([], 'Promise', loc);
      return { state, value: withPromiseBox(known, box, loc) };
    }
  
    // Builtin `new Blob(parts, options?)` / `new File(parts, name, options?)` —
    // track MIME type and concatenated content formula so `URL.createObjectURL(blob)`
    // suppresses false positives on inert downloads (`text/plain`, `text/csv`,
    // `application/json`, raster images) and synthesizes real HTML/JS payloads for
    // active `text/html` / `image/svg+xml` / `text/javascript` Blob XSS.
    if (ctorValue && (
        ctorValue.typeName === 'GlobalBlobCtor' || ctorValue.globalName === 'Blob' ||
        ctorValue.typeName === 'GlobalFileCtor' || ctorValue.globalName === 'File')) {
      const isFile = ctorValue.typeName === 'GlobalFileCtor' || ctorValue.globalName === 'File';
      const partsArg = unwrapPromiseValue(effectiveArgs[0]);
      const nameArg = isFile ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const optsArg = unwrapPromiseValue(effectiveArgs[isFile ? 2 : 1]);
      let mimeVal = D.concrete('', 'string', loc);
      let mimeKnown = true;
      if (optsArg && !(optsArg.kind === D.V.CONCRETE && optsArg.value == null)) {
        if (optsArg.kind === D.V.OBJECT && optsArg.objId) {
          const oc = D.overlayGet(state.heap, optsArg.objId);
          if (oc && oc.fields && oc.fields.type !== undefined) {
            const tvType = unwrapPromiseValue(oc.fields.type);
            if (tvType && tvType.kind === D.V.CONCRETE && tvType.value != null) {
              mimeVal = D.concrete(String(tvType.value).toLowerCase(), 'string', loc);
            } else if (tvType && tvType.kind === D.V.CONCRETE && tvType.value === undefined) {
              mimeVal = D.concrete('', 'string', loc);
            } else if (tvType && tvType.kind === D.V.ONE_OF && Array.isArray(tvType.values) && tvType.values.length > 0) {
              const norms = tvType.values.map(v => v == null ? '' : String(v).toLowerCase());
              mimeVal = D.oneOf(norms, 'string', loc);
            } else {
              mimeKnown = false;
            }
          }
        } else {
          mimeKnown = false;
        }
      }
      let contentVal = D.concrete('', 'string', loc);
      if (partsArg) {
        let builtFromArray = false;
        if (partsArg.kind === D.V.OBJECT && partsArg.objId) {
          const pc = D.overlayGet(state.heap, partsArg.objId);
          let partItems = null;
          let partsExact = false;
          if (pc && isArrayCell(partsArg, pc)) {
            const info = inspectArrayCell(pc);
            if (info.exactLen !== null && info.numKeys.length === info.exactLen) {
              partItems = [];
              for (let i = 0; i < info.exactLen; i++) partItems.push(info.fields[String(i)]);
              partsExact = true;
            }
          } else if (pc && (isSetCell(partsArg, pc) || isGeneratorCell(partsArg, pc))) {
            const se = collectSetElements(pc);
            partItems = se.items.slice();
            partsExact = se.exact;
          } else if (pc) {
            const customIt = await materializeCustomIterable(ctx, state, instr, partsArg, false, loc);
            if (customIt) {
              state = customIt.state;
              partItems = customIt.items.slice();
              partsExact = customIt.exact;
            }
          }
          if (partItems !== null) {
            let labels = D.EMPTY_LABELS;
            const chainIds = [];
            let curF = null;
            let allFormulas = partsExact;
            let allConcrete = partsExact;
            const cParts = [];
            for (let i = 0; i < partItems.length; i++) {
              let ev = unwrapPromiseValue(partItems[i]);
              if (!ev) continue;
              if (ev.kind === D.V.OBJECT && ev.objId) {
                const subBlob = D.overlayGet(state.heap, ev.objId);
                const subContent = subBlob && subBlob.kind === 'Blob' ? D.cellMeta(subBlob, 'blobContent') : null;
                if (subContent) {
                  ev = subContent;
                } else {
                  const subReached = collectReachableHeapTaint(state, [ev]);
                  if (subReached.labels.size > 0) labels = mergeLabelSets(labels, subReached.labels);
                  for (const id of subReached.chainIds) {
                    if (chainIds.indexOf(id) < 0) chainIds.push(id);
                  }
                }
              }
              if (ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
              if (ev.assumptionIds) {
                for (const id of ev.assumptionIds) {
                  if (chainIds.indexOf(id) < 0) chainIds.push(id);
                }
              }
              if (ev.kind === D.V.CONCRETE) {
                const s = String(ev.value);
                cParts.push(s);
                if (allFormulas) {
                  const sf = SMT.mkConst(s);
                  curF = curF ? SMT.mkConcat(curF, sf) : sf;
                }
              } else {
                allConcrete = false;
                const ef = extractValueFormula(ev);
                if (ef && ef.stringResult) {
                  curF = curF ? SMT.mkConcat(curF, ef) : ef;
                } else {
                  allFormulas = false;
                }
              }
            }
            if (allConcrete) {
              contentVal = D.concrete(cParts.join(''), 'string', loc, labels);
              if (chainIds.length > 0) contentVal = D.withAssumptionIds(contentVal, chainIds);
            } else {
              contentVal = D.opaque(chainIds, 'String', loc, labels);
              if (allFormulas && curF) contentVal = D.withFormula(contentVal, curF);
            }
            builtFromArray = true;
          }
        }
        if (!builtFromArray) {
          const reached = collectReachableHeapTaint(state, [partsArg]);
          contentVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        }
      }
      const blobId = siteObjId(ctx, state, instr, isFile ? 'nfile' : 'nblob');
      const bFields = Object.create(null);
      bFields.type = mimeKnown ? mimeVal : D.opaque([], 'String', loc);
      if (isFile && nameArg) bFields.name = nameArg;
      const bMeta = Object.freeze({
        blobContent: contentVal,
        blobMimeKnown: D.concrete(mimeKnown, 'boolean', loc),
      });
      state = writeHeapCell(state, blobId, Object.freeze({
        kind: 'Blob',
        fields: Object.freeze(bFields),
        meta: bMeta,
        typeName: isFile ? 'File' : 'Blob',
        origin: loc,
      }));
      let ref = D.objectRef(blobId, isFile ? 'File' : 'Blob', loc);
      if (contentVal.labels && contentVal.labels.size > 0) ref = D.withLabels(ref, contentVal.labels);
      if (contentVal.assumptionIds && contentVal.assumptionIds.length > 0) {
        ref = D.withAssumptionIds(ref, contentVal.assumptionIds);
      }
      return { state, value: ref };
    }
  
    // Builtin `new URL(input, base?)` — live URL cell linked to its `searchParams`
    // cell so `u.searchParams.set('q', tainted)` propagates taint back to `u.href`,
    // `u.search`, and `u.toString()` without introducing false positives on safe URLs.
    if (ctorValue && (ctorValue.typeName === 'GlobalURLCtor' || ctorValue.globalName === 'URL')) {
      const urlArg = unwrapPromiseValue(effectiveArgs[0]);
      const baseArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      return constructLiveUrl(ctx, state, instr, urlArg, baseArg, loc, false);
    }
  
    // Builtin `new Request(input, init?)` — live Request cell storing `url`,
    // `method`, `headers`, and `body` so `req.url` works in JS and `fetch(req)`
    // resolves exact origins and metadata in fetch-trace and csp-derive.
    if (ctorValue && (ctorValue.typeName === 'GlobalRequestCtor' || ctorValue.globalName === 'Request')) {
      const inputArg = unwrapPromiseValue(effectiveArgs[0]);
      const initArg = unwrapPromiseValue(effectiveArgs[1]);
      const reqId = siteObjId(ctx, state, instr, 'nreq');
      const reqFields = Object.create(null);
      let baseUrl = null, baseMethod = null, baseHeaders = null, baseBody = null;
      const inputVars = inputArg ? D.disjunctVariants(inputArg) : [];
      for (let vi = 0; vi < inputVars.length; vi++) {
        const iv = inputVars[vi];
        let uv = iv;
        if (iv && iv.kind === D.V.OBJECT && iv.objId) {
          const c = D.overlayGet(state.heap, iv.objId);
          if (c && c.fields && (c.kind === 'Request' || iv.typeName === 'Request')) {
            uv = c.fields.url || D.opaque([], 'String', loc);
            if (c.fields.method) baseMethod = baseMethod ? D.join(baseMethod, c.fields.method) : c.fields.method;
            if (c.fields.headers) baseHeaders = baseHeaders ? D.join(baseHeaders, c.fields.headers) : c.fields.headers;
            if (c.fields.body) baseBody = baseBody ? D.join(baseBody, c.fields.body) : c.fields.body;
          } else if (c && c.fields && (c.kind === 'URL' || iv.typeName === 'URL') && c.fields.href) {
            uv = c.fields.href;
          }
        }
        if (uv && uv.kind !== D.V.BOTTOM) baseUrl = baseUrl ? D.join(baseUrl, uv) : uv;
      }
      reqFields.url = baseUrl || D.opaque([], 'String', loc);
      reqFields.method = baseMethod || D.concrete('GET', 'string', loc);
      if (baseHeaders) reqFields.headers = baseHeaders;
      if (baseBody) reqFields.body = baseBody;
      const isDefVal = (v) => !!(v && v.kind !== D.V.BOTTOM &&
        !(v.kind === D.V.CONCRETE && v.value === undefined));
      if (initArg && initArg.kind !== D.V.BOTTOM) {
        const ivs = D.disjunctVariants(initArg);
        let initMethod = null, initHeaders = null, initBody = null;
        for (let i = 0; i < ivs.length; i++) {
          const iv = ivs[i];
          if (iv && iv.kind === D.V.OBJECT && iv.objId) {
            const ic = D.overlayGet(state.heap, iv.objId);
            if (ic && ic.fields) {
              const mv = isDefVal(ic.fields.method) ? ic.fields.method : reqFields.method;
              initMethod = initMethod ? D.join(initMethod, mv) : mv;
              if (isDefVal(ic.fields.headers)) {
                initHeaders = initHeaders ? D.join(initHeaders, ic.fields.headers) : ic.fields.headers;
              } else if (baseHeaders) {
                initHeaders = initHeaders ? D.join(initHeaders, baseHeaders) : baseHeaders;
              }
              if (isDefVal(ic.fields.body)) {
                initBody = initBody ? D.join(initBody, ic.fields.body) : ic.fields.body;
              } else if (baseBody) {
                initBody = initBody ? D.join(initBody, baseBody) : baseBody;
              }
            }
          }
        }
        if (initMethod) reqFields.method = initMethod;
        if (initHeaders) reqFields.headers = initHeaders;
        if (initBody) reqFields.body = initBody;
      }
      const reqCell = Object.freeze({
        kind: 'Request',
        fields: Object.freeze(reqFields),
        typeName: 'Request',
        origin: loc,
      });
      state = writeHeapCell(state, reqId, reqCell);
      const reached = collectReachableHeapTaint(state, initArg ? [inputArg, initArg] : [inputArg]);
      let reqRef = D.objectRef(reqId, 'Request', loc);
      if (reached.labels.size > 0) {
        reqRef = D.withLabels(reqRef, reached.labels);
        if (reached.chainIds.length > 0) reqRef = D.withAssumptionIds(reqRef, reached.chainIds);
      }
      return { state, value: reqRef };
    }

    // Builtin `new Response(body?, init?)` — live Response cell storing `body`,
    // `status`, `statusText`, `ok`, and `headers` so `res.text()/json()/blob()`
    // preserve exact constructor body taint (and avoid spurious `network` taint
    // on constant strings) while `fetch()`'s opaque Response retains `network`.
    if (ctorValue && (ctorValue.typeName === 'GlobalResponseCtor' || ctorValue.globalName === 'Response')) {
      const bodyArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const initArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const resId = siteObjId(ctx, state, instr, 'nres');
      const resFields = Object.create(null);
      const isDefVal = (v) => !!(v && v.kind !== D.V.BOTTOM &&
        !(v.kind === D.V.CONCRETE && (v.value === undefined || v.value === null)));
      if (isDefVal(bodyArg)) resFields.body = bodyArg;
      let statusVal = null;
      let statusTextVal = null;
      let headersVal = null;
      if (initArg && initArg.kind !== D.V.BOTTOM) {
        const ivs = D.disjunctVariants(initArg);
        for (let i = 0; i < ivs.length; i++) {
          const iv = ivs[i];
          if (iv && iv.kind === D.V.OBJECT && iv.objId) {
            const ic = D.overlayGet(state.heap, iv.objId);
            if (ic && ic.fields) {
              const st = isDefVal(ic.fields.status) ? ic.fields.status : D.concrete(200, 'number', loc);
              const stt = isDefVal(ic.fields.statusText) ? ic.fields.statusText : D.concrete('', 'string', loc);
              statusVal = statusVal ? D.join(statusVal, st) : st;
              statusTextVal = statusTextVal ? D.join(statusTextVal, stt) : stt;
              if (isDefVal(ic.fields.headers)) {
                headersVal = headersVal ? D.join(headersVal, ic.fields.headers) : ic.fields.headers;
              }
            }
          }
        }
      }
      resFields.status = statusVal || D.concrete(200, 'number', loc);
      resFields.statusText = statusTextVal || D.concrete('', 'string', loc);
      if (headersVal) resFields.headers = headersVal;
      resFields.ok = (resFields.status.kind === D.V.CONCRETE && typeof resFields.status.value === 'number')
        ? D.withFormula(D.concrete(resFields.status.value >= 200 && resFields.status.value < 300, 'boolean', loc),
            SMT.mkConst(resFields.status.value >= 200 && resFields.status.value < 300))
        : D.opaque([], 'Boolean', loc);
      resFields.redirected = D.concrete(false, 'boolean', loc);
      resFields.bodyUsed = D.concrete(false, 'boolean', loc);
      state = writeHeapCell(state, resId, Object.freeze({
        kind: 'Response',
        fields: Object.freeze(resFields),
        typeName: 'Response',
        origin: loc,
      }));
      const reached = collectReachableHeapTaint(state, initArg ? [bodyArg, initArg] : [bodyArg]);
      let resRef = D.objectRef(resId, 'Response', loc);
      if (reached.labels.size > 0) {
        resRef = D.withLabels(resRef, reached.labels);
        if (reached.chainIds.length > 0) resRef = D.withAssumptionIds(resRef, reached.chainIds);
      }
      return { state, value: resRef };
    }

    // Builtin `new AbortController()` — live AbortController paired with its
    // live AbortSignal cell so `ac.abort(reason)` updates `ac.signal.aborted`
    // and `ac.signal.reason`.
    if (ctorValue && (ctorValue.typeName === 'GlobalAbortControllerCtor' || ctorValue.globalName === 'AbortController')) {
      const sigId = siteObjId(ctx, state, instr, 'asig');
      const sigFields = Object.create(null);
      sigFields.aborted = D.concrete(false, 'boolean', loc);
      sigFields.reason = D.concrete(undefined, undefined, loc);
      state = writeHeapCell(state, sigId, Object.freeze({
        kind: 'AbortSignal',
        fields: Object.freeze(sigFields),
        typeName: 'AbortSignal',
        origin: loc,
      }));
      const sigRef = D.objectRef(sigId, 'AbortSignal', loc);
      const acId = siteObjId(ctx, state, instr, 'actl');
      const acFields = Object.create(null);
      acFields.signal = sigRef;
      state = writeHeapCell(state, acId, Object.freeze({
        kind: 'AbortController',
        fields: Object.freeze(acFields),
        typeName: 'AbortController',
        origin: loc,
      }));
      return { state, value: D.objectRef(acId, 'AbortController', loc) };
    }
  
    // Builtin `new Proxy(target, handler)` — live Proxy cell forwarding
    // property/index reads and writes through `handler.get`/`handler.set` traps
    // or directly to `target`.
    if (ctorBuiltin === 'Proxy') {
      const pTarget = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
      const pHandler = unwrapPromiseValue(effectiveArgs[1]) || D.concrete(undefined, undefined, loc);
      const proxyId = siteObjId(ctx, state, instr, 'pxy');
      const pMeta = Object.freeze({
        proxyTarget: pTarget,
        proxyHandler: pHandler,
      });
      const pType = (pTarget && pTarget.typeName) || null;
      const pCell = Object.freeze({
        kind: 'Proxy',
        fields: Object.freeze(Object.create(null)),
        meta: pMeta,
        typeName: pType,
        origin: loc,
      });
      state = writeHeapCell(state, proxyId, pCell);
      if (ctx) ctx._accessorSlotKeysWildcard = true;
      let pRef = D.objectRef(proxyId, pType, loc);
      if (pTarget && pTarget.labels && pTarget.labels.size > 0) {
        pRef = D.withLabels(pRef, pTarget.labels);
        if (pTarget.assumptionIds) pRef = D.withAssumptionIds(pRef, pTarget.assumptionIds);
      }
      return { state, value: pRef };
    }
  
    // Builtin `new Error(msg, { cause })` / `TypeError` / `AggregateError`.
    if (ctorBuiltin && ERROR_CTORS.has(ctorBuiltin)) {
      return buildErrorObject(ctx, state, instr, ctorBuiltin, effectiveArgs, loc);
    }
  
    // Builtin `new WeakRef(target)` — live cell exposing `deref() -> target`.
    if (ctorBuiltin === 'WeakRef') {
      const target = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
      const refId = siteObjId(ctx, state, instr, 'wref');
      const wCell = Object.freeze({
        kind: 'WeakRef',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ weakTarget: target }),
        typeName: 'WeakRef',
        origin: loc,
      });
      state = writeHeapCell(state, refId, wCell);
      let wRef = D.objectRef(refId, 'WeakRef', loc);
      const reached = collectReachableHeapTaint(state, [target]);
      if (reached.labels.size > 0) {
        wRef = D.withLabels(wRef, reached.labels);
        if (reached.chainIds.length > 0) wRef = D.withAssumptionIds(wRef, reached.chainIds);
      }
      return { state, value: wRef };
    }
  
    // Builtin `new CustomEvent(type, { detail })` / `new Event(type)`.
    if (ctorBuiltin === 'CustomEvent' || ctorBuiltin === 'Event') {
      const evCtorName = ctorBuiltin;
      const typeArg = unwrapPromiseValue(effectiveArgs[0]) || D.concrete('', 'string', loc);
      const initArg = unwrapPromiseValue(effectiveArgs[1]);
      const evFields = Object.create(null);
      evFields.type = typeArg;
      if (evCtorName === 'CustomEvent') {
        let detailVal = null;
        if (initArg && initArg.kind !== D.V.BOTTOM) {
          for (const iv of D.disjunctVariants(initArg)) {
            if (iv && iv.kind === D.V.OBJECT && iv.objId) {
              const ic = D.overlayGet(state.heap, iv.objId);
              if (ic && ic.fields && ic.fields.detail !== undefined) {
                detailVal = detailVal ? D.join(detailVal, ic.fields.detail) : ic.fields.detail;
              }
            }
          }
        }
        evFields.detail = detailVal || D.concrete(null, 'null', loc);
      }
      const evId = siteObjId(ctx, state, instr, 'cev');
      const evCell = Object.freeze({
        kind: 'Event',
        fields: Object.freeze(evFields),
        typeName: evCtorName,
        origin: loc,
      });
      state = writeHeapCell(state, evId, evCell);
      let evRef = D.objectRef(evId, evCtorName, loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        evRef = D.withLabels(evRef, reached.labels);
        if (reached.chainIds.length > 0) evRef = D.withAssumptionIds(evRef, reached.chainIds);
      }
      return { state, value: evRef };
    }
  
    // Builtin `new Headers(init?)` — live case-insensitive header store.
    if (ctorValue && (ctorValue.typeName === 'GlobalHeadersCtor' || ctorValue.globalName === 'Headers')) {
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const hId = siteObjId(ctx, state, instr, 'nhdr');
      const hEntries = Object.create(null);
      const lowerToSlot = Object.create(null);
      const hMeta = Object.create(null);
      const hMaybeAbsent = new Set();
      let initTainted = false;
      const initVars = (initArg && initArg.kind !== D.V.BOTTOM &&
          !(initArg.kind === D.V.CONCRETE && (initArg.value === undefined || initArg.value === null)))
        ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      const addHeaderEntry = (rawKey, vVal, isMaybeAbsent) => {
        const lk = rawKey.toLowerCase();
        const existingSlot = lowerToSlot[lk] || null;
        const slot = existingSlot || rawKey;
        if (!existingSlot) lowerToSlot[lk] = slot;
        if (existingSlot && hEntries[existingSlot]) {
          const prev = hEntries[existingSlot];
          if (!multiInit && !isMaybeAbsent && !hMaybeAbsent.has(existingSlot) &&
              prev.kind === D.V.CONCRETE && typeof prev.value === 'string' &&
              vVal && vVal.kind === D.V.CONCRETE && typeof vVal.value === 'string') {
            hEntries[existingSlot] = D.concrete(prev.value + ', ' + vVal.value, 'string', loc,
              mergeLabelSets(prev.labels, vVal.labels));
          } else {
            hEntries[existingSlot] = D.join(prev, vVal);
          }
        } else {
          hEntries[slot] = vVal;
          if (multiInit || isMaybeAbsent) hMaybeAbsent.add(slot);
        }
      };
      const addPairItem = async (entry) => {
        if (!entry || entry.kind !== D.V.OBJECT || !entry.objId) return;
        const ec = D.overlayGet(state.heap, entry.objId);
        let kVal = null;
        let vVal = null;
        if (ec && ec.kind === 'Proxy') {
          const pm = await materializeCustomIterable(ctx, state, instr, entry, false, loc);
          if (pm) {
            state = pm.state;
            if (pm.exact && pm.items.length >= 2) { kVal = pm.items[0]; vVal = pm.items[1]; }
            else if (pm.items.length > 0) { vVal = pm.items[0]; }
          }
        } else if (ec && ec.fields) {
          kVal = ec.fields['0'];
          vVal = ec.fields['1'];
        }
        vVal = vVal || D.concrete('', 'string', loc);
        if (kVal && kVal.kind === D.V.CONCRETE && kVal.value != null) {
          addHeaderEntry(String(kVal.value), vVal, false);
        } else {
          hMeta.any = hMeta.any ? D.join(hMeta.any, vVal) : vVal;
          if (kVal) hMeta.keys = hMeta.keys ? D.join(hMeta.keys, kVal) : kVal;
        }
      };
      for (const iv of initVars) {
        if (!iv || iv.kind === D.V.BOTTOM ||
            (iv.kind === D.V.CONCRETE && (iv.value === undefined || iv.value === null))) {
          continue;
        }
        if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && ic.kind === 'Headers') {
            if (D.cellMeta(ic, 'tainted')) initTainted = true;
            const icAny = D.cellMeta(ic, 'any');
            if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
            const icKeys = D.cellMeta(ic, 'keys');
            if (icKeys) hMeta.keys = hMeta.keys ? D.join(hMeta.keys, icKeys) : icKeys;
            if (ic.entries) {
              for (const k in ic.entries) {
                const ma = !!(ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k));
                addHeaderEntry(k, ic.entries[k], ma);
              }
            }
          } else if (ic && isArrayCell(iv, ic) && ic.fields) {
            const icAny = D.cellMeta(ic, 'any') || D.cellMeta(ic, 'opaqueSource');
            if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
            for (const idx in ic.fields) {
              if (!/^\d+$/.test(idx)) continue;
              await addPairItem(ic.fields[idx]);
            }
          } else {
            const cust = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (cust) {
              state = cust.state;
              for (let ci = 0; ci < cust.items.length; ci++) {
                await addPairItem(cust.items[ci]);
              }
            } else if (ic && ic.fields) {
              const icAny = D.cellMeta(ic, 'any');
              const icOpaque = D.cellMeta(ic, 'opaqueSource');
              const icComputed = D.cellMeta(ic, 'computedWrite');
              if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
              if (icOpaque) hMeta.any = hMeta.any ? D.join(hMeta.any, icOpaque) : icOpaque;
              if (icComputed) hMeta.any = hMeta.any ? D.join(hMeta.any, icComputed) : icComputed;
              if (D.cellMeta(ic, 'widened') && !hMeta.any) {
                hMeta.any = D.opaque([], 'String', loc);
              }
              for (const k in ic.fields) {
                if (ic.nonEnum && ic.nonEnum.has(k)) continue;
                const ma = !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
                addHeaderEntry(k, ic.fields[k], ma);
              }
            } else {
              initTainted = true;
            }
          }
        } else {
          initTainted = true;
        }
      }
      if (initTainted) {
        hMeta.tainted = D.concrete(true, 'boolean', loc);
      }
      const hCellObj = {
        kind: 'Headers',
        fields: Object.freeze(Object.create(null)),
        typeName: 'Headers',
        origin: loc,
      };
      if (Object.keys(hEntries).length > 0) hCellObj.entries = Object.freeze(hEntries);
      if (Object.keys(hMeta).length > 0) hCellObj.meta = Object.freeze(hMeta);
      if (hMaybeAbsent.size > 0) hCellObj.maybeAbsentEntries = D.freezeSet(hMaybeAbsent);
      state = writeHeapCell(state, hId, Object.freeze(hCellObj));
      let hRef = D.objectRef(hId, 'Headers', loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        hRef = D.withLabels(hRef, reached.labels);
        if (reached.chainIds.length > 0) hRef = D.withAssumptionIds(hRef, reached.chainIds);
      }
      return { state, value: hRef };
    }
  
    // Builtin `new FormData(form?)` — empty safe store for 0-arg `new FormData()`,
    // form-tainted store when initialized from a DOM `<form>` element.
    if (ctorValue && (ctorValue.typeName === 'GlobalFormDataCtor' || ctorValue.globalName === 'FormData')) {
      const formArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const fdId = siteObjId(ctx, state, instr, 'nfd');
      const hasFormArg = !!(formArg && formArg.kind !== D.V.BOTTOM &&
        !(formArg.kind === D.V.CONCRETE && (formArg.value === undefined || formArg.value === null)));
      const fdCellObj = {
        kind: 'FormData',
        fields: Object.freeze(Object.create(null)),
        typeName: 'FormData',
        origin: loc,
      };
      if (hasFormArg) {
        fdCellObj.meta = Object.freeze({ tainted: D.concrete(true, 'boolean', loc) });
      }
      state = writeHeapCell(state, fdId, Object.freeze(fdCellObj));
      let fdRef = D.objectRef(fdId, 'FormData', loc);
      if (hasFormArg) {
        const reached = collectReachableHeapTaint(state, [formArg]);
        const labels = mergeLabelSets(reached.labels, D.freezeSet(['postMessage']));
        fdRef = D.withLabels(fdRef, labels);
        if (reached.chainIds.length > 0) fdRef = D.withAssumptionIds(fdRef, reached.chainIds);
      }
      return { state, value: fdRef };
    }
  
    // Builtin `new URLSearchParams(init?)` — live heap cell supporting exact
    // concrete string / object / pair-array initialization and `.set()`/`.delete()`
    // overrides alongside tainted `location.search` query-param attribution.
    if (ctorValue && (ctorValue.typeName === 'GlobalURLSearchParamsCtor' || ctorValue.globalName === 'URLSearchParams')) {
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const spId = siteObjId(ctx, state, instr, 'nusp');
      const spEntries = Object.create(null);
      const spMeta = Object.create(null);
      const spMaybeAbsent = new Set();
      let initTainted = false;
      let sizeExact = true;
      let pairCount = 0;
      let hasDupKeys = false;
      const initVars = initArg ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      if (multiInit) sizeExact = false;
      const recordEntry = (slot, vVal, isMaybeAbsent) => {
        pairCount++;
        if (hasOwn(spEntries, slot)) {
          hasDupKeys = true;
          spEntries[slot] = D.join(spEntries[slot], vVal);
        } else {
          spEntries[slot] = vVal;
          if (multiInit || isMaybeAbsent) spMaybeAbsent.add(slot);
        }
      };
      const addSpPairItem = async (entry) => {
        if (!entry || entry.kind !== D.V.OBJECT || !entry.objId) { sizeExact = false; return; }
        const ec = D.overlayGet(state.heap, entry.objId);
        let kVal = null;
        let vVal = null;
        if (ec && ec.kind === 'Proxy') {
          const pm = await materializeCustomIterable(ctx, state, instr, entry, false, loc);
          if (pm) {
            state = pm.state;
            if (pm.exact && pm.items.length >= 2) { kVal = pm.items[0]; vVal = pm.items[1]; }
            else { sizeExact = false; if (pm.items.length > 0) vVal = pm.items[0]; }
          } else {
            sizeExact = false;
          }
        } else if (ec && ec.fields) {
          kVal = ec.fields['0'];
          vVal = ec.fields['1'];
        } else {
          sizeExact = false;
        }
        vVal = vVal || D.concrete('', 'string', loc);
        if (kVal && kVal.kind === D.V.CONCRETE && kVal.value != null) {
          recordEntry(String(kVal.value), vVal, false);
        } else {
          sizeExact = false;
          spMeta.any = spMeta.any ? D.join(spMeta.any, vVal) : vVal;
          if (kVal) spMeta.keys = spMeta.keys ? D.join(spMeta.keys, kVal) : kVal;
        }
      };
      for (let ivi = 0; ivi < initVars.length; ivi++) {
        const iv = initVars[ivi];
        if (!iv || iv.kind === D.V.BOTTOM ||
            (iv.kind === D.V.CONCRETE && (iv.value === undefined || iv.value === null))) {
          continue;
        }
        if (iv.kind === D.V.CONCRETE && typeof iv.value === 'string') {
          const parsedSp = new URLSearchParams(iv.value);
          for (const pair of parsedSp) {
            const slot = pair[0];
            let v = D.concrete(pair[1], 'string', loc, iv.labels);
            if (iv.assumptionIds && iv.assumptionIds.length > 0) {
              v = D.withAssumptionIds(v, iv.assumptionIds);
            }
            recordEntry(slot, v, false);
          }
        } else if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && ic.kind === 'URLSearchParams') {
            if (D.cellMeta(ic, 'tainted')) { initTainted = true; sizeExact = false; }
            if (D.cellMeta(ic, 'dupKeys')) hasDupKeys = true;
            const icAny = D.cellMeta(ic, 'any');
            if (icAny) { spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny; sizeExact = false; }
            const icKeys = D.cellMeta(ic, 'keys');
            if (icKeys) { spMeta.keys = spMeta.keys ? D.join(spMeta.keys, icKeys) : icKeys; sizeExact = false; }
            const icSize = ic.fields && ic.fields.size;
            if (icSize && icSize.kind === D.V.CONCRETE && typeof icSize.value === 'number') {
              pairCount += icSize.value;
            } else {
              sizeExact = false;
            }
            if (ic.entries) {
              for (const k in ic.entries) {
                const ma = !!(ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k));
                if (ma) { spMaybeAbsent.add(k); sizeExact = false; }
                spEntries[k] = spEntries[k] ? D.join(spEntries[k], ic.entries[k]) : ic.entries[k];
                if (multiInit) spMaybeAbsent.add(k);
              }
            }
          } else if (ic && isArrayCell(iv, ic)) {
            const info = inspectArrayCell(ic);
            const icAny = D.cellMeta(ic, 'any') || D.cellMeta(ic, 'opaqueSource');
            if (info.exactLen === null || info.numKeys.length !== info.exactLen || icAny) {
              sizeExact = false;
              if (icAny) spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny;
            }
            for (const k in info.fields) {
              if (k === 'length') continue;
              await addSpPairItem(info.fields[k]);
            }
          } else {
            const cust = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (cust) {
              state = cust.state;
              if (!cust.exact) sizeExact = false;
              for (let ci = 0; ci < cust.items.length; ci++) {
                await addSpPairItem(cust.items[ci]);
              }
            } else if (ic && ic.fields) {
              const icAny = D.cellMeta(ic, 'any');
              const icOpaque = D.cellMeta(ic, 'opaqueSource');
              const icComputed = D.cellMeta(ic, 'computedWrite');
              if (icAny) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny;
              }
              if (icOpaque) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icOpaque) : icOpaque;
              }
              if (icComputed) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icComputed) : icComputed;
              }
              if (D.cellMeta(ic, 'widened')) {
                sizeExact = false;
                if (!spMeta.any) spMeta.any = D.opaque([], 'String', loc);
              }
              for (const k in ic.fields) {
                if (ic.nonEnum && ic.nonEnum.has(k)) continue;
                const ma = !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
                if (ma) sizeExact = false;
                recordEntry(k, ic.fields[k], ma);
              }
            } else {
              initTainted = true;
              sizeExact = false;
            }
          }
        } else {
          initTainted = true;
          sizeExact = false;
        }
      }
      if (initTainted) {
        spMeta.tainted = D.concrete(true, 'boolean', loc);
      }
      if (hasDupKeys) {
        spMeta.dupKeys = D.concrete(true, 'boolean', loc);
      }
      const spFields = Object.create(null);
      spFields.size = sizeExact
        ? D.withFormula(D.concrete(pairCount, 'number', loc), SMT.mkConst(pairCount))
        : D.interval(0, Infinity, loc, undefined, true);
      const spCellObj = {
        kind: 'URLSearchParams',
        fields: Object.freeze(spFields),
        typeName: 'URLSearchParams',
        origin: loc,
      };
      if (Object.keys(spEntries).length > 0) spCellObj.entries = Object.freeze(spEntries);
      if (Object.keys(spMeta).length > 0) spCellObj.meta = Object.freeze(spMeta);
      if (spMaybeAbsent.size > 0) spCellObj.maybeAbsentEntries = D.freezeSet(spMaybeAbsent);
      state = writeHeapCell(state, spId, Object.freeze(spCellObj));
      let spRef = D.objectRef(spId, 'URLSearchParams', loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        spRef = D.withLabels(spRef, reached.labels);
        if (reached.chainIds.length > 0) spRef = D.withAssumptionIds(spRef, reached.chainIds);
      }
      return { state, value: spRef };
    }
  
    // Builtin `new XMLHttpRequest()` — unique live cell so `open`,
    // `setRequestHeader`, and `send` correlate per-instance via `thisArg.objId`.
    if (ctorValue && (ctorValue.typeName === 'GlobalXMLHttpRequestCtor' || ctorValue.globalName === 'XMLHttpRequest')) {
      const xhrId = siteObjId(ctx, state, instr, 'nxhr');
      noteObjectAllocation(ctx, state, xhrId);
      const xhrFields = Object.create(null);
      xhrFields.responseType = D.concrete('', 'string', loc);
      xhrFields.withCredentials = D.concrete(false, 'boolean', loc);
      xhrFields.timeout = D.concrete(0, 'number', loc);
      const xhrCell = Object.freeze({
        kind: 'XMLHttpRequest',
        fields: Object.freeze(xhrFields),
        typeName: 'XMLHttpRequest',
        origin: loc,
      });
      state = writeHeapCell(state, xhrId, xhrCell);
      const xhrRef = D.withLabels(
        D.objectRef(xhrId, 'XMLHttpRequest', loc),
        D.freezeSet(['network'])
      );
      return { state, value: xhrRef };
    }
  
    // Builtin `new MessageChannel()` — allocates linked `port1` and `port2` cells
    // so `port1.postMessage(x)` delivers directly to `port2.onmessage` / listeners.
    if (ctorValue && (ctorValue.typeName === 'GlobalMessageChannelCtor' || ctorValue.globalName === 'MessageChannel')) {
      const mcId = siteObjId(ctx, state, instr, 'nmc');
      const p1Id = siteObjId(ctx, state, instr, 'mp1');
      const p2Id = siteObjId(ctx, state, instr, 'mp2');
      const p1Cell = Object.freeze({
        kind: 'MessagePort',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ peerPort: D.concrete(p2Id, 'string', loc) }),
        typeName: 'MessagePort',
        origin: loc,
      });
      const p2Cell = Object.freeze({
        kind: 'MessagePort',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ peerPort: D.concrete(p1Id, 'string', loc) }),
        typeName: 'MessagePort',
        origin: loc,
      });
      state = writeHeapCell(state, p1Id, p1Cell);
      state = writeHeapCell(state, p2Id, p2Cell);
      const mcCell = Object.freeze({
        kind: 'MessageChannel',
        fields: Object.freeze({
          port1: D.objectRef(p1Id, 'MessagePort', loc),
          port2: D.objectRef(p2Id, 'MessagePort', loc),
        }),
        typeName: 'MessageChannel',
        origin: loc,
      });
      state = writeHeapCell(state, mcId, mcCell);
      return { state, value: D.objectRef(mcId, 'MessageChannel', loc) };
    }
  
    // Builtin `new BroadcastChannel(name)` — live cell keyed by channel name so
    // `tx.postMessage(x)` delivers to peer `BroadcastChannel(name)` instances.
    if (ctorValue && (ctorValue.typeName === 'GlobalBroadcastChannelCtor' || ctorValue.globalName === 'BroadcastChannel')) {
      const nameArg = unwrapPromiseValue(effectiveArgs[0]) || D.concrete('', 'string', loc);
      const bcId = siteObjId(ctx, state, instr, 'nbc');
      const bcFields = Object.create(null);
      bcFields.name = nameArg;
      const bcCell = Object.freeze({
        kind: 'BroadcastChannel',
        fields: Object.freeze(bcFields),
        meta: Object.freeze({ channelName: nameArg }),
        typeName: 'BroadcastChannel',
        origin: loc,
      });
      state = writeHeapCell(state, bcId, bcCell);
      return { state, value: D.objectRef(bcId, 'BroadcastChannel', loc) };
    }
  
    // Class objects: when a class is lowered via ClassDeclaration,
    // the class name is bound to a heap-allocated object with
    // `meta.ctor` pointing at the real constructor closure.
    // If extends is present, the class object also has
    // `meta.parent` pointing at the parent class object.
    //
    // When the ctor value is a class ObjectRef, we collect the
    // ctor chain by walking `meta.parent` from root to leaf so the
    // parent's constructor body runs before the child's (matching
    // JS's `super()` semantics: the parent initialises its
    // instance fields first, then the child overrides/adds its
    // own).
    const classCtorValue = ctorValue;
    const extractClassChain = (clsVal) => {
      if (!clsVal || clsVal.kind !== D.V.OBJECT || !clsVal.objId) return null;
      const cell = D.overlayGet(state.heap, clsVal.objId);
      const cellCtor = D.cellMeta(cell, 'ctor');
      if (!cell || !cellCtor) return null;
      const typeLabel = (clsVal.typeName && clsVal.typeName.startsWith('class:'))
        ? clsVal.typeName.slice('class:'.length) : null;
      const cells = [];
      const ids = [];
      let cur = clsVal;
      const seen = new Set();
      while (cur && cur.kind === D.V.OBJECT && !seen.has(cur.objId)) {
        seen.add(cur.objId);
        const c = D.overlayGet(state.heap, cur.objId);
        if (!c || !D.cellMeta(c, 'ctor')) break;
        cells.unshift(c);
        ids.unshift(cur.objId);
        cur = D.cellMeta(c, 'parent') || null;
      }
      return { cellCtor, typeLabel, cells, ids, baseTail: cur };
    };
    let classTypeName = null;
    let ctorClassChainCells = null; // constructor class cells ordered root-first (private slots & super chain)
    let ctorChain = null;           // ctors to invoke ordered root-first
    let builtinBaseCtor = null;     // built-in the chain's root class extends (`class Q extends Array`)
    let chainHasExplicitSuper = false;
    const ctorClassInfo = extractClassChain(ctorValue);
    if (ctorClassInfo) {
      classTypeName = ctorClassInfo.typeLabel;
      ctorClassChainCells = ctorClassInfo.cells;
      const cur = ctorClassInfo.baseTail;
      if (cur && cur.kind !== D.V.BOTTOM && !(cur.kind === D.V.CONCRETE && cur.value == null) &&
          TDB.builtinNameOf(ctx.typeDB, cur)) {
        builtinBaseCtor = cur;
      }
      // Build ctorChain walking leaf-to-root, stopping as soon as a
      // constructor contains an explicit `super(...)` call (which will
      // invoke its parent constructor directly with the exact args).
      ctorChain = [];
      for (let i = ctorClassChainCells.length - 1; i >= 0; i--) {
        const cv = D.cellMeta(ctorClassChainCells[i], 'ctor');
        ctorChain.unshift(cv);
        const cfn = (cv && cv.kind === D.V.CLOSURE && cv.functionId)
          ? getFunctionById(ctx.module, cv.functionId)
          : null;
        if (cfn && cfn.hasExplicitSuper) { chainHasExplicitSuper = true; break; }
      }
      ctorValue = ctorClassInfo.cellCtor;
    }
    // ECMA-262 §10.2.2: prototype & classChain (`instanceof`, prototype methods)
    // come from `newTarget` (`Reflect.construct(A, args, B)` -> `B.prototype`),
    // while constructor execution and private fields come from `target` (`A`).
    const protoOwner = effectiveNewTarget || classCtorValue;
    const protoClassInfo = (protoOwner === classCtorValue)
      ? ctorClassInfo
      : extractClassChain(protoOwner);
    const classChainCells = protoClassInfo ? protoClassInfo.cells : null;
    const classChainIds = protoClassInfo ? protoClassInfo.ids : null;
    if (protoOwner !== classCtorValue) {
      classTypeName = protoClassInfo ? protoClassInfo.typeLabel : null;
    }
  
    const chainEntries = [];
    if (ctorChain) {
      for (const cv of ctorChain) {
        let fn = null;
        if (cv && cv.kind === D.V.CLOSURE && cv.functionId) {
          fn = getFunctionById(ctx.module, cv.functionId);
        }
        if (fn && fn.cfg) chainEntries.push({ fn, closure: cv });
      }
    } else {
      let calleeFn = null;
      if (ctorValue && ctorValue.kind === D.V.CLOSURE && ctorValue.functionId) {
        calleeFn = getFunctionById(ctx.module, ctorValue.functionId);
      } else if (
        instr.calleeName &&
        (!ctorValue || ctorValue.kind === D.V.BOTTOM ||
         (ctorValue.kind === D.V.OPAQUE && !ctorValue.typeName))
      ) {
        calleeFn = resolveUserFunctionByName(ctx, instr.calleeName);
      }
      if (calleeFn && calleeFn.cfg) chainEntries.push({ fn: calleeFn, closure: ctorValue });
    }
  
    if (chainEntries.length === 0) {
      const ctorVariants = ctorValue ? D.disjunctVariants(ctorValue) : [null];
      const tdbValues = [];
      let tdbState = state;
      for (const cv of ctorVariants) {
        const r = resolveCallReturnViaDB(ctx, tdbState, newInstr, null, effectiveArgs, loc, cv, true);
        if (r) {
          tdbState = applyCallWrites(ctx, tdbState, null, effectiveArgs, r.desc, loc);
          tdbValues.push(r.value);
        }
      }
      if (tdbValues.length > 0) {
        const outVal = tdbValues.length === 1 ? tdbValues[0] : D.disjunct(tdbValues, loc);
        return { state: tdbState, value: outVal };
      }
    }
  
    let typeName = classTypeName || ctorTypeName(ctx, protoOwner || ctorValue, instr);
    // Avoid colliding a user constructor's inferred name (e.g. `new lib.Request()`)
    // with a built-in Web API TypeDB interface (`Request`, `Response`, `Event`).
    if (chainEntries.length > 0 && !classTypeName && typeName &&
        ctx.typeDB && ctx.typeDB.types && hasOwn(ctx.typeDB.types, typeName)) {
      typeName = 'Object';
    }
    const objId = siteObjId(ctx, state, instr, 'n');
    let thisRef = D.objectRef(objId, typeName, loc);
    // `new X(tainted)` where X is not analysable: the arguments have
    // left the analysed code. The instance keeps their labels, and the
    // hand-off is recorded as a taint escape.
    if (chainEntries.length === 0 && !classTypeName &&
        (!ctorValue || ctorValue.kind === D.V.TOP || ctorValue.kind === D.V.BOTTOM ||
         (ctorValue.kind === D.V.OPAQUE && (!ctorValue.typeName || !hasOwn(ctx.typeDB.types || {}, ctorValue.typeName))))) {
      const reachedArgs = collectReachableHeapTaint(state, effectiveArgs);
      const hasMutableObjArg = effectiveArgs.some(av => av && D.disjunctVariants(av).some(v =>
        v && v.kind === D.V.OBJECT && v.objId &&
        !v.objId.startsWith('builtin:') && !v.objId.startsWith('dom:') && !v.objId.startsWith('env:')
      ));
      if (reachedArgs.labels.size > 0 || hasMutableObjArg) {
        if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'NEW', ctorValue);
        const a = ctx.assumptions.raise(
          REASONS.OPAQUE_CALL,
          'construction with an unresolved or unanalysed constructor — the instance conservatively inherits all argument labels',
          loc,
          { chain: reachedArgs.chainIds.length > 0 ? reachedArgs.chainIds : undefined }
        );
        if (reachedArgs.labels.size > 0) {
          recordCallTaintEscapes(ctx, state, newInstr, loc, ctorValue, null, effectiveArgs,
            unresolvedCalleeReason(ctx, ctorValue), a.id);
        }
        state = applyOpaqueCallArgEffects(ctx, state, effectiveArgs, a.id, loc);
        thisRef = D.withAssumptionIds(D.withLabels(thisRef, reachedArgs.labels), reachedArgs.chainIds.concat([a.id]));
      }
    }
    const existingCtorCell = D.overlayGet(state.heap, objId);
    const existedBefore = !!existingCtorCell;
    noteObjectAllocation(ctx, state, objId);
    let newState = initHeapCell(state, objId, typeName);
    if (existedBefore && existingCtorCell && !existingCtorCell.isSummary) {
      newState = replaceHeapCell(newState, objId, Object.freeze(Object.assign({}, existingCtorCell, { isSummary: true })), false);
    }

    // Link `[[Prototype]]` (`cell.proto` / `cell.protos`) on instances of user
    // constructors (`new Foo()` -> `Foo.prototype`, honoring reassigned or
    // disjunctive `Foo.prototype = p`, and `Reflect.construct(Ctor, args, NewTarget)`
    // -> `NewTarget.prototype` per ECMA-262 §10.2.2).
    if (protoOwner) {
      const protoSet = new Set();
      let sawProtoOwner = false;
      for (const pov of D.disjunctVariants(protoOwner)) {
        if (pov && pov.kind === D.V.CLOSURE && pov.fnCell) {
          sawProtoOwner = true;
          const fnCell = D.overlayGet(newState.heap, pov.fnCell);
          const customProto = fnCell && fnCell.fields && fnCell.fields.prototype;
          let added = false;
          if (customProto) {
            for (const pv of D.disjunctVariants(customProto)) {
              if (pv && pv.kind === D.V.OBJECT && pv.objId) { protoSet.add(pv.objId); added = true; }
              else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) { protoSet.add(null); added = true; }
              else { protoSet.add(pov.fnCell + ':proto'); added = true; }
            }
          }
          if (!added) protoSet.add(pov.fnCell + ':proto');
        } else if (pov && pov.kind === D.V.OBJECT && pov.objId) {
          const pc = D.overlayGet(newState.heap, pov.objId);
          const customProto = pc && pc.fields && pc.fields.prototype;
          let added = false;
          if (customProto) {
            sawProtoOwner = true;
            for (const pv of D.disjunctVariants(customProto)) {
              if (pv && pv.kind === D.V.OBJECT && pv.objId) { protoSet.add(pv.objId); added = true; }
              else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) { protoSet.add(null); added = true; }
            }
          }
          if (!added && pc && D.cellMeta(pc, 'ctor')) {
            sawProtoOwner = true;
            protoSet.add(pov.objId + ':proto');
          }
        }
      }
      if (sawProtoOwner && protoSet.size > 0) {
        const instCell0 = D.overlayGet(newState.heap, objId);
        if (instCell0) {
          const nextInst = Object.assign({}, instCell0);
          D.applyProtoSet(nextInst, protoSet, false);
          newState = replaceHeapCell(newState, objId, Object.freeze(nextInst), existedBefore);
        }
      }
    }
  
    // Install prototype methods, accessors, and symbols from `newTarget`'s
    // class chain (root-to-leaf) and private methods/accessors from `target`'s
    // class chain so `Reflect.construct(A, args, B)` exposes `B.prototype` and
    // `instanceof B` while running `A`'s constructor and private slots.
    if ((classChainCells && classChainCells.length > 0) ||
        (ctorClassChainCells && ctorClassChainCells.length > 0)) {
      const instCell = D.overlayGet(newState.heap, objId);
      if (instCell) {
        const publicProtoPairs = [
          ['protoFields', 'fields', true],
          ['protoGetters', 'getters', true],
          ['protoSetters', 'setters', true],
          ['protoSymbols', 'symbols', false],
          ['protoSymbolGetters', 'symbolGetters', false],
          ['protoSymbolSetters', 'symbolSetters', false],
        ];
        const privateProtoPairs = [
          ['protoPrivates', 'privates', false],
          ['protoPrivateGetters', 'privateGetters', false],
          ['protoPrivateSetters', 'privateSetters', false],
        ];
        const mapUpdates = Object.create(null);
        let anyMapUpdate = false;
        let protoNonEnum = null;
        const applyPairs = (cellsList, pairs) => {
          if (!cellsList) return;
          for (const clsCell of cellsList) {
            if (!clsCell) continue;
            for (let pi = 0; pi < pairs.length; pi++) {
              const [srcMap, dstMap, markNonEnum] = pairs[pi];
              const src = clsCell[srcMap];
              if (!src) continue;
              if (!mapUpdates[dstMap]) mapUpdates[dstMap] = Object.create(null);
              for (const mName in src) {
                mapUpdates[dstMap][mName] = src[mName];
                anyMapUpdate = true;
                if (markNonEnum) {
                  if (!protoNonEnum) protoNonEnum = new Set(instCell.nonEnum || []);
                  protoNonEnum.add(mName);
                }
                // Subclass method overrides parent getter/setter and vice versa.
                if (dstMap === 'fields') {
                  if (!mapUpdates.getters) mapUpdates.getters = Object.create(null);
                  if (!mapUpdates.setters) mapUpdates.setters = Object.create(null);
                  mapUpdates.getters[mName] = undefined;
                  mapUpdates.setters[mName] = undefined;
                } else if (dstMap === 'getters' || dstMap === 'setters') {
                  if (!mapUpdates.fields) mapUpdates.fields = Object.create(null);
                  mapUpdates.fields[mName] = undefined;
                }
              }
            }
          }
        };
        applyPairs(classChainCells, publicProtoPairs);
        applyPairs(ctorClassChainCells, privateProtoPairs);
        if (anyMapUpdate || (classChainIds && classChainIds.length > 0)) {
          const extra = {};
          if (protoNonEnum && protoNonEnum.size > 0) extra.nonEnum = D.freezeSet(protoNonEnum);
          if (classChainIds && classChainIds.length > 0) extra.classChain = Object.freeze(classChainIds);
          const updatedCell = D.cellPatchMaps(instCell, anyMapUpdate ? mapUpdates : null, extra);
          newState = replaceHeapCell(newState, objId, updatedCell, existedBefore);
        }
      }
    }
  
    // The chain ends in a built-in and no constructor calls `super(…)`
    // itself: the implicit constructors forward the `new` arguments to
    // it. (An explicit `super(…)` reaches the built-in from applyCall.)
    if (builtinBaseCtor && !chainHasExplicitSuper) {
      newState = await adoptBuiltinInstance(ctx, newState, instr, thisRef, builtinBaseCtor, effectiveArgs, loc);
    }

    const mergedLiveSlots = buildMergedLiveSlots(ctx, state, instr);
    const callbacksBefore = ctx && ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
  
    let lastExitState = null;
    let lastExitVariants = null;
    let lastFn = null;
    let lastCachedReturn = null;
    let anyThrownVal = null;
    const valHasRefinedPropsCtor = (root, entryMutCount) => {
      if (!root || !ctx.gens.hasRefinements) return false;
      const epMap = ctx.gens.refinementEpoch;
      const wantEp = entryMutCount != null ? entryMutCount : (ctx._mutCount || 0);
      if (root.refinedProps && epMap.get(root.refinedProps) === wantEp) return true;
      if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return false;
      const st = [root];
      const seen = new Set();
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.refinedProps && epMap.get(v.refinedProps) === wantEp) return true;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) st.push(v.variants[i]);
        } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
          for (let i = 0; i < v.captures.length; i++) {
            const cv = v.captures[i] && v.captures[i].value;
            if (cv) st.push(cv);
          }
        }
      }
      return false;
    };
    const computeCtorReturn = (ctorFn, exitSt) => {
      if (!ctorFn || !exitSt || !ctorFn.returns || ctorFn.returns.length === 0) return null;
      let nonPrimRet = null;
      let hasPrimRet = false;
      for (const retReg of ctorFn.returns) {
        const v = D.getReg(exitSt, retReg);
        if (!v || v.kind === D.V.BOTTOM) continue;
        for (const variant of D.disjunctVariants(v)) {
          if (!variant || variant.kind === D.V.BOTTOM) continue;
          if (variant.kind === D.V.OBJECT || variant.kind === D.V.CLOSURE) {
            nonPrimRet = nonPrimRet ? D.join(nonPrimRet, variant) : variant;
          } else {
            hasPrimRet = true;
          }
        }
      }
      return nonPrimRet ? { nonPrimRet, hasPrimRet } : null;
    };
    for (const entry of chainEntries) {
      const fn = entry.fn;
      const closure = entry.closure;
      if (!ctx._invokedFns) ctx._invokedFns = new Set();
      ctx._invokedFns.add(fn.id);
      let calleeInit = D.createStateSharingHeap(newState);
      const closureCaptures = (closure && closure.captures) || fn.captures || [];
      for (const cap of closureCaptures) {
        if (!cap || cap.innerReg == null) continue;
        const val = resolveCaptureValue(ctx, state, instr, cap);
        if (val) {
          calleeInit = D.setReg(calleeInit, cap.innerReg, val);
        }
      }
      if (fn.selfReg != null && closure) {
        calleeInit = D.setReg(calleeInit, fn.selfReg, closure);
      }
      if (fn.thisReg != null) {
        calleeInit = D.setReg(calleeInit, fn.thisReg, thisRef);
      }
      if (fn.newTargetReg != null) {
        calleeInit = D.setReg(calleeInit, fn.newTargetReg, effectiveNewTarget || D.concrete(undefined, undefined, loc));
      }
      const spreadTail = getSpreadTail(effectiveArgs);
      const restIdx = fn.restParamIndex != null ? fn.restParamIndex : -1;
      const normalParamCount = restIdx >= 0 ? restIdx : fn.params.length;
      for (let i = 0; i < normalParamCount && i < fn.params.length; i++) {
        const paramReg = fn.params[i];
        let argValue;
        if (spreadTail && i >= spreadTail.tailStart) {
          argValue = i < spreadTail.minLen
            ? spreadTail.tail
            : D.join(spreadTail.tail, D.concrete(undefined, undefined, loc));
        } else {
          argValue = effectiveArgs[i] || D.concrete(undefined, undefined, loc);
        }
        calleeInit = D.setReg(calleeInit, paramReg, argValue);
      }
      if (restIdx >= 0 && restIdx < fn.params.length) {
        const restParamReg = fn.params[restIdx];
        const tailArgs = effectiveArgs.slice(restIdx);
        const restObj = allocRestArray(ctx, newState, instr, tailArgs, loc, spreadTail, restIdx);
        calleeInit = writeHeapCell(calleeInit, restObj.objId, restObj.cell);
        calleeInit = D.setReg(calleeInit, restParamReg, restObj.ref);
      }
      // Compute fingerprint AFTER binding params and captures into calleeInit!
      const ctorArgsFp = buildArgsFingerprint(fn, calleeInit, closureCaptures, thisRef, false, effectiveArgs, true);
      const activeForInKey = typeof ctx._activeForInKey === 'string' ? ctx._activeForInKey : null;
      const isRecursiveCtor = !!(newState.callStack && newState.callStack.some(f => f && f.funcId === fn.id));
      const ctorFrame = {
        funcId: fn.id,
        argsFp: ctorArgsFp,
        callSiteId: instr._id,
        forInKey: activeForInKey,
        isRecursive: isRecursiveCtor,
        thisVal: thisRef,
        usesThis: !!(effectSummaryOf(ctx, fn).usesThis),
      };
      if (D.callStackContains(newState, ctorFrame)) continue;
      const ctorCallerPath = ctx.currentPath || null;
      if (ctorCallerPath) calleeInit = D.withPath(calleeInit, ctorCallerPath);
      calleeInit = D.pushCallStack(calleeInit, ctorFrame);

      const parentReadLog = newState.heap ? newState.heap._readLog : undefined;
      const parentSlotReadLog = ctx._slotReadLog || null;
      const rawPreCtorHeap = D.overlayWithoutReadLog(calleeInit.heap);
      const ctorCacheAllowed = !fn.isGenerator &&
        (ctx.accept == null || ctx.accept.has(REASONS.SUMMARY_REUSED));
      let inputsHaveRefProps = false;
      if (ctx.gens.hasRefinements) {
        if (valHasRefinedPropsCtor(thisRef) || valHasRefinedPropsCtor(effectiveNewTarget)) {
          inputsHaveRefProps = true;
        }
        if (!inputsHaveRefProps && effectiveArgs) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) {
            if (valHasRefinedPropsCtor(effectiveArgs[ai])) { inputsHaveRefProps = true; break; }
          }
        }
        if (!inputsHaveRefProps && closureCaptures) {
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            if (valHasRefinedPropsCtor(closureCaptures[ci] && closureCaptures[ci].value)) {
              inputsHaveRefProps = true; break;
            }
          }
        }
      }
      const preEp = snapshotEpochs(ctx);
      const epochKey = epochCacheTag(preEp, inputsHaveRefProps);
      const pathKey = ctorCallerPath ? ctorCallerPath.expr : '';
      const ntTag = effectiveNewTarget ? ('|nt=' + D.valueFingerprint(effectiveNewTarget, true)) : '';
      const fkTag = activeForInKey ? ('|fk=' + activeForInKey) : '';
      const ctorFpKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=' + pathKey + epochKey + '|cs=' + instr._id + fkTag;
      const ctorFpAnyPKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=*' + epochKey + '|cs=' + instr._id + fkTag;

      const matchSlotSnap = (snap) => {
        if (!snap || snap.length === 0) return true;
        for (let si = 0; si < snap.length; si += 2) {
          const cur = readLiveSlotFrame(mergedLiveSlots, snap[si]);
          const prev = snap[si + 1];
          if (cur === prev) continue;
          if (!cur || !prev || !D.equals(cur, prev)) return false;
        }
        return true;
      };
      let ctorCacheHit = null;
      let ctorMissReason = null;
      const trackCtorMiss = !!(ctx && ctx.profiler);
      if (ctorCacheAllowed && fn._ctorSummaryCache) {
        if (trackCtorMiss && fn._ctorSummaryCache.size === 0) ctorMissReason = 'cold';
        let heapLookupCache = null;
        const readCellCached = (k) => {
          if (heapLookupCache) {
            const h = heapLookupCache.get(k);
            if (h !== undefined) return h === null ? undefined : h;
            const c = D.overlayGetRaw(rawPreCtorHeap, k);
            heapLookupCache.set(k, c === undefined ? null : c);
            return c;
          }
          return D.overlayGetRaw(rawPreCtorHeap, k);
        };
        const matchEntry = (ce) => {
          if (ce.requiredMutCount != null && ce.requiredMutCount !== preEp.mutCount) {
            if (trackCtorMiss) ctorMissReason = 'mutCountDiff';
            return false;
          }
          const snap = ce.readSnap;
          const hotIdx = ce._hotIdx || 0;
          if (hotIdx < snap.length) {
            const hc = readCellCached(snap[hotIdx]);
            const hCached = snap[hotIdx + 1];
            if (hc !== hCached && !D.cellsEquivalentForCache(hc, hCached)) {
              if (trackCtorMiss) ctorMissReason = 'heapCellDiff';
              return false;
            }
          }
          for (let si = 0; si < snap.length; si += 2) {
            if (si === hotIdx) continue;
            const curCell = readCellCached(snap[si]);
            const cachedCell = snap[si + 1];
            if (curCell !== cachedCell && !D.cellsEquivalentForCache(curCell, cachedCell)) {
              ce._hotIdx = si;
              if (trackCtorMiss) ctorMissReason = 'heapCellDiff';
              return false;
            }
          }
          if (!matchSlotSnap(ce.slotReadSnap)) {
            if (trackCtorMiss) ctorMissReason = 'slotDiff';
            return false;
          }
          return true;
        };
        const matchBucket = (bKey) => {
          const bucket = fn._ctorSummaryCache.get(bKey);
          if (!bucket) return null;
          if (!heapLookupCache) heapLookupCache = new Map();
          if (bucket.byFirst) {
            for (const [firstId, fpMap] of bucket.byFirst) {
              const curCell = readCellCached(firstId);
              const list = fpMap.get(D.cellCacheFingerprint(curCell));
              if (!list) {
                if (trackCtorMiss && !ctorMissReason) ctorMissReason = 'heapCellDiff';
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchEntry(list[bi])) return list[bi];
              }
            }
          }
          if (bucket.empty) {
            for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
              const ce = bucket.empty[bi];
              if (ce.requiredMutCount != null && ce.requiredMutCount !== preEp.mutCount) {
                if (trackCtorMiss) ctorMissReason = 'mutCountDiff';
                continue;
              }
              if (!matchSlotSnap(ce.slotReadSnap)) {
                if (trackCtorMiss) ctorMissReason = 'slotDiff';
                continue;
              }
              return ce;
            }
          }
          return null;
        };
        ctorCacheHit = matchBucket(ctorFpKey) || matchBucket(ctorFpAnyPKey);
        if (!ctorCacheHit && trackCtorMiss && !ctorMissReason) ctorMissReason = 'argsOrPathMiss';
      } else if (trackCtorMiss) {
        ctorMissReason = ctorCacheAllowed ? 'cold' : 'ineligible';
      }

      if (ctx && ctx.profiler) {
        if (ctorCacheHit) profilerRecordSummaryHit(ctx.profiler, fn);
        else profilerRecordSummaryMiss(ctx.profiler, fn, ctorMissReason);
      }
      if (ctorCacheHit) {
        if (ctorCacheHit.mutatedRefinements && ctx.gens.hasRefinements) {
          ctx._mutCount = (ctx._mutCount || 0) + 1;
        }
        if (parentReadLog !== undefined && ctorCacheHit.readSnap) {
          for (let si = 0; si < ctorCacheHit.readSnap.length; si += 2) {
            const rk = ctorCacheHit.readSnap[si];
            parentReadLog.add(rk);
            if (parentReadLog._full) parentReadLog._full.add(rk);
          }
        }
        if (parentSlotReadLog && ctorCacheHit.slotReadSnap) {
          for (let si = 0; si < ctorCacheHit.slotReadSnap.length; si += 2) {
            parentSlotReadLog.add(ctorCacheHit.slotReadSnap[si]);
          }
        }
        ctx.assumptions.raise(
          REASONS.SUMMARY_REUSED,
          'constructor call to `' + (fn.name || fn.id) + '` replayed from summary cache instead of walking fresh',
          loc
        );
        if (ctorCacheHit.writtenHeapKeys && ctx._singletonObjIds && ctx._singletonObjIds.size > 0) {
          for (let wi = 0; wi < ctorCacheHit.writtenHeapKeys.length; wi++) {
            const wk = ctorCacheHit.writtenHeapKeys[wi];
            if (D.overlayGetRaw(rawPreCtorHeap, wk)) {
              ctx._singletonObjIds.delete(wk);
              if (!ctx._multiAllocObjIds) ctx._multiAllocObjIds = new Set();
              ctx._multiAllocObjIds.add(wk);
            }
          }
        }
        let nextHeap = rawPreCtorHeap;
        if (ctorCacheHit.writtenPatch && ctorCacheHit.writtenPatch.size > 0) {
          nextHeap = D.overlayMergeMap(nextHeap, ctorCacheHit.writtenPatch);
        }
        if (ctorCacheHit.deletedKeys) {
          for (let di = 0; di < ctorCacheHit.deletedKeys.length; di++) {
            nextHeap = D.overlayDelete(nextHeap, ctorCacheHit.deletedKeys[di]);
          }
        }
        if (parentReadLog !== undefined) nextHeap = D.overlayWithReadLog(nextHeap, parentReadLog);
        newState = D.withHeap(newState, nextHeap);
        lastExitState = null;
        lastExitVariants = null;
        lastFn = fn;
        lastCachedReturn = ctorCacheHit.ctorReturn;
        if (ctorCacheHit.thrownValue && ctorCacheHit.thrownValue.kind !== D.V.BOTTOM) {
          anyThrownVal = anyThrownVal ? D.join(anyThrownVal, ctorCacheHit.thrownValue) : ctorCacheHit.thrownValue;
          markEscapedArgsValue(ctx, ctorCacheHit.thrownValue, true);
          if (ctorCacheHit.alwaysThrows) {
            if (ctorCacheHit.thrownPatch && ctorCacheHit.thrownPatch.size > 0) {
              let th = D.overlayMergeMap(rawPreCtorHeap, ctorCacheHit.thrownPatch);
              if (parentReadLog !== undefined) th = D.overlayWithReadLog(th, parentReadLog);
              newState = D.withHeap(newState, th);
            }
            newState = markDefiniteThrow(ctx, newState, ctorCacheHit.thrownValue, loc);
            return { state: newState, value: D.bottom() };
          }
          if (ctorCacheHit.thrownPatch && ctorCacheHit.thrownPatch.size > 0) {
            let heapUpdates = null;
            for (const [k, tc] of ctorCacheHit.thrownPatch) {
              if (!tc) continue;
              const pc = D.overlayGet(rawPreCtorHeap, k);
              if (tc === pc) continue;
              const sc = D.overlayGet(newState.heap, k);
              if (tc === sc) continue;
              if (!pc || !sc) {
                const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
                if (merged !== sc) {
                  if (!heapUpdates) heapUpdates = new Map();
                  heapUpdates.set(k, merged);
                }
                continue;
              }
              if (!tc.fields) continue;
              let nf = null;
              for (const f in tc.fields) {
                const tv = tc.fields[f];
                const sv = sc.fields ? sc.fields[f] : undefined;
                if (tv === sv) continue;
                const pv = pc.fields ? pc.fields[f] : undefined;
                if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
                const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
                if (jv !== sv) {
                  if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
                  nf[f] = jv;
                }
              }
              if (nf) {
                const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
                if (!heapUpdates) heapUpdates = new Map();
                heapUpdates.set(k, updated);
              }
            }
            if (heapUpdates) {
              newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
            }
          }
          newState = D.addPendingThrown(newState, ctorCacheHit.thrownValue);
        } else if (ctorCacheHit.mayThrow) {
          newState = markMayThrow(newState);
        }
        continue;
      }

      const ctorReadLog = (ctorCacheAllowed || parentReadLog !== undefined) ? D.createReadLog() : null;
      const ctorSlotReadLog = (ctorCacheAllowed || parentSlotReadLog) ? new Set() : null;
      if (ctorReadLog) {
        calleeInit = D.withHeap(calleeInit, D.overlayWithReadLog(rawPreCtorHeap, ctorReadLog));
      }
      const savedFrame = pushFrameEnv(ctx, {
        _activeForInKey: null,
        _currentThisValue: thisRef,
        _currentNewTarget: effectiveNewTarget || D.concrete(undefined, undefined, loc),
        _liveSlots: mergedLiveSlots,
        _slotReadLog: ctorSlotReadLog,
        _currentEffectiveArgs: effectiveArgs,
        _frameArgsIds: null,
        _sameValRegPairs: null,
      });
      const flowsBefore = ctx._flowEmitCount || 0;
      const cbsBefore = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const pathObsBefore = ctx._pathObsSeq || 0;
      let calleeResult;
      try {
        const analyse = getAnalyseFunction(ctx);
        calleeResult = await analyse(ctx.module, fn, calleeInit, ctx);
      } finally {
        popFrameEnv(ctx, savedFrame);
      }
      if (ctorReadLog && parentReadLog !== undefined) {
        if (ctorReadLog._fullScan) {
          parentReadLog._fullScan = true;
        } else {
          for (const rk of ctorReadLog) {
            parentReadLog.add(rk);
            if (!parentReadLog._full) continue;
            if (!ctorReadLog._full || ctorReadLog._full.has(rk)) {
              parentReadLog._full.add(rk);
            } else if (!parentReadLog._full.has(rk)) {
              const srcFields = ctorReadLog._fields ? ctorReadLog._fields.get(rk) : null;
              if (srcFields) {
                let dstFields = parentReadLog._fields.get(rk);
                if (!dstFields) {
                  dstFields = new Set();
                  parentReadLog._fields.set(rk, dstFields);
                }
                for (const fnm of srcFields) dstFields.add(fnm);
              } else {
                // Struct-only read in ctor: ensure parent tracks struct-only read (empty field set).
                if (!parentReadLog._fields.has(rk)) parentReadLog._fields.set(rk, new Set());
              }
            }
          }
        }
      }
      if (ctorSlotReadLog && parentSlotReadLog && ctorSlotReadLog.size > 0) {
        for (const sk of ctorSlotReadLog) parentSlotReadLog.add(sk);
      }
      const rawExitHeap = (calleeResult && calleeResult.exitState)
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      const rawThrownHeap = (calleeResult && calleeResult.thrownHeap)
        ? D.overlayWithoutReadLog(calleeResult.thrownHeap)
        : null;
      const ctorRet = (calleeResult && calleeResult.exitState)
        ? computeCtorReturn(fn, calleeResult.exitState)
        : null;
      const flowsAfter = ctx._flowEmitCount || 0;
      const cbsAfter = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const postEp = snapshotEpochs(ctx);
      if (ctorCacheAllowed && calleeResult && calleeResult.exitState &&
          flowsAfter === flowsBefore && cbsAfter === cbsBefore &&
          ctorReadLog && !ctorReadLog._fullScan &&
          epochCacheTag(postEp, inputsHaveRefProps) === epochKey) {
        let hasShapeSplit = false;
        if (!existedBefore && !ctorRet && calleeResult.exitVariants && calleeResult.exitVariants.length > 1) {
          let firstSig = null;
          for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
            const vs = calleeResult.exitVariants[vi];
            const c = vs && vs.heap ? D.overlayGet(vs.heap, objId) : null;
            if (!c || !c.fields) { firstSig = null; break; }
            const sig = Object.keys(c.fields).sort().join('\0') + '\x01' +
              (c.maybeAbsentFields && c.maybeAbsentFields.size > 0 ? Array.from(c.maybeAbsentFields).sort().join('\0') : '');
            if (firstSig === null) firstSig = sig;
            else if (firstSig !== sig) { hasShapeSplit = true; break; }
          }
        }
        if (!hasShapeSplit) {
          let readCellHasRefProps = false;
          let slotReadSnap = null;
          if (ctorSlotReadLog && ctorSlotReadLog.size > 0) {
            slotReadSnap = new Array(ctorSlotReadLog.size * 2);
            let ssi = 0;
            for (const sk of ctorSlotReadLog) {
              const sv = readLiveSlotFrame(mergedLiveSlots, sk);
              if (!inputsHaveRefProps && ctx.gens.hasRefinements && sv && valHasRefinedPropsCtor(sv, preEp.mutCount)) {
                readCellHasRefProps = true;
              }
              slotReadSnap[ssi++] = sk;
              slotReadSnap[ssi++] = sv;
            }
          }
          const fpKeys = new Set(ctorReadLog);
          const writtenHeapKeys = rawExitHeap ? Array.from(D.overlaysDelta(rawPreCtorHeap, rawExitHeap).keys) : [];
          let writtenPatch = null;
          let deletedKeys = null;
          if (writtenHeapKeys.length > 0) {
            writtenPatch = new Map();
            for (let wi = 0; wi < writtenHeapKeys.length; wi++) {
              const wk = writtenHeapKeys[wi];
              fpKeys.add(wk);
              const nv = D.overlayGetRaw(rawExitHeap, wk);
              if (nv === undefined) {
                if (!deletedKeys) deletedKeys = [];
                deletedKeys.push(wk);
              } else {
                writtenPatch.set(wk, nv);
              }
            }
          }
          let thrownPatch = null;
          if (rawThrownHeap && rawThrownHeap !== rawPreCtorHeap) {
            const tKeys = Array.from(D.overlaysDelta(rawPreCtorHeap, rawThrownHeap).keys);
            if (tKeys.length > 0) {
              thrownPatch = new Map();
              for (let ti = 0; ti < tKeys.length; ti++) {
                const tk = tKeys[ti];
                fpKeys.add(tk);
                const tv = D.overlayGetRaw(rawThrownHeap, tk);
                if (tv !== undefined) thrownPatch.set(tk, tv);
              }
            }
          }
          const readSnap = new Array(fpKeys.size * 2);
          let si = 0;
          for (const rk of fpKeys) {
            const rc = D.overlayGetRaw(rawPreCtorHeap, rk);
            if (!inputsHaveRefProps && ctx.gens.hasRefinements && rc && rc.fields) {
              for (const fk in rc.fields) {
                if (valHasRefinedPropsCtor(rc.fields[fk], preEp.mutCount)) { readCellHasRefProps = true; break; }
              }
            }
            readSnap[si++] = rk;
            readSnap[si++] = rc;
          }
          const ctorHasThrown = !!(calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM);
          const pathInvariant = (ctx._pathObsSeq || 0) === pathObsBefore && !ctorHasThrown;
          const ce = {
            writtenHeapKeys: writtenHeapKeys.length > 0 ? writtenHeapKeys : null,
            writtenPatch,
            deletedKeys,
            thrownPatch,
            readSnap,
            slotReadSnap,
            requiredMutCount: readCellHasRefProps ? preEp.mutCount : null,
            mutatedRefinements: postEp.mutCount !== preEp.mutCount,
            _hotIdx: 0,
            ctorReturn: ctorRet,
            thrownValue: calleeResult.thrownValue || null,
            alwaysThrows: !!calleeResult.alwaysThrows,
            mayThrow: !!calleeResult.mayThrow,
          };
          if (!fn._ctorSummaryCache) fn._ctorSummaryCache = new Map();
          const storeKey = pathInvariant ? ctorFpAnyPKey : ctorFpKey;
          let bucket = fn._ctorSummaryCache.get(storeKey);
          if (!bucket) {
            bucket = { byFirst: null, empty: null };
            fn._ctorSummaryCache.set(storeKey, bucket);
          }
          if (readSnap.length >= 2) {
            if (!bucket.byFirst) bucket.byFirst = new Map();
            const firstId = readSnap[0];
            let fpMap = bucket.byFirst.get(firstId);
            if (!fpMap) { fpMap = new Map(); bucket.byFirst.set(firstId, fpMap); }
            const firstFp = D.cellCacheFingerprint(readSnap[1]);
            let list = fpMap.get(firstFp);
            if (!list) { list = []; fpMap.set(firstFp, list); }
            list.push(ce);
          } else {
            if (!bucket.empty) bucket.empty = [];
            bucket.empty.push(ce);
          }
        }
      }
      const preCtorHeap = rawPreCtorHeap;
      if (rawExitHeap) {
        const nextHeap = parentReadLog !== undefined
          ? D.overlayWithReadLog(rawExitHeap, parentReadLog)
          : rawExitHeap;
        newState = D.withHeap(newState, nextHeap);
        lastExitState = calleeResult.exitState;
        lastExitVariants = calleeResult.exitVariants || null;
        lastFn = fn;
        lastCachedReturn = null;
      }
      if (calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM) {
        anyThrownVal = anyThrownVal ? D.join(anyThrownVal, calleeResult.thrownValue) : calleeResult.thrownValue;
        markEscapedArgsValue(ctx, calleeResult.thrownValue, true);
        if (calleeResult.alwaysThrows) {
          if (rawThrownHeap) {
            const nextTh = parentReadLog !== undefined
              ? D.overlayWithReadLog(rawThrownHeap, parentReadLog)
              : rawThrownHeap;
            newState = D.withHeap(newState, nextTh);
          }
          newState = markDefiniteThrow(ctx, newState, calleeResult.thrownValue, loc);
          return { state: newState, value: D.bottom() };
        }
        if (rawThrownHeap && rawThrownHeap !== newState.heap) {
          const tDelta = D.overlaysDelta(rawThrownHeap, preCtorHeap);
          let heapUpdates = null;
          for (const k of tDelta.keys) {
            const tc = D.overlayGet(rawThrownHeap, k);
            if (!tc) continue;
            const pc = D.overlayGet(preCtorHeap, k);
            if (tc === pc) continue;
            const sc = D.overlayGet(newState.heap, k);
            if (tc === sc) continue;
            if (!pc || !sc) {
              const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
              if (merged !== sc) {
                if (!heapUpdates) heapUpdates = new Map();
                heapUpdates.set(k, merged);
              }
              continue;
            }
            if (!tc.fields) continue;
            let nf = null;
            for (const f in tc.fields) {
              const tv = tc.fields[f];
              const sv = sc.fields ? sc.fields[f] : undefined;
              if (tv === sv) continue;
              const pv = pc.fields ? pc.fields[f] : undefined;
              if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
              const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
              if (jv !== sv) {
                if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
                nf[f] = jv;
              }
            }
            if (nf) {
              const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
              if (!heapUpdates) heapUpdates = new Map();
              heapUpdates.set(k, updated);
            }
          }
          if (heapUpdates) {
            newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
          }
        }
        newState = D.addPendingThrown(newState, calleeResult.thrownValue);
      } else if (calleeResult && calleeResult.mayThrow) {
        newState = markMayThrow(newState);
      }
    }
  
    // JS `new` semantics: if the constructor explicitly returns a
    // non-primitive object / closure, that return value replaces `this`.
    let resultVal = thisRef;
    const effCtorReturn = lastCachedReturn || computeCtorReturn(lastFn, lastExitState);
    if (effCtorReturn && effCtorReturn.nonPrimRet) {
      resultVal = effCtorReturn.hasPrimRet
        ? D.join(thisRef, effCtorReturn.nonPrimRet)
        : effCtorReturn.nonPrimRet;
    }

    // Preserve correlated own-property shapes of freshly constructed, non-escaped
    // instances across constructor exitVariants (e.g. `{ 0: elem, length: 1 }` vs
    // `{}` inheriting `length: 0`, or `{ ok: true, value }` vs `{ ok: false, error }`)
    // by returning a Disjunct of shape-partitioned heap cells rather than smashing
    // distinct shapes into one cell with `maybeAbsentFields`.
    if (!existedBefore && resultVal && resultVal.kind === D.V.OBJECT && resultVal.objId === objId &&
        lastExitState && lastExitVariants && lastExitVariants.length > 1 &&
        !(ctx && ctx.events.registeredCallbacks && ctx.events.registeredCallbacks.length !== callbacksBefore)) {
      const shapeGroups = new Map();
      let allHaveCell = true;
      for (let vi = 0; vi < lastExitVariants.length; vi++) {
        const vs = lastExitVariants[vi];
        const c = vs && vs.heap ? D.overlayGet(vs.heap, objId) : null;
        if (!c || !c.fields) { allHaveCell = false; break; }
        const ownKeys = Object.keys(c.fields).sort().join('\0');
        const maKeys = c.maybeAbsentFields && c.maybeAbsentFields.size > 0
          ? Array.from(c.maybeAbsentFields).sort().join('\0')
          : '';
        const sig = ownKeys + '\x01' + maKeys;
        const prev = shapeGroups.get(sig);
        shapeGroups.set(sig, prev ? D.joinObject(prev, c, null, null, { typeDB: ctx.typeDB }) : c);
      }
      if (allHaveCell && shapeGroups.size > 1) {
        let escaped = false;
        const seenRefs = new Set();
        const valRefsObj = (rootVal) => {
          if (!rootVal || seenRefs.has(rootVal)) return false;
          const stack = [rootVal];
          while (stack.length > 0) {
            const v = stack.pop();
            if (!v || typeof v !== 'object' || seenRefs.has(v)) continue;
            seenRefs.add(v);
            if (v.kind === D.V.OBJECT && v.objId === objId) return true;
            if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
              for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
            } else if (v.kind === D.V.CLOSURE) {
              if (v.fnCell === objId) return true;
              if (Array.isArray(v.captures)) {
                for (let i = 0; i < v.captures.length; i++) {
                  const cap = v.captures[i];
                  if (!cap) continue;
                  if (cap.envCellId === objId) return true;
                  if (cap.envCellIds && cap.envCellIds.has(objId)) return true;
                  if (cap.value) stack.push(cap.value);
                }
              }
            }
            if (v.boundCall) {
              if (v.boundCall.target) stack.push(v.boundCall.target);
              if (v.boundCall.thisArg) stack.push(v.boundCall.thisArg);
              if (Array.isArray(v.boundCall.args)) {
                for (let i = 0; i < v.boundCall.args.length; i++) stack.push(v.boundCall.args[i]);
              }
            }
            if (v.resolutionValue) stack.push(v.resolutionValue);
            if (v.rejectionValue) stack.push(v.rejectionValue);
            if (v.refinedProps) {
              for (const pk in v.refinedProps) stack.push(v.refinedProps[pk]);
            }
          }
          return false;
        };
        if (anyThrownVal && valRefsObj(anyThrownVal)) escaped = true;
        if (!escaped) {
          const delta = D.overlaysDelta(state.heap, lastExitState.heap);
          for (const dk of delta.keys) {
            if (dk === objId) continue;
            const dc = D.overlayGet(lastExitState.heap, dk);
            if (!dc) continue;
            const pids = D.cellProtoIds(dc);
            for (let pi = 0; pi < pids.length; pi++) {
              if (pids[pi] === objId) { escaped = true; break; }
            }
            if (escaped) break;
            D.forEachCellValue(dc, (v) => {
              if (!escaped && valRefsObj(v)) escaped = true;
            });
            if (escaped) break;
          }
        }
        if (!escaped) {
          // Remove the unreferenced unsplit cell so subsequent invocations at the
          // same call site see `!existedBefore` and continue partitioning by shape.
          newState = D.withHeap(newState, D.overlayDelete(newState.heap, objId));
          const sortedGroups = Array.from(shapeGroups.entries()).sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
          const splitRefs = [];
          for (let gi = 0; gi < sortedGroups.length; gi++) {
            const groupCell = sortedGroups[gi][1];
            const splitId = objId + '#s' + gi;
            noteObjectAllocation(ctx, newState, splitId);
            const prevSplit = D.overlayGet(newState.heap, splitId);
            const finalCell = prevSplit ? D.joinObject(prevSplit, groupCell, null, null, { typeDB: ctx.typeDB }) : groupCell;
            newState = writeHeapCell(newState, splitId, finalCell);
            splitRefs.push(D.objectRef(splitId, thisRef.typeName, thisRef.provenance, thisRef.labels));
          }
          resultVal = D.disjunct(splitRefs, loc);
        }
      }
    }
    markEscapedArgsValue(ctx, resultVal, true);
    return { state: newState, value: resultVal };
  }

  // expandSpreadArgs — expand SpreadElement positions in a call's
  // argument list into positional arguments, invoking ECMAScript iteration
  // (`materializeCustomIterable`) for custom iterables and Proxies, and
  // attaching WeakMap widened-tail metadata whenever an unknown-length
  // iterable is spread.
  async function expandSpreadArgs(ctx, state, instr, argValues, spreadAt, loc, opts) {
    if (!spreadAt || spreadAt.length === 0) return { state, args: argValues, threw: false };
    const arrayLike = !!(opts && opts.arrayLike);
    const out = [];
    const spreadSet = new Set(spreadAt);
    let hasWidened = false;
    let tailStart = 0;
    let minLen = 0;
    let widenedTail = null;
    const addWidened = (val, addMin) => {
      if (!hasWidened) {
        hasWidened = true;
        tailStart = out.length;
      }
      minLen += addMin;
      widenedTail = widenedTail ? D.join(widenedTail, val) : val;
    };

    const expandSingleVariant = async (v, tagIdx) => {
      if (!v || v.kind === D.V.BOTTOM) return { kind: 'throw' };
      if (arrayLike) {
        // ECMA-262 §7.3.19 CreateListFromArrayLike: non-objects throw TypeError.
        if (isDefinitelyNonIterablePrim(v, false)) return { kind: 'throw' };
        if (v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(state.heap, v.objId);
          if (cell && cell.kind !== 'Proxy' && cell.fields) {
            const info = inspectArrayCell(cell);
            if (info.exactLen !== null && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any')) {
              const items = [];
              for (let j = 0; j < info.exactLen; j++) {
                const k = String(j);
                let el;
                if (cell.getters && hasOwn(cell.getters, k)) {
                  const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[k], v, [], loc);
                  state = gr.state;
                  el = gr.value;
                } else {
                  el = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
                }
                if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) {
                  el = D.join(el, D.concrete(undefined, undefined, loc));
                }
                items.push(el);
              }
              return { kind: 'exact', items };
            }
            let tail = info.joinedElems || D.cellMeta(cell, 'any') || null;
            if (cell.getters) {
              for (const gk in cell.getters) {
                if (!/^\d+$/.test(gk)) continue;
                const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[gk], v, [], loc);
                state = gr.state;
                tail = tail ? D.join(tail, gr.value) : gr.value;
              }
            }
            if (!tail) tail = D.opaque([], null, loc);
            const loLen = (cell.fields.length && cell.fields.length.kind === D.V.INTERVAL && cell.fields.length.lo > 0)
              ? Math.floor(cell.fields.length.lo) : 0;
            return { kind: 'widened', prefix: [], tail, minLen: loLen, mayThrow: false };
          }
        }
        const reached = collectReachableHeapTaint(state, [v]);
        return {
          kind: 'widened',
          prefix: [],
          tail: D.opaque(reached.chainIds, null, loc, reached.labels),
          minLen: 0,
          mayThrow: true,
        };
      }

      if (v.kind === D.V.CONCRETE) {
        if (typeof v.value === 'string') {
          const items = [];
          for (const cp of v.value) {
            let ch = D.concrete(cp, 'string', loc, v.labels);
            if (v.assumptionIds) ch = D.withAssumptionIds(ch, v.assumptionIds);
            if (v.sanitizedFor) ch = D.withSanitizedFor(ch, v.sanitizedFor);
            items.push(ch);
          }
          return { kind: 'exact', items };
        }
        if (v.value === null || v.value === undefined || typeof v.value !== 'object') {
          return { kind: 'throw' };
        }
      }
      if (isDefinitelyNonIterablePrim(v, true)) {
        return { kind: 'throw' };
      }
      if ((v.kind === D.V.OPAQUE && v.typeName === 'String') || v.kind === D.V.STR_PATTERN) {
        return {
          kind: 'widened',
          prefix: [],
          tail: D.opaque(v.assumptionIds || [], 'String', loc, v.labels),
          minLen: 0,
          mayThrow: false,
        };
      }
      const web = collectWebPairEntries(ctx, state, v, loc);
      if (web) {
        const wc = (v.kind === D.V.OBJECT && v.objId) ? D.overlayGet(state.heap, v.objId) : null;
        const isExact = !web.hasTainted && !(wc && (
          (wc.maybeAbsentEntries && wc.maybeAbsentEntries.size > 0) ||
          D.cellMeta(wc, 'any') || D.cellMeta(wc, 'keys') || D.cellMeta(wc, 'tainted')
        ));
        if (isExact) {
          const items = [];
          for (let j = 0; j < web.entries.length; j++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'spwp' + tagIdx + '_' + j, [web.entries[j].key, web.entries[j].val], 2, loc
            );
            state = pair.state;
            items.push(pair.ref);
          }
          return { kind: 'exact', items };
        }
        let jKey = wc ? (D.cellMeta(wc, 'keys') || null) : null;
        let jVal = wc ? (D.cellMeta(wc, 'any') || null) : null;
        for (let j = 0; j < web.entries.length; j++) {
          jKey = jKey ? D.join(jKey, web.entries[j].key) : web.entries[j].key;
          jVal = jVal ? D.join(jVal, web.entries[j].val) : web.entries[j].val;
        }
        if (web.hasTainted) {
          const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
          jKey = jKey ? D.join(jKey, tv) : tv;
          jVal = jVal ? D.join(jVal, tv) : tv;
        }
        const dynPair = allocArrayFromValues(
          ctx, state, instr, 'spwpd' + tagIdx,
          [jKey || D.opaque([], 'String', loc), jVal || D.opaque([], 'String', loc)], 2, loc
        );
        state = dynPair.state;
        return { kind: 'widened', prefix: [], tail: dynPair.ref, minLen: 0, mayThrow: false };
      }
      if (v.kind === D.V.OBJECT && v.objId) {
        const cell = D.overlayGet(state.heap, v.objId);
        if (cell && (isSetCell(v, cell) || isGeneratorCell(v, cell))) {
          const se = collectSetElements(cell);
          if (se.exact) return { kind: 'exact', items: se.items };
          let tail = D.cellMeta(cell, 'any') || null;
          for (let j = 0; j < se.items.length; j++) {
            tail = tail ? D.join(tail, se.items[j]) : se.items[j];
          }
          if (!tail) tail = D.opaque([], null, loc);
          return { kind: 'widened', prefix: [], tail, minLen: 0, mayThrow: false };
        }
        if (cell && isMapCell(v, cell)) {
          const me = collectMapEntries(cell, loc);
          const isExact = !me.hasDynamic && !(cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0);
          if (isExact) {
            const items = [];
            for (let j = 0; j < me.entries.length; j++) {
              const pair = allocArrayFromValues(
                ctx, state, instr, 'spmp' + tagIdx + '_' + j, [me.entries[j].key, me.entries[j].val], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
            return { kind: 'exact', items };
          }
          let jKey = D.cellMeta(cell, 'keys') || null;
          let jVal = D.cellMeta(cell, 'any') || null;
          for (let j = 0; j < me.entries.length; j++) {
            jKey = jKey ? D.join(jKey, me.entries[j].key) : me.entries[j].key;
            jVal = jVal ? D.join(jVal, me.entries[j].val) : me.entries[j].val;
          }
          const dynPair = allocArrayFromValues(
            ctx, state, instr, 'spmpd' + tagIdx,
            [jKey || D.opaque([], null, loc), jVal || D.opaque([], null, loc)], 2, loc
          );
          state = dynPair.state;
          return { kind: 'widened', prefix: [], tail: dynPair.ref, minLen: 0, mayThrow: false };
        }
        if (cell && (isArrayCell(v, cell) || cell.kind === 'Arguments' || cell.kind === 'TypedArray') && cell.fields) {
          const info = inspectArrayCell(cell);
          if (info.exactLen !== null && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any')) {
            const items = [];
            for (let j = 0; j < info.exactLen; j++) {
              const k = String(j);
              let el;
              if (cell.getters && hasOwn(cell.getters, k)) {
                const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[k], v, [], loc);
                state = gr.state;
                el = gr.value;
              } else {
                el = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
              }
              if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) {
                el = D.join(el, D.concrete(undefined, undefined, loc));
              }
              items.push(el);
            }
            return { kind: 'exact', items };
          }
          let tail = info.joinedElems || D.cellMeta(cell, 'any') || null;
          if (cell.getters) {
            for (const gk in cell.getters) {
              if (!/^\d+$/.test(gk)) continue;
              const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[gk], v, [], loc);
              state = gr.state;
              tail = tail ? D.join(tail, gr.value) : gr.value;
            }
          }
          if (!tail) tail = D.opaque([], null, loc);
          const loLen = (cell.fields.length && cell.fields.length.kind === D.V.INTERVAL && cell.fields.length.lo > 0)
            ? Math.floor(cell.fields.length.lo) : 0;
          return { kind: 'widened', prefix: [], tail, minLen: loLen, mayThrow: false };
        }
        if (cell) {
          const customIt = await materializeCustomIterable(ctx, state, instr, v, false, loc);
          if (customIt) {
            state = customIt.state;
            if (customIt.exact) return { kind: 'exact', items: customIt.items };
            let tail = null;
            for (let j = 0; j < customIt.items.length; j++) {
              tail = tail ? D.join(tail, customIt.items[j]) : customIt.items[j];
            }
            if (!tail) tail = D.opaque([], null, loc);
            return { kind: 'widened', prefix: [], tail, minLen: 0, mayThrow: false };
          }
        }
      }
      const reached = collectReachableHeapTaint(state, [v]);
      return {
        kind: 'widened',
        prefix: [],
        tail: D.opaque(reached.chainIds, null, loc, reached.labels),
        minLen: 0,
        mayThrow: true,
      };
    };

    for (let i = 0; i < argValues.length; i++) {
      if (!spreadSet.has(i)) {
        out.push(argValues[i]);
        if (!hasWidened) minLen++;
        else addWidened(argValues[i], 1);
        continue;
      }
      const src = unwrapPromiseValue(argValues[i]);
      const variants = (src && src.kind === D.V.DISJUNCT && Array.isArray(src.variants))
        ? src.variants : [src];
      const okRes = [];
      let throwsCount = 0;
      let anyMayThrow = false;
      for (let vi = 0; vi < variants.length; vi++) {
        const vv = variants[vi];
        const res = await expandSingleVariant(vv, i + '_' + vi);
        if (res.kind === 'throw') {
          throwsCount++;
        } else {
          if (vv && vv._via && vv._via.length > 0) {
            if (res.kind === 'exact' && Array.isArray(res.items)) {
              res.items = res.items.map(it => D.attachViaIfFlowCarrier(it, vv._via));
            } else if (res.kind === 'widened') {
              if (Array.isArray(res.prefix)) res.prefix = res.prefix.map(it => D.attachViaIfFlowCarrier(it, vv._via));
              if (res.tail) res.tail = D.attachViaIfFlowCarrier(res.tail, vv._via);
            }
          }
          if (res.mayThrow) anyMayThrow = true;
          okRes.push(res);
        }
      }
      if (okRes.length === 0) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, args: out, threw: true };
      }
      if (throwsCount > 0 || anyMayThrow) {
        state = markMayThrow(state);
      }
      let allExact = true;
      let sharedLen = null;
      for (let k = 0; k < okRes.length; k++) {
        if (okRes[k].kind !== 'exact') { allExact = false; break; }
        if (sharedLen === null) sharedLen = okRes[k].items.length;
        else if (sharedLen !== okRes[k].items.length) { allExact = false; break; }
      }
      if (allExact && sharedLen !== null) {
        for (let j = 0; j < sharedLen; j++) {
          let joined = null;
          for (let k = 0; k < okRes.length; k++) {
            const el = okRes[k].items[j];
            joined = joined ? D.join(joined, el) : el;
          }
          const v = joined || D.concrete(undefined, undefined, loc);
          out.push(v);
          if (!hasWidened) minLen++;
          else addWidened(v, 1);
        }
        continue;
      }
      // Mixed lengths or widened iterable: preserve any shared exact prefix,
      // then switch into widened-tail mode.
      let sharedPrefix = 0;
      if (!hasWidened) {
        sharedPrefix = Infinity;
        for (let k = 0; k < okRes.length; k++) {
          const pLen = okRes[k].kind === 'exact' ? okRes[k].items.length : okRes[k].prefix.length;
          if (pLen < sharedPrefix) sharedPrefix = pLen;
        }
        if (!Number.isFinite(sharedPrefix)) sharedPrefix = 0;
        for (let j = 0; j < sharedPrefix; j++) {
          let joined = null;
          for (let k = 0; k < okRes.length; k++) {
            const el = okRes[k].kind === 'exact' ? okRes[k].items[j] : okRes[k].prefix[j];
            joined = joined ? D.join(joined, el) : el;
          }
          out.push(joined || D.concrete(undefined, undefined, loc));
          minLen++;
        }
      }
      let vMinRest = Infinity;
      let restJoined = null;
      for (let k = 0; k < okRes.length; k++) {
        const r = okRes[k];
        if (r.kind === 'exact') {
          const rem = Math.max(0, r.items.length - sharedPrefix);
          if (rem < vMinRest) vMinRest = rem;
          for (let j = sharedPrefix; j < r.items.length; j++) {
            restJoined = restJoined ? D.join(restJoined, r.items[j]) : r.items[j];
          }
        } else {
          const rem = Math.max(0, r.minLen - sharedPrefix);
          if (rem < vMinRest) vMinRest = rem;
          for (let j = sharedPrefix; j < r.prefix.length; j++) {
            restJoined = restJoined ? D.join(restJoined, r.prefix[j]) : r.prefix[j];
          }
          if (r.tail) {
            restJoined = restJoined ? D.join(restJoined, r.tail) : r.tail;
          }
        }
      }
      if (!Number.isFinite(vMinRest)) vMinRest = 0;
      const tailVal = restJoined || D.concrete(undefined, undefined, loc);
      addWidened(tailVal, vMinRest);
      out.push(tailVal);
    }
    if (hasWidened) {
      withSpreadTail(out, widenedTail, tailStart, minLen);
    }
    return { state, args: out, threw: false };
  }

  // allocRestArray — create an Array-shaped heap cell keyed by call site.
  // When `spreadTail` is present, emits a widened Array with `length: [minLen, ∞]`
  // and `meta.any = spreadTail.tail` after any exact leading elements.
  function allocRestArray(ctx, state, instr, values, loc, spreadTail, restIdx) {
    const objId = siteObjId(ctx, state, instr, 'r');
    const fields = Object.create(null);
    if (spreadTail) {
      const rIdx = restIdx || 0;
      const restTailStart = Math.max(0, spreadTail.tailStart - rIdx);
      const restMinLen = Math.max(0, spreadTail.minLen - rIdx);
      for (let i = 0; i < restTailStart && i < values.length; i++) {
        fields[String(i)] = values[i];
      }
      fields.length = D.interval(restMinLen, Infinity, loc, undefined, true);
      const cell = Object.freeze({
        kind: 'Array',
        fields: Object.freeze(fields),
        meta: Object.freeze({
          widened: D.concrete(true, 'boolean', loc),
          any: spreadTail.tail,
        }),
        typeName: 'Array',
        origin: loc,
      });
      const ref = D.objectRef(objId, 'Array', loc);
      return { objId, cell, ref };
    }
    for (let i = 0; i < values.length; i++) {
      fields[String(i)] = values[i];
    }
    fields.length = D.concrete(values.length, 'number', loc);
    const cell = Object.freeze({
      kind: 'Array',
      fields: Object.freeze(fields),
      typeName: 'Array',
      origin: loc,
    });
    const ref = D.objectRef(objId, 'Array', loc);
    return { objId, cell, ref };
  }

  // Recover a TypeDB type name for a `new Ctor(args)` call. First
  // try the IR's `calleeName` hint (bare-identifier ctors like
  // `new Foo(...)`). Fall back to the ctor value's typeName.
  function ctorTypeName(ctx, ctorValue, instr) {
    if (instr.calleeName) return instr.calleeName;
    if (ctorValue && ctorValue.typeName) return ctorValue.typeName;
    return null;
  }

  // adoptBuiltinInstance — make `thisRef` (an instance of a user class
  // whose chain ends in a built-in: `class Q extends Array`,
  // `class HttpError extends Error`) BE that built-in: construct the
  // built-in with `args` exactly as `new Base(...args)` would, then
  // give the instance its cell kind and fields — `length` and elements
  // of an Array, the entries of a Map, an Error's `message` — under
  // the class members already installed on it. The cell records
  // `builtinBase` so member lookup falls through to the built-in's
  // methods. Called once per construction: from `new` when every
  // constructor in the chain is implicit, from the root class's
  // `super(…)` call otherwise.
  async function adoptBuiltinInstance(ctx, state, instr, thisRef, builtinCtor, args, loc) {
    if (!thisRef || thisRef.kind !== D.V.OBJECT || !thisRef.objId) return state;
    const baseName = TDB.builtinNameOf(ctx.typeDB, builtinCtor);
    if (!baseName) return state;
    const synth = {
      op: OP.NEW, _id: String(instr && instr._id) + ':bb', dest: null, ctor: null, args: [],
      spreadAt: null, calleeName: null,
    };
    const res = await applyConstructValue(ctx, state, synth, builtinCtor, args || [], loc);
    const st = res.state;
    const base = res.value;
    if (D.isDefiniteThrow(st)) return st;
    const thisCell = D.overlayGet(st.heap, thisRef.objId);
    if (!thisCell) return st;
    let merged = null;
    if (base && base.kind === D.V.OBJECT && base.objId && base.objId !== thisRef.objId) {
      const bc = D.overlayGet(st.heap, base.objId);
      if (bc) {
        merged = Object.assign({}, bc, { builtinBase: baseName });
        for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
          const mName = D.CELL_VALUE_MAPS[mi];
          if (bc[mName] || thisCell[mName]) {
            merged[mName] = Object.freeze(Object.assign(Object.create(null), bc[mName] || null, thisCell[mName] || null));
          }
        }
        for (const sk of ['nonEnum', 'nonEnumSymbols', 'maybeAbsentFields', 'maybeAbsentEntries']) {
          if (bc[sk] && thisCell[sk]) {
            const u = new Set(bc[sk]);
            for (const x of thisCell[sk]) u.add(x);
            merged[sk] = D.freezeSet(u);
          } else if (thisCell[sk] !== undefined) {
            merged[sk] = thisCell[sk];
          }
        }
        for (const k of ['classChain', 'proto', 'protos', 'protoUnknown']) {
          if (thisCell[k] !== undefined) merged[k] = thisCell[k];
        }
      }
    }
    if (!merged) merged = Object.assign({}, thisCell, { builtinBase: baseName });
    return replaceHeapCell(st, thisRef.objId, Object.freeze(merged), false);
  }

  return {
    buildErrorObject,
    applyNew,
    applyConstructValue,
    adoptBuiltinInstance,
    expandSpreadArgs,
    getSpreadTail,
    withSpreadTail,
    allocRestArray,
    ctorTypeName,
  };
}

module.exports = { createConstruct };
