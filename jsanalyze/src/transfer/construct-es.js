// transfer/construct-es.js — ECMAScript built-in constructor models
// (ArrayBuffer, TypedArray, DataView, Object, String, Array, Map, WeakMap,
// RegExp, Set, WeakSet, Promise, Proxy, Error, WeakRef).
// Strictly iterative, catch-free TransferRegistry module.

'use strict';

const D = require('../domain.js');
const RX = require('../regex.js');
const SMT = require('../smt.js');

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

function createConstructEs(deps) {
  const {
    ERROR_CTORS, hasOwn, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, invokeCalleeValue, buildConcreteRegExpValue, allocStatefulRegExpCell, isArrayCell, isMapCell,
    isSetCell, isGeneratorCell, mapKeyForValue, weakKeyForValue, collectSetElements,
    collectMapEntries, collectWebPairEntries, dedupPushSetItem, computeSetSize, computeMapSize,
    inspectArrayCell, allocArrayFromValues, siteObjId, markMayThrow, markDefiniteThrow,
    resolveProxyChain, promiseBoxFor, promiseResolverValues, withPromiseBox, settlePromiseBox,
    writeHeapCell, materializeCustomIterable, coerceObjectToPrimitive, coerceTypedArrayWriteVal,
    getSpreadTail, accessorClosures, evalObjectHasKey, propLookupForVariant,
  } = deps;

  const TYPED_ARRAY_BPE = Object.freeze({
    Int8Array: 1, Uint8Array: 1, Uint8ClampedArray: 1,
    Int16Array: 2, Uint16Array: 2, Float16Array: 2,
    Int32Array: 4, Uint32Array: 4, Float32Array: 4,
    Float64Array: 8, BigInt64Array: 8, BigUint64Array: 8,
  });

  async function buildErrorObject(ctx, state, instr, ctorName, args, loc) {
    const isAgg = ctorName === 'AggregateError';
    const errorsArg = isAgg ? args[0] : null;
    const rawMsgArg = isAgg ? args[1] : args[0];
    const optArg = isAgg ? args[2] : args[1];

    const fields = Object.create(null);
    fields.name = D.concrete(ctorName, 'string', loc);
    let msgArg = rawMsgArg ? unwrapPromiseValue(rawMsgArg) : null;
    if (msgArg && msgArg.kind !== D.V.BOTTOM &&
        !(msgArg.kind === D.V.CONCRETE && msgArg.value === undefined)) {
      const mVars = D.disjunctVariants(msgArg);
      const isSymVar = (v) => !!(v && ((v.kind === D.V.OPAQUE && v.typeName === 'Symbol') ||
        (v.kind === D.V.CONCRETE && typeof v.value === 'symbol')));
      if (mVars.length > 0 && mVars.every(isSymVar)) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
      if (mVars.some(isSymVar)) state = markMayThrow(state);
      if (coerceObjectToPrimitive && mVars.some(v => v && v.kind === D.V.OBJECT && v.objId)) {
        const cr = await coerceObjectToPrimitive(ctx, state, instr, msgArg, 'string', loc);
        state = cr.state;
        if (cr.threw || D.isDefiniteThrow(state)) {
          state = markDefiniteThrow(ctx, state, cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (cr.value && cr.value.kind !== D.V.BOTTOM) msgArg = cr.value;
      }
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

    // ECMA-262 §20.5.8.1 InstallErrorCause(O, options):
    // When Type(options) is Object, test `HasProperty(options, "cause")` (including
    // prototype chain & Proxy `has` trap) and if true, read `Get(options, "cause")`
    // (invoking getters & Proxy `get` trap, propagating abrupt completions) and
    // install own non-enumerable `cause`.
    let causeVal = null;
    let causeMaybeAbsent = false;
    if (optArg && optArg.kind !== D.V.BOTTOM) {
      const optVars = D.disjunctVariants(unwrapPromiseValue(optArg));
      const causeKey = D.concrete('cause', 'string', loc);
      const savedInstrThrew = ctx.step.instrThrew;
      let anyNormal = false;
      let anyThrew = false;
      let thrownErr = null;
      let throwState = null;
      let anyHasCause = false;
      let anyNoCause = false;
      let finalized = false;
      const mergeThrowState = (st) => {
        const cleanSt = D.setDefiniteThrow(st, false);
        throwState = throwState ? D.joinStates(throwState, cleanSt, ctx.typeDB) : cleanSt;
      };
      try {
        for (let oi = 0; oi < optVars.length; oi++) {
          const ov = optVars[oi];
          if (!ov || ov.kind === D.V.BOTTOM) continue;
          if (ov.kind === D.V.CONCRETE || ov.kind === D.V.ONE_OF ||
              ov.kind === D.V.INTERVAL || ov.kind === D.V.STR_PATTERN) {
            anyNormal = true;
            anyNoCause = true;
            continue;
          }
          if (ov.kind === D.V.OBJECT && ov.objId) {
            const oc = D.overlayGet(state.heap, ov.objId);
            if (oc && oc.kind === 'Proxy') {
              const hasChain = resolveProxyChain(state, ov, 'has');
              if (hasChain.revoked && hasChain.traps.length === 0 && hasChain.targets.length === 0) {
                anyThrew = true;
                const te = D.opaque([], 'TypeError', loc);
                thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
                mergeThrowState(state);
                continue;
              }
              if (hasChain.revoked) state = markMayThrow(state);
              let hasCauseTruth = null;
              let proxyHasThrew = false;
              if (hasChain.traps.length > 0) {
                let allTrue = true;
                let allFalse = true;
                let anyTrapNorm = false;
                for (let ti = 0; ti < hasChain.traps.length; ti++) {
                  const tr = hasChain.traps[ti];
                  ctx.step.instrThrew = false;
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, causeKey], loc);
                  const tThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r.state));
                  ctx.step.instrThrew = false;
                  if (tThrew) {
                    anyThrew = true;
                    mergeThrowState(r.state);
                    const pt = D.pendingThrown(r.state);
                    if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
                  } else {
                    anyTrapNorm = true;
                    state = r.state;
                    const tb = D.truthiness(r.value);
                    if (tb !== true) allTrue = false;
                    if (tb !== false) allFalse = false;
                  }
                }
                if (!anyTrapNorm) { proxyHasThrew = true; }
                else if (allTrue && hasChain.targets.length === 0) hasCauseTruth = true;
                else if (allFalse && hasChain.targets.length === 0) hasCauseTruth = false;
              }
              if (proxyHasThrew) continue;
              if (hasCauseTruth === false) {
                anyNormal = true;
                anyNoCause = true;
                continue;
              }
              if (hasCauseTruth === null) anyNoCause = true;
              const getChain = resolveProxyChain(state, ov, 'get');
              if (getChain.revoked && getChain.traps.length === 0 && getChain.targets.length === 0) {
                anyThrew = true;
                const te = D.opaque([], 'TypeError', loc);
                thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
                mergeThrowState(state);
                continue;
              }
              if (getChain.revoked) state = markMayThrow(state);
              let gotAnyNorm = false;
              for (let ti = 0; ti < getChain.traps.length; ti++) {
                const tr = getChain.traps[ti];
                ctx.step.instrThrew = false;
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, causeKey, ov], loc);
                const tThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r.state));
                ctx.step.instrThrew = false;
                if (tThrew) {
                  anyThrew = true;
                  mergeThrowState(r.state);
                  const pt = D.pendingThrown(r.state);
                  if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
                } else {
                  gotAnyNorm = true;
                  state = r.state;
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    anyHasCause = true;
                    causeVal = causeVal ? D.join(causeVal, r.value, ctx.typeDB) : r.value;
                  }
                }
              }
              for (let ti = 0; ti < getChain.targets.length; ti++) {
                gotAnyNorm = true;
                const tv = propLookupForVariant(ctx, state, getChain.targets[ti], { propName: 'cause' }, loc);
                if (tv && tv.kind !== D.V.BOTTOM) {
                  anyHasCause = true;
                  causeVal = causeVal ? D.join(causeVal, tv, ctx.typeDB) : tv;
                }
              }
              if (gotAnyNorm) anyNormal = true;
              continue;
            }
            const hasRes = evalObjectHasKey(ctx, state, ov, causeKey, true, loc);
            const hasTruth = D.truthiness(hasRes);
            if (hasTruth === false) {
              anyNormal = true;
              anyNoCause = true;
              continue;
            }
            if (hasTruth === null) anyNoCause = true;
            const getters = accessorClosures(state, ov, 'get', 'cause', 'field');
            if (getters.length > 0) {
              let gNorm = false;
              for (let gi = 0; gi < getters.length; gi++) {
                ctx.step.instrThrew = false;
                const r = await invokeCalleeValue(ctx, state, instr, getters[gi], ov, [], loc);
                const tThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r.state));
                ctx.step.instrThrew = false;
                if (tThrew) {
                  anyThrew = true;
                  mergeThrowState(r.state);
                  const pt = D.pendingThrown(r.state);
                  if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
                } else {
                  gNorm = true;
                  state = r.state;
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    anyHasCause = true;
                    causeVal = causeVal ? D.join(causeVal, r.value, ctx.typeDB) : r.value;
                  }
                }
              }
              if (gNorm) anyNormal = true;
              continue;
            }
            anyNormal = true;
            const pv = propLookupForVariant(ctx, state, ov, { propName: 'cause' }, loc);
            if (pv && pv.kind !== D.V.BOTTOM) {
              anyHasCause = true;
              causeVal = causeVal ? D.join(causeVal, pv, ctx.typeDB) : pv;
            }
            continue;
          }
          // Opaque / Function / Top options might carry a `cause` property or throw via getter.
          anyNormal = true;
          anyNoCause = true;
          if (ov.kind === D.V.TOP || (ov.kind === D.V.OPAQUE &&
              (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Function'))) {
            state = markMayThrow(state);
            const pv = propLookupForVariant(ctx, state, ov, { propName: 'cause' }, loc);
            if (pv && pv.kind !== D.V.BOTTOM) {
              anyHasCause = true;
              causeVal = causeVal ? D.join(causeVal, pv, ctx.typeDB) : pv;
            }
          }
        }
        finalized = true;
        ctx.step.instrThrew = savedInstrThrew;
        if (anyThrew && !anyNormal) {
          const baseThrowSt = throwState || state;
          state = markDefiniteThrow(ctx, baseThrowSt, thrownErr || D.opaque([], 'Error', loc), loc);
          return { state, value: D.bottom() };
        }
        if (anyThrew) {
          if (throwState) state = D.joinStates(state, throwState, ctx.typeDB);
          if (thrownErr) state = D.addPendingThrown(state, thrownErr);
          state = markMayThrow(state);
        }
        if (anyHasCause && anyNoCause) causeMaybeAbsent = true;
      } finally {
        if (!finalized) ctx.step.instrThrew = savedInstrThrew;
      }
    }
    if (causeVal) fields.cause = causeVal;

    const objId = siteObjId(ctx, state, instr, 'err');
    const nonEnumKeys = ['name', 'message', 'stack'];
    if (causeVal) nonEnumKeys.push('cause');
    if (isAgg && errorsArg) nonEnumKeys.push('errors');
    const cellObj = {
      kind: 'Object',
      fields: Object.freeze(fields),
      nonEnum: D.freezeSet(nonEnumKeys),
      typeName: ctorName,
      origin: loc,
    };
    if (causeMaybeAbsent) {
      cellObj.maybeAbsentFields = D.freezeSet(['cause']);
    }
    const cell = Object.freeze(cellObj);
    state = writeHeapCell(state, objId, cell);
    let ref = D.objectRef(objId, ctorName, loc);
    const reached = collectReachableHeapTaint(state, args);
    if (reached.labels.size > 0) {
      ref = D.withLabels(ref, reached.labels);
      if (reached.chainIds.length > 0) ref = D.withAssumptionIds(ref, reached.chainIds);
    }
    return { state, value: ref };
  }

  async function constructEsBuiltin(ctx, state, instr, ctorValue, ctorBuiltin, effectiveArgs, loc, effectiveNewTarget) {
    // ECMA-262 §20.4.1.1 (`Symbol`) / §21.2.1.1 (`BigInt`): neither intrinsic
    // is a constructor; invoking with `new` always throws a TypeError.
    if (ctorBuiltin === 'Symbol' || ctorBuiltin === 'BigInt') {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state, value: D.bottom() };
    }

    // ECMA-262 §26.2.1.1 `new FinalizationRegistry(cleanupCallback)`:
    // Validate `IsCallable(cleanupCallback)` and perform
    // `GetPrototypeFromConstructor(newTarget, FinalizationRegistry.prototype)`
    // so abrupt `newTarget.prototype` getters propagate faithfully.
    if (ctorBuiltin === 'FinalizationRegistry') {
      const cbArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const isPrimOrNull = (v) => !v || v.kind === D.V.BOTTOM || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
        (v.kind === D.V.CONCRETE && typeof v.value !== 'function') ||
        (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol'));
      if (!cbArg || D.disjunctVariants(cbArg).every(isPrimOrNull)) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
      const nt = effectiveNewTarget ? unwrapPromiseValue(effectiveNewTarget) : null;
      if (nt && nt !== ctorValue && (nt.kind === D.V.OBJECT || nt.kind === D.V.CLOSURE || nt.boundCall)) {
        const ntCellId = nt.objId || nt.fnCell || null;
        const ntCell = ntCellId ? D.overlayGet(state.heap, ntCellId) : null;
        if (ntCell && ntCell.getters && hasOwn(ntCell.getters, 'prototype')) {
          const gr = await invokeCalleeValue(ctx, state, instr, ntCell.getters.prototype, nt, [], loc);
          state = gr.state;
          if (D.isDefiniteThrow(state)) return { state, value: D.bottom() };
        }
      }
      return { state, value: D.opaque([], 'FinalizationRegistry', loc) };
    }

    // Builtin `new ArrayBuffer(byteLength, options?)` / `new SharedArrayBuffer(byteLength, options?)`.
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
      let maxByteLenVal = null;
      const optArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      if (optArg && optArg.kind === D.V.OBJECT && optArg.objId) {
        const optCell = D.overlayGet(state.heap, optArg.objId);
        let rawMax = null;
        if (optCell && optCell.getters && hasOwn(optCell.getters, 'maxByteLength')) {
          const gr = await invokeCalleeValue(ctx, state, instr, optCell.getters.maxByteLength, optArg, [], loc);
          state = gr.state;
          if (D.isDefiniteThrow(state)) return { state, value: D.bottom() };
          rawMax = unwrapPromiseValue(gr.value);
        } else if (optCell && optCell.fields && hasOwn(optCell.fields, 'maxByteLength')) {
          rawMax = unwrapPromiseValue(optCell.fields.maxByteLength);
        }
        if (rawMax && !(rawMax.kind === D.V.CONCRETE && rawMax.value === undefined)) {
          const maxIdx = classifyToIndex(rawMax);
          if (maxIdx.kind === 'throw') {
            state = markDefiniteThrow(ctx, state, D.opaque([], maxIdx.errType, loc), loc);
            return { state, value: D.bottom() };
          }
          if (maxIdx.kind === 'exact' && idx.kind === 'exact' && maxIdx.value < idx.value) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'RangeError', loc), loc);
            return { state, value: D.bottom() };
          }
          if (maxIdx.kind === 'unknown' ? maxIdx.mayThrow : maxIdx.large) {
            state = markMayThrow(state);
          }
          maxByteLenVal = maxIdx.kind === 'exact'
            ? D.withFormula(D.concrete(maxIdx.value, 'number', loc), SMT.mkConst(maxIdx.value))
            : D.interval(0, Infinity, loc, undefined, true);
        }
      }
      const byteLenVal = idx.kind === 'exact'
        ? D.withFormula(D.concrete(idx.value, 'number', loc), SMT.mkConst(idx.value))
        : D.interval(0, Infinity, loc, undefined, true);
      const abId = siteObjId(ctx, state, instr, 'ab');
      const abFields = Object.create(null);
      abFields.byteLength = byteLenVal;
      if (maxByteLenVal) {
        abFields.maxByteLength = maxByteLenVal;
        abFields.resizable = D.concrete(true, 'boolean', loc);
      }
      const abCell = Object.freeze({
        kind: 'ArrayBuffer',
        fields: Object.freeze(abFields),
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
        const emptyVal = allocEmptyObj();
        return { state, value: emptyVal };
      }
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        const emptyVal = allocEmptyObj();
        return { state, value: emptyVal };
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
      const outVal = acc || allocEmptyObj();
      return { state, value: outVal };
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
        const cellObj = {
          kind: 'Array',
          typeName: 'Array',
          origin: loc,
        };
        let mayBeSingleNumCtor = false;
        if (spreadTail.exactMaxLen != null && spreadTail.minLen <= 1 && spreadTail.exactMaxLen >= 1 && effectiveArgs.length >= 1) {
          const a0Vars = effectiveArgs[0] ? D.disjunctVariants(effectiveArgs[0]) : [];
          for (let vi = 0; vi < a0Vars.length; vi++) {
            const v = a0Vars[vi];
            if (!v || v.kind === D.V.BOTTOM) continue;
            if ((v.kind === D.V.CONCRETE && typeof v.value === 'number') ||
                v.kind === D.V.INTERVAL ||
                v.kind === D.V.TOP ||
                (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.some(x => typeof x === 'number')) ||
                (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Number' || v.typeName === 'any' || (v.typeNames && v.typeNames.has('Number'))))) {
              mayBeSingleNumCtor = true;
              break;
            }
          }
        }
        if (spreadTail.exactMaxLen != null && !mayBeSingleNumCtor) {
          fields.length = D.interval(spreadTail.minLen, spreadTail.exactMaxLen, loc, undefined, true);
          if (spreadTail.minLen < spreadTail.exactMaxLen) {
            const ma = new Set();
            for (let i = spreadTail.minLen; i < spreadTail.exactMaxLen; i++) ma.add(String(i));
            cellObj.maybeAbsentFields = D.freezeSet(ma);
          }
        } else {
          fields.length = D.interval(spreadTail.minLen, Infinity, loc, undefined, true);
          const anyVal = D.join(spreadTail.tail, D.concrete(undefined, undefined, loc));
          cellObj.meta = Object.freeze({ widened: D.concrete(true, 'boolean', loc), any: anyVal });
        }
        cellObj.fields = Object.freeze(fields);
        state = writeHeapCell(state, objId, Object.freeze(cellObj));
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
      const reVal = buildConcreteRegExpValue(effectiveArgs[0], effectiveArgs[1], loc, state);
      if (reVal) {
        const flags = (reVal.value && typeof reVal.value.flags === 'string') ? reVal.value.flags : '';
        if (flags.indexOf('g') !== -1 || flags.indexOf('y') !== -1) {
          const allocated = allocStatefulRegExpCell(ctx, state, instr, 'nre', reVal.value, reVal.labels, loc);
          return { state: allocated.state, value: allocated.ref };
        }
        return { state, value: reVal };
      }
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
      let effPat = patArg;
      let effFlg = flgArg;
      const flgAbsent = !effFlg || effFlg.kind === D.V.BOTTOM ||
        (effFlg.kind === D.V.CONCRETE && effFlg.value === undefined);
      if (effPat && effPat.kind === D.V.OBJECT && effPat.objId && state && state.heap) {
        const pc = D.overlayGet(state.heap, effPat.objId);
        if (pc && pc.kind === 'RegExp') {
          const pm = D.cellMeta(pc, 'regexVal');
          const psrc = pm && pm.kind === D.V.CONCRETE && pm.value && typeof pm.value === 'object'
            ? RX.regexSourceOf(pm.value) : null;
          if (psrc) {
            effPat = D.concrete(psrc.pattern || '(?:)', 'string', loc, pm.labels || effPat.labels);
            if (flgAbsent) effFlg = D.concrete(psrc.flags || '', 'string', loc, pm.labels || effPat.labels);
          } else if (pc.fields) {
            if (hasOwn(pc.fields, 'source')) effPat = pc.fields.source;
            if (flgAbsent && hasOwn(pc.fields, 'flags')) effFlg = pc.fields.flags;
          }
        }
      }
      const reId = siteObjId(ctx, state, instr, 'nre');
      const reFields = Object.create(null);
      if (effPat && effPat.kind === D.V.CONCRETE && effPat.value === '') {
        let empSrc = D.concrete('(?:)', 'string', loc, effPat.labels);
        if (effPat.assumptionIds && effPat.assumptionIds.length > 0) empSrc = D.withAssumptionIds(empSrc, effPat.assumptionIds);
        reFields.source = empSrc;
      } else {
        reFields.source = (effPat && effPat.kind !== D.V.BOTTOM &&
            !(effPat.kind === D.V.CONCRETE && effPat.value === undefined))
          ? effPat
          : D.concrete('(?:)', 'string', loc);
      }
      const hasConcFlags = !effFlg || (effFlg.kind === D.V.CONCRETE && (effFlg.value === undefined || typeof effFlg.value === 'string'));
      const flgStr = hasConcFlags && effFlg && typeof effFlg.value === 'string' ? effFlg.value : '';
      reFields.flags = (effFlg && effFlg.kind !== D.V.BOTTOM &&
          !(effFlg.kind === D.V.CONCRETE && effFlg.value === undefined))
        ? effFlg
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
      const hasNonNullishInit = initVars.some(iv => iv && iv.kind !== D.V.BOTTOM && !(iv.kind === D.V.CONCRETE && iv.value == null));
      if (hasNonNullishInit) {
        const wsProto = D.overlayGet(state.heap, 'builtin:WeakSet.prototype');
        if (wsProto && wsProto.fields && hasOwn(wsProto.fields, 'add')) {
          const addFn = unwrapPromiseValue(wsProto.fields.add);
          const isDefinitelyNonCallableAdd = (v) => !v || v.kind === D.V.BOTTOM || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
            (v.kind === D.V.CONCRETE && typeof v.value !== 'function') ||
            (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol'));
          const addVars = addFn ? D.disjunctVariants(addFn) : [];
          if (addVars.length === 0 || addVars.every(isDefinitelyNonCallableAdd)) {
            if (initVars.every(iv => iv && iv.kind !== D.V.BOTTOM && !(iv.kind === D.V.CONCRETE && iv.value == null))) {
              state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
              return { state, value: D.bottom() };
            }
            state = markMayThrow(state);
          }
        }
      }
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
        const prevFlag = ctx.step.instrThrew;
        const callSt = D.clearThrows(state);
        ctx.step.instrThrew = false;
        const r = await invokeCalleeValue(
          ctx, callSt, instr, execFn,
          D.concrete(undefined, undefined, loc),
          [resolveFn, rejectFn], loc
        );
        const thrown = D.pendingThrown(r.state);
        ctx.step.instrThrew = prevFlag;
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

    // Builtin `new Proxy(target, handler)` — live Proxy cell forwarding
    // property/index reads and writes through `handler.get`/`handler.set` traps
    // or directly to `target`.
    if (ctorBuiltin === 'Proxy') {
      const pTarget = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
      const pHandler = unwrapPromiseValue(effectiveArgs[1]) || D.concrete(undefined, undefined, loc);
      const hBaseM = (pHandler && pHandler.kind === D.V.OBJECT && typeof pHandler.objId === 'string')
        ? /^O:[^:]+:(i\d+|u\d+)/.exec(pHandler.objId)
        : null;
      const proxyId = siteObjId(ctx, state, instr, hBaseM ? ('pxy_' + hBaseM[1]) : 'pxy');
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
      if (ctx) {
        ctx.tamper.accessorSlotKeysWildcard = true;
        ctx.tamper.hasProxy = true;
      }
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

    // ECMA-262 §21.4.2.1 `new Date(...values)` with 1+ arguments:
    // materialize a live `Date` heap cell storing `meta.dateTs` (`[[DateValue]]`)
    // when the argument(s) fold cleanly, while preserving ToPrimitive / ToNumber
    // side effects and Symbol/BigInt TypeErrors. Zero-arg `new Date()` stays on
    // the lightweight `validDateNow` opaque path in typedb-calls.js.
    if (ctorBuiltin === 'Date' && effectiveArgs.length >= 1) {
      const origState = state;
      const isSymOrBigInt = (v) => !!(v && (
        (v.kind === D.V.CONCRETE && (typeof v.value === 'symbol' || typeof v.value === 'bigint')) ||
        (v.kind === D.V.OPAQUE && (v.typeName === 'Symbol' || v.typeName === 'BigInt'))
      ));
      const allocDateCell = (st, tsVal, refLabels, refIds) => {
        const dtId = siteObjId(ctx, st, instr, 'dt');
        const dtCell = Object.freeze({
          kind: 'Date',
          fields: Object.freeze(Object.create(null)),
          proto: 'builtin:Date.prototype',
          meta: Object.freeze({ dateTs: tsVal }),
          typeName: 'Date',
          origin: loc,
        });
        st = writeHeapCell(st, dtId, dtCell);
        let dtRef = D.objectRef(dtId, 'Date', loc, refLabels);
        if (refIds && refIds.length > 0) dtRef = D.withAssumptionIds(dtRef, refIds);
        return { state: st, value: dtRef };
      };
      if (effectiveArgs.length === 1) {
        let raw0 = unwrapPromiseValue(effectiveArgs[0]);
        if (!raw0 || raw0.kind === D.V.BOTTOM) return null;
        if (raw0.kind === D.V.OBJECT && raw0.objId) {
          const c0 = D.overlayGet(state.heap, raw0.objId);
          if (c0 && c0.kind === 'Date') {
            const prevTs = D.cellMeta(c0, 'dateTs') || D.opaque([], 'Number', loc);
            const dtLabels = mergeLabelSets(raw0.labels, prevTs.labels);
            const dtIds = [];
            if (raw0.assumptionIds) for (let i = 0; i < raw0.assumptionIds.length; i++) dtIds.push(raw0.assumptionIds[i]);
            if (prevTs.assumptionIds) for (let i = 0; i < prevTs.assumptionIds.length; i++) dtIds.push(prevTs.assumptionIds[i]);
            return allocDateCell(state, prevTs, dtLabels, dtIds);
          }
          if (coerceObjectToPrimitive) {
            const cr = await coerceObjectToPrimitive(ctx, state, instr, raw0, 'default', loc);
            state = cr.state;
            if (cr.threw || D.isDefiniteThrow(state)) {
              state = markDefiniteThrow(ctx, state, cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc), loc);
              return { state, value: D.bottom() };
            }
            if (cr.value && cr.value.kind !== D.V.BOTTOM) raw0 = cr.value;
          }
        } else if (raw0.kind === D.V.DISJUNCT && Array.isArray(raw0.variants)) {
          const hasDateObj = raw0.variants.some(v => {
            if (!v) return false;
            if (v.typeName === 'Date') return true;
            if (v.kind === D.V.OBJECT && v.objId) {
              const vc = D.overlayGet(state.heap, v.objId);
              return !!(vc && vc.kind === 'Date');
            }
            return false;
          });
          if (!hasDateObj && coerceObjectToPrimitive && raw0.variants.some(v => v && v.kind === D.V.OBJECT && v.objId)) {
            const cr = await coerceObjectToPrimitive(ctx, state, instr, raw0, 'default', loc);
            state = cr.state;
            if (cr.threw || D.isDefiniteThrow(state)) {
              state = markDefiniteThrow(ctx, state, cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc), loc);
              return { state, value: D.bottom() };
            }
            if (cr.value && cr.value.kind !== D.V.BOTTOM) raw0 = cr.value;
          }
        }
        if (isSymOrBigInt(raw0)) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (raw0.kind === D.V.CONCRETE) {
          const v = raw0.value;
          const ts = typeof v === 'string' ? Date.parse(v) : new Date(Number(v)).getTime();
          let tsVal = D.withFormula(D.concrete(ts, 'number', loc, raw0.labels), SMT.mkConst(ts));
          if (raw0.assumptionIds && raw0.assumptionIds.length > 0) tsVal = D.withAssumptionIds(tsVal, raw0.assumptionIds);
          return allocDateCell(state, tsVal, raw0.labels, raw0.assumptionIds);
        }
        if (raw0.kind === D.V.ONE_OF && Array.isArray(raw0.values) && raw0.values.length > 0) {
          const parts = [];
          let anyThrow = false;
          for (let i = 0; i < raw0.values.length; i++) {
            const v = raw0.values[i];
            if (typeof v === 'symbol' || typeof v === 'bigint') { anyThrow = true; continue; }
            const ts = typeof v === 'string' ? Date.parse(v) : new Date(Number(v)).getTime();
            let cv = D.concrete(ts, 'number', loc, raw0.labels);
            if (raw0.assumptionIds && raw0.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, raw0.assumptionIds);
            parts.push(cv);
          }
          if (anyThrow && parts.length === 0) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return { state, value: D.bottom() };
          }
          if (anyThrow) state = markMayThrow(state);
          if (parts.length > 0) {
            return allocDateCell(state, D.joinMany(parts, ctx.typeDB), raw0.labels, raw0.assumptionIds);
          }
        }
        if (state !== origState) {
          const reached = collectReachableHeapTaint(state, [raw0]);
          return { state, value: D.opaque(reached.chainIds, 'Date', loc, reached.labels) };
        }
        return null;
      }
      // 2+ arguments: ECMA-262 §21.4.2.1 Step 4 runs ToNumber on up to 7 args.
      const lim = Math.min(effectiveArgs.length, 7);
      const numArgs = [];
      let allConc = true;
      let labels = D.EMPTY_LABELS;
      const ids = [];
      for (let i = 0; i < lim; i++) {
        let a = unwrapPromiseValue(effectiveArgs[i]);
        if (a && a.labels && a.labels.size > 0) labels = mergeLabelSets(labels, a.labels);
        if (a && a.assumptionIds) for (let j = 0; j < a.assumptionIds.length; j++) ids.push(a.assumptionIds[j]);
        if (a && (a.kind === D.V.OBJECT || a.kind === D.V.DISJUNCT) && coerceObjectToPrimitive &&
            D.disjunctVariants(a).some(v => v && v.kind === D.V.OBJECT && v.objId)) {
          const cr = await coerceObjectToPrimitive(ctx, state, instr, a, 'number', loc);
          state = cr.state;
          if (cr.threw || D.isDefiniteThrow(state)) {
            state = markDefiniteThrow(ctx, state, cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc), loc);
            return { state, value: D.bottom() };
          }
          if (cr.value && cr.value.kind !== D.V.BOTTOM) a = cr.value;
        }
        if (isSymOrBigInt(a)) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (a && a.kind === D.V.CONCRETE) {
          numArgs.push(Number(a.value));
        } else {
          allConc = false;
        }
      }
      if (allConc) {
        const ts = new Date(...numArgs).getTime();
        let tsVal;
        if (Number.isNaN(ts)) {
          tsVal = D.withFormula(D.concrete(NaN, 'number', loc, labels), SMT.mkConst(NaN));
        } else {
          const lo = Math.max(-8640000000000000, ts - 86400000);
          const hi = Math.min(8640000000000000, ts + 86400000);
          tsVal = D.interval(lo, hi, loc, labels, true);
        }
        if (ids.length > 0) tsVal = D.withAssumptionIds(tsVal, ids);
        return allocDateCell(state, tsVal, labels, ids);
      }
      if (state !== origState) {
        const reached = collectReachableHeapTaint(state, effectiveArgs);
        return { state, value: D.opaque(reached.chainIds, 'Date', loc, reached.labels) };
      }
      return null;
    }
    return null;
  }

  return {
    constructEsBuiltin,
    buildErrorObject,
    isDefinitelyNonIterablePrim,
  };
}

module.exports = { createConstructEs };
