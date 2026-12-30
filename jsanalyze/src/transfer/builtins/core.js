// transfer/builtins/core.js — Core builtin coordinator (Math, Number, Date, BigInt, Symbol, Error, primitives) + leaf factories
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');
const { computeBinOp } = require('../operators.js');
const { createCoreClone } = require('./core-clone.js');
const { createCoreJson } = require('./core-json.js');
const { createCorePromise } = require('./core-promise.js');
const { createCoreGlobals } = require('./core-globals.js');

function createCoreBuiltins(deps) {
  const {
    ERROR_CTORS,
    hasOwn, mergeLabelSets, unwrapPromiseValue,
    collectReachableHeapTaint,
    coerceObjectToPrimitive, isCallableValue,
    allocArrayFromValues, invokeCalleeValue, replaceHeapCell,
  } = deps;

  function isSymbolVal(v) {
    return !!(v && ((v.kind === D.V.CONCRETE && typeof v.value === 'symbol') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'Symbol')));
  }

  function concretePrimOrRegexToString(v) {
    if (!v || v.kind !== D.V.CONCRETE) return null;
    if (typeof v.value === 'symbol') return null;
    if (v.value && typeof v.value === 'object') {
      const src = RX.regexSourceOf(v.value);
      if (src) return '/' + (src.pattern || '(?:)') + '/' + (src.flags || '');
      return null;
    }
    return String(v.value);
  }

  function finishCoerceToString(state, arg, loc) {
    if (arg && arg.kind === D.V.CONCRETE && typeof arg.value !== 'string') {
      const s = concretePrimOrRegexToString(arg);
      if (s !== null) {
        let out = D.withFormula(D.concrete(s, 'string', loc, arg.labels), SMT.mkConst(s));
        if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
        arg = out;
      }
    }
    return { state, value: arg, threw: false };
  }

  function coerceToStringArg(ctx, state, instr, rawArg, loc) {
    let arg = rawArg;
    if (!arg || arg.kind === D.V.BOTTOM) return { state, value: arg, threw: false };
    if (isSymbolVal(arg)) {
      return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    }
    if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
      const cr = coerceObjectToPrimitive(ctx, state, instr, arg, 'string', loc);
      const after = (crRes) => {
        const st = crRes.state;
        if (crRes.threw || D.isDefiniteThrow(st)) {
          return { state: st, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(st) || D.opaque([], 'TypeError', loc) };
        }
        if (crRes.value && isSymbolVal(crRes.value)) {
          return { state: st, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const nextArg = (crRes.value && crRes.value.kind !== D.V.BOTTOM) ? crRes.value : arg;
        return finishCoerceToString(st, nextArg, loc);
      };
      return (cr && typeof cr.then === 'function') ? cr.then(after) : after(cr);
    }
    return finishCoerceToString(state, arg, loc);
  }

  function finishCoerceToNumber(state, arg, loc) {
    if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.concrete(NaN, 'number', loc), threw: false };
    if (isSymbolVal(arg) || (arg.kind === D.V.CONCRETE && typeof arg.value === 'bigint') ||
        (arg.kind === D.V.OPAQUE && arg.typeName === 'BigInt')) {
      return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    }
    if (arg.kind === D.V.CONCRETE) {
      const n = Number(arg.value);
      let out = D.withFormula(D.concrete(n, 'number', loc, arg.labels), SMT.mkConst(n));
      if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
      return { state, value: out, threw: false };
    }
    return { state, value: arg, threw: false };
  }

  function coerceToNumberArg(ctx, state, instr, rawArg, loc) {
    let arg = rawArg;
    if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.concrete(NaN, 'number', loc), threw: false };
    if (isSymbolVal(arg) || (arg.kind === D.V.CONCRETE && typeof arg.value === 'bigint') ||
        (arg.kind === D.V.OPAQUE && arg.typeName === 'BigInt')) {
      return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    }
    if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
      const cr = coerceObjectToPrimitive(ctx, state, instr, arg, 'number', loc);
      const after = (crRes) => {
        const st = crRes.state;
        if (crRes.threw || D.isDefiniteThrow(st)) {
          return { state: st, value: D.bottom(), threw: true, thrownValue: crRes.thrownValue || D.pendingThrown(st) || D.opaque([], 'TypeError', loc) };
        }
        const nextArg = (crRes.value && crRes.value.kind !== D.V.BOTTOM) ? crRes.value : arg;
        return finishCoerceToNumber(st, nextArg, loc);
      };
      return (cr && typeof cr.then === 'function') ? cr.then(after) : after(cr);
    }
    return finishCoerceToNumber(state, arg, loc);
  }

  // Preserve taint labels and assumptionIds on numeric/boolean conversions
  // while attaching `TF.NUM_ATOM`, so numbers stay inert in HTML/code/CSS/
  // navigation sinks EXCEPT URL host/origin position (decimal IPv4 host)
  // and `tagopen` (`<NaN`, `<true`).
  function wrapNumResult(val, srcArgs) {
    let labels = val && val.labels && val.labels.size > 0 ? val.labels : D.EMPTY_LABELS;
    const ids = val && val.assumptionIds ? val.assumptionIds.slice() : [];
    for (let i = 0; i < srcArgs.length; i++) {
      const a = unwrapPromiseValue(srcArgs[i]);
      if (!a) continue;
      if (a.labels && a.labels.size > 0) labels = mergeLabelSets(labels, a.labels);
      if (a.assumptionIds) for (const id of a.assumptionIds) ids.push(id);
    }
    if (labels.size === 0) return val;
    let out = D.withLabels(val, labels);
    if (ids.length > 0) out = D.withAssumptionIds(out, ids);
    return D.withSanitizedFor(out, TF.NUM_ATOM);
  }

  // --- User code run by JSON ---------------------------------------------------
  //
  // `JSON.parse(text, reviver)` calls `reviver(key, value)` for every
  // value it produced and uses what it returns; `JSON.stringify(value,
  // replacer)` calls `value.toJSON(key)` and `replacer(key, value)` and
  // serialises what they return. All three are user functions: their
  // bodies are walked (sinks fire, captured variables are written, a
  // `throw` propagates to the caller) and their results are part of
  // the output.

  function callableOrNull(ctx, v) {
    const u = unwrapPromiseValue(v);
    return (u && u.kind !== D.V.BOTTOM && (u.kind === D.V.CLOSURE || u.boundCall || isCallableValue(ctx, u))) ? u : null;
  }

  const { deepCloneValue } = createCoreClone(deps, {
    isSymbolVal,
    callableOrNull,
  });

  const {
    serializeConcreteHeapJson,
    materializeJsonValue,
    handleJsonStatic,
  } = createCoreJson(deps, {
    isSymbolVal,
    coerceToStringArg,
    callableOrNull,
  });

  const {
    handleFunctionAndPromise,
    handlePromiseStatic,
  } = createCorePromise(deps, {
    isSymbolVal,
  });

  const { applyBuiltinGlobalCall } = createCoreGlobals(deps, {
    concretePrimOrRegexToString,
    coerceToStringArg,
    wrapNumResult,
    deepCloneValue,
  });

  function handleStatics(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    const tvBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    // --- 4z. ES2025 Error.isError(arg) (checks internal [[ErrorData]] without unwrapping Proxy) ---
    if (tvBuiltin === 'Error' && m === 'isError') {
      const arg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.opaque([], 'Boolean', loc) };
      const vars = D.disjunctVariants(arg);
      let acc = null;
      for (let i = 0; i < vars.length; i++) {
        const v = vars[i];
        let b = null;
        if (!v || v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL ||
            v.kind === D.V.STR_PATTERN || v.kind === D.V.ONE_OF ||
            v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
          b = false;
        } else if (v.kind === D.V.OBJECT && v.objId) {
          const c = D.overlayGet(state.heap, v.objId);
          if (c) {
            b = c.kind === 'Error' || c.kind === 'DOMException' ||
              (c.kind !== 'Proxy' && !!(
                (c.typeName && (ERROR_CTORS.has(c.typeName) || c.typeName === 'DOMException')) ||
                (v.typeName && (ERROR_CTORS.has(v.typeName) || v.typeName === 'DOMException'))
              ));
          }
        } else if (v.kind === D.V.OPAQUE && v.typeName) {
          if (ERROR_CTORS.has(v.typeName) || v.typeName === 'DOMException') b = true;
          else if (v.typeName !== 'Object' && v.typeName !== 'unknown' && v.typeName !== 'any') b = false;
        }
        const bv = b !== null
          ? D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b))
          : D.opaque([], 'Boolean', loc);
        acc = acc ? D.join(acc, bv) : bv;
      }
      return { state, value: acc || D.opaque([], 'Boolean', loc) };
    }
    // --- 4z2. V8 Error.captureStackTrace(targetObject[, constructorOpt]) ---
    // Defines `targetObject.stack`. When `Error.prepareStackTrace` is set to a
    // callable function, invokes `Error.prepareStackTrace(targetObject, callSites)`
    // with an Array of V8 `CallSite` instances; otherwise stores a `String`.
    if (tvBuiltin === 'Error' && m === 'captureStackTrace') {
      const target = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const writeStackToTarget = (curSt, stackVal) => {
        if (!target || target.kind === D.V.BOTTOM) return curSt;
        const tVars = D.disjunctVariants(target).filter(v => v && v.kind === D.V.OBJECT && v.objId);
        if (tVars.length === 0) return curSt;
        const mutWeak = weak || tVars.length > 1;
        let nextSt = curSt;
        for (let ti = 0; ti < tVars.length; ti++) {
          const objId = tVars[ti].objId;
          const cell = D.overlayGet(nextSt.heap, objId);
          if (!cell) continue;
          const w = mutWeak || !!cell.isSummary;
          const prev = cell.fields && hasOwn(cell.fields, 'stack') ? cell.fields.stack : null;
          const written = (w && prev) ? D.join(prev, stackVal, ctx.typeDB) : stackVal;
          nextSt = replaceHeapCell(nextSt, objId, D.cellPatchMaps(cell, { fields: { stack: written } }), w);
        }
        return nextSt;
      };
      const errCell = D.overlayGet(state.heap, 'dom:global:Error');
      const prepVal = (errCell && errCell.fields && hasOwn(errCell.fields, 'prepareStackTrace'))
        ? unwrapPromiseValue(errCell.fields.prepareStackTrace)
        : null;
      const prepVars = (prepVal && prepVal.kind !== D.V.BOTTOM) ? D.disjunctVariants(prepVal) : [];
      const callablePreps = [];
      let hasNonCallablePrep = prepVars.length === 0;
      for (let pi = 0; pi < prepVars.length; pi++) {
        const pv = prepVars[pi];
        if (!pv || pv.kind === D.V.BOTTOM) continue;
        if (isCallableValue(state, pv)) callablePreps.push(pv);
        else hasNonCallablePrep = true;
      }
      if (callablePreps.length === 0) {
        const nextSt = writeStackToTarget(state, D.opaque([], 'String', loc));
        return { state: nextSt, value: D.concrete(undefined, undefined, loc) };
      }
      return (async () => {
        const cs = D.opaque([], 'CallSite', loc);
        const stkArr = allocArrayFromValues(
          ctx, state, instr, 'stk', [cs, cs, cs, cs], null, loc,
          { lengthVal: D.interval(1, Infinity, loc, undefined, true), anyElem: cs, denseUpToLength: true }
        );
        let curSt = stkArr.state;
        let stackVal = hasNonCallablePrep ? D.opaque([], 'String', loc) : null;
        const targetArg = target || D.concrete(undefined, undefined, loc);
        for (let pi = 0; pi < callablePreps.length; pi++) {
          const r = await invokeCalleeValue(ctx, curSt, instr, callablePreps[pi], tv, [targetArg, stkArr.ref], loc);
          curSt = r.state;
          if (r.value && r.value.kind !== D.V.BOTTOM) {
            stackVal = stackVal ? D.join(stackVal, r.value, ctx.typeDB) : r.value;
          }
        }
        curSt = writeStackToTarget(curSt, stackVal || D.opaque([], 'String', loc));
        return { state: curSt, value: D.concrete(undefined, undefined, loc) };
      })();
    }
    // --- 5. JSON static methods ---
    if (tvBuiltin === 'JSON') {
      return handleJsonStatic(ctx, state, instr, m, effectiveArgs, loc);
    }

    // --- 5b. Math.*, Number.*, and RegExp.escape static methods ---
    if ((tvBuiltin === 'RegExp' || tv.typeName === 'GlobalRegExp') && m === 'escape') {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const esc = typeof RegExp.escape === 'function'
          ? RegExp.escape(arg.value)
          : arg.value.replace(/[\\^$.*+?()[\]{}|/]/g, '\\$&');
        let out = D.withFormula(D.concrete(esc, 'string', loc, arg.labels), SMT.mkConst(esc));
        if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
        return { state, value: out };
      }
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value !== 'string') {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const reached = collectReachableHeapTaint(state, arg ? [arg] : []);
      return { state, value: D.opaque(reached.chainIds, 'String', loc, reached.labels) };
    }

    if ((tvBuiltin === 'Math' || tv.typeName === 'GlobalMath') && m === 'random') {
      return { state, value: Object.freeze(Object.assign({}, D.opaque([], 'Number', loc), { freshRandom: true })) };
    }
    if ((tvBuiltin === 'Math' || tv.typeName === 'GlobalMath') && typeof Math[m] === 'function' && m !== 'random') {
      const allNum = effectiveArgs.every(a => {
        const u = unwrapPromiseValue(a);
        return u && u.kind === D.V.CONCRETE && (typeof u.value === 'number' || typeof u.value === 'string' || typeof u.value === 'boolean');
      });
      if (allNum && effectiveArgs.length > 0) {
        const numArgs = effectiveArgs.map(a => Number(unwrapPromiseValue(a).value));
        const res = Math[m].apply(Math, numArgs);
        return { state, value: wrapNumResult(D.withFormula(D.concrete(res, 'number', loc), SMT.mkConst(res)), effectiveArgs) };
      }
      // Interval folding for monotone/bounding Math.* functions (`floor`, `ceil`, `round`, `trunc`, `abs`, `min`, `max`).
      const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      if (a0 && a0.kind === D.V.INTERVAL) {
        if (m === 'floor' || m === 'ceil' || m === 'round' || m === 'trunc') {
          const lo = Number.isFinite(a0.lo) ? Math[m](a0.lo) : a0.lo;
          const hi = Number.isFinite(a0.hi) ? Math[m](a0.hi) : a0.hi;
          if (lo === hi && Number.isFinite(lo)) {
            return { state, value: wrapNumResult(D.withFormula(D.concrete(lo, 'number', loc), SMT.mkConst(lo)), [a0]) };
          }
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, undefined, true), [a0]) };
        }
        if (m === 'abs') {
          const lo = (a0.lo <= 0 && a0.hi >= 0) ? 0 : Math.min(Math.abs(a0.lo), Math.abs(a0.hi));
          const hi = Math.max(Math.abs(a0.lo), Math.abs(a0.hi));
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, undefined, a0.isInt !== false), [a0]) };
        }
      }
      if ((m === 'min' || m === 'max') && effectiveArgs.length >= 2) {
        const bounds = [];
        let allBound = true;
        let allInt = true;
        for (let i = 0; i < effectiveArgs.length; i++) {
          const u = unwrapPromiseValue(effectiveArgs[i]);
          if (u && u.kind === D.V.CONCRETE && typeof u.value === 'number' && !Number.isNaN(u.value)) {
            bounds.push({ lo: u.value, hi: u.value });
            if (!Number.isInteger(u.value)) allInt = false;
          } else if (u && u.kind === D.V.INTERVAL) {
            bounds.push({ lo: u.lo, hi: u.hi });
            if (u.isInt === false) allInt = false;
          } else {
            allBound = false;
            break;
          }
        }
        if (allBound && bounds.length >= 2) {
          const lo = m === 'min'
            ? Math.min(...bounds.map(b => b.lo))
            : Math.max(...bounds.map(b => b.lo));
          const hi = m === 'min'
            ? Math.min(...bounds.map(b => b.hi))
            : Math.max(...bounds.map(b => b.hi));
          if (lo === hi && Number.isFinite(lo)) {
            return { state, value: wrapNumResult(D.withFormula(D.concrete(lo, 'number', loc), SMT.mkConst(lo)), effectiveArgs) };
          }
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, undefined, allInt), effectiveArgs) };
        }
      }
    }

    if ((tvBuiltin === 'Number' || tv.typeName === 'GlobalNumber') && typeof Number[m] === 'function') {
      const isPred = m === 'isNaN' || m === 'isFinite' || m === 'isInteger' || m === 'isSafeInteger';
      if (isPred) {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        if (a0 && a0.kind === D.V.CONCRETE) {
          const res = Number[m](a0.value);
          return { state, value: wrapNumResult(D.withFormula(D.concrete(res, 'boolean', loc), SMT.mkConst(res)), [a0]) };
        }
        if (a0 && a0.kind === D.V.INTERVAL) {
          let b = null;
          if (m === 'isNaN') b = false;
          else if (m === 'isFinite' && Number.isFinite(a0.lo) && Number.isFinite(a0.hi)) b = true;
          else if (m === 'isInteger' && a0.isInt !== false && Number.isFinite(a0.lo) && Number.isFinite(a0.hi)) b = true;
          else if (m === 'isSafeInteger' && a0.isInt !== false && Number.isSafeInteger(a0.lo) && Number.isSafeInteger(a0.hi)) b = true;
          if (b !== null) {
            return { state, value: wrapNumResult(D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b)), [a0]) };
          }
        }
      }
      const allPrim = effectiveArgs.every(a => {
        const u = unwrapPromiseValue(a);
        return u && u.kind === D.V.CONCRETE && (typeof u.value === 'number' || typeof u.value === 'string' || typeof u.value === 'boolean');
      });
      if (allPrim && effectiveArgs.length > 0) {
        const rawArgs = effectiveArgs.map(a => unwrapPromiseValue(a).value);
        const res = Number[m].apply(Number, rawArgs);
        const typeTag = typeof res === 'boolean' ? 'boolean' : 'number';
        return { state, value: wrapNumResult(D.withFormula(D.concrete(res, typeTag, loc), SMT.mkConst(res)), effectiveArgs) };
      }
    }

    if (tvBuiltin === 'String' && m === 'fromCodePoint') {
      return (async () => {
        const cps = [];
        let allConcrete = true;
        let mayThrow = false;
        let labels = D.EMPTY_LABELS;
        const ids = [];
        for (let i = 0; i < effectiveArgs.length; i++) {
          const raw = unwrapPromiseValue(effectiveArgs[i]);
          if (raw && raw.labels && raw.labels.size > 0) labels = mergeLabelSets(labels, raw.labels);
          if (raw && raw.assumptionIds) {
            for (let j = 0; j < raw.assumptionIds.length; j++) {
              if (ids.indexOf(raw.assumptionIds[j]) < 0) ids.push(raw.assumptionIds[j]);
            }
          }
          const cr = await coerceToNumberArg(ctx, state, instr, raw, loc);
          state = cr.state;
          if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
          const nv = cr.value;
          if (nv && nv.kind === D.V.CONCRETE && typeof nv.value === 'number') {
            const n = nv.value;
            if (!Number.isInteger(n) || n < 0 || n > 0x10FFFF) {
              return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
            }
            cps.push(n);
          } else {
            allConcrete = false;
            mayThrow = true;
          }
        }
        if (allConcrete) {
          const str = String.fromCodePoint.apply(String, cps);
          let out = D.withFormula(D.concrete(str, 'string', loc, labels), SMT.mkConst(str));
          if (ids.length > 0) out = D.withAssumptionIds(out, ids);
          return { state, value: out };
        }
        return { state, value: D.opaque(ids, 'String', loc, labels), mayThrow };
      })();
    }

    if (tvBuiltin === 'Date') {
      if (m === 'now') {
        return { state, value: D.interval(0, 8640000000000000, loc, undefined, true) };
      }
      if (m === 'parse') {
        const arg0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        if (arg0 && arg0.kind === D.V.CONCRETE &&
            (typeof arg0.value === 'string' || typeof arg0.value === 'number' || typeof arg0.value === 'boolean')) {
          const ts = Date.parse(String(arg0.value));
          return { state, value: wrapNumResult(D.withFormula(D.concrete(ts, 'number', loc), SMT.mkConst(ts)), [arg0]) };
        }
      }
      if (m === 'UTC' && effectiveArgs.length >= 1) {
        return (async () => {
          const lim = Math.min(effectiveArgs.length, 7);
          const numArgs = [];
          let allConcrete = true;
          for (let i = 0; i < lim; i++) {
            const raw = unwrapPromiseValue(effectiveArgs[i]);
            const cr = await coerceToNumberArg(ctx, state, instr, raw, loc);
            state = cr.state;
            if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
            if (cr.value && cr.value.kind === D.V.CONCRETE && typeof cr.value.value === 'number') {
              numArgs.push(cr.value.value);
            } else {
              allConcrete = false;
            }
          }
          if (allConcrete) {
            const ts = Date.UTC.apply(Date, numArgs);
            return { state, value: wrapNumResult(D.withFormula(D.concrete(ts, 'number', loc), SMT.mkConst(ts)), effectiveArgs) };
          }
          return { state, value: D.opaque([], 'Number', loc) };
        })();
      }
    }

    if (tvBuiltin === 'BigInt' && (m === 'asUintN' || m === 'asIntN')) {
      const bitsArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const valArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      if (bitsArg && bitsArg.kind === D.V.CONCRETE && typeof bitsArg.value === 'number') {
        const b = Number.isNaN(bitsArg.value) ? 0 : Math.trunc(bitsArg.value);
        if (!Number.isFinite(b) || b < 0 || b > 9007199254740991) {
          return { state, threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
        }
        if (valArg && valArg.kind === D.V.CONCRETE && typeof valArg.value === 'bigint' && b <= 0x1fffff) {
          const res = BigInt[m](b, valArg.value);
          return { state, value: wrapNumResult(D.concrete(res, 'bigint', loc), [bitsArg, valArg]) };
        }
      }
    }

    if (tvBuiltin === 'Symbol') {
      if (m === 'for') {
        const rawArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        const cr = coerceToStringArg(ctx, state, instr, rawArg, loc);
        const finishSymFor = (crRes) => {
          const st = crRes.state;
          if (crRes.threw) return { state: st, value: D.bottom(), threw: true, thrownValue: crRes.thrownValue };
          const arg = crRes.value;
          if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
            const sym = Object.freeze(Object.assign(
              {},
              D.opaque(arg.assumptionIds || [], 'Symbol', loc, arg.labels),
              { symbolName: 'for:' + arg.value }
            ));
            return { state: st, value: sym };
          }
          const reached = collectReachableHeapTaint(st, arg === rawArg ? (rawArg ? [rawArg] : []) : [rawArg, arg]);
          return { state: st, value: D.opaque(reached.chainIds, 'Symbol', loc, reached.labels) };
        };
        return (cr && typeof cr.then === 'function') ? cr.then(finishSymFor) : finishSymFor(cr);
      }
      if (m === 'keyFor') {
        const arg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        if (arg && (arg.kind === D.V.CONCRETE || arg.kind === D.V.INTERVAL ||
            arg.kind === D.V.STR_PATTERN || arg.kind === D.V.OBJECT || arg.kind === D.V.CLOSURE)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (arg && arg.kind === D.V.OPAQUE && arg.typeName === 'Symbol') {
          if (arg.symbolName && arg.symbolName.startsWith('for:')) {
            const keyStr = arg.symbolName.slice(4);
            let out = D.withFormula(D.concrete(keyStr, 'string', loc, arg.labels), SMT.mkConst(keyStr));
            if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
            return { state, value: out };
          }
          if (arg.symbolName && arg.symbolName !== 'any') {
            return { state, value: D.withFormula(D.concrete(undefined, undefined, loc), SMT.mkConst(undefined)) };
          }
          return {
            state,
            value: D.disjunct([
              D.opaque(arg.assumptionIds || [], 'String', loc, arg.labels),
              D.concrete(undefined, undefined, loc),
            ], loc),
          };
        }
      }
    }

    // --- 7. Promise static methods ---
    if (tvBuiltin === 'Promise') {
      return handlePromiseStatic(ctx, state, instr, m, effectiveArgs, loc);
    }
    return null;
  }

  // --- Primitive wrapper prototypes: Number / Boolean / BigInt / String ---
  //
  // Exact folding for pure, locale-independent methods on concrete
  // primitives. Anything this does not decide falls through to the
  // TypeDB descriptor (a typed Opaque that keeps the receiver's
  // labels), so declining here is always sound. Arguments are
  // range-checked up front because these natives throw RangeError
  // and the engine is catch-free.
  const HTML_WRAPPER_METHODS = new Set([
    'anchor', 'big', 'blink', 'bold', 'fixed', 'fontcolor', 'fontsize',
    'italics', 'link', 'small', 'strike', 'sub', 'sup',
  ]);

  function handlePrimitives(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    if (!tv) return null;
    const derive = (val, typeTag, extra) => {
      let labels = tv.labels;
      const ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
      let mixed = false;
      if (extra) {
        for (let i = 0; i < extra.length; i++) {
          const e = extra[i];
          if (!e) continue;
          if (e.labels && e.labels.size > 0) { labels = mergeLabelSets(labels, e.labels); mixed = true; }
          if (e.assumptionIds) for (const id of e.assumptionIds) ids.push(id);
        }
      }
      let out = D.concrete(val, typeTag, loc, labels);
      if (typeof val === 'string' || typeof val === 'number' || typeof val === 'boolean') {
        out = D.withFormula(out, SMT.mkConst(val));
      }
      if (ids.length > 0) out = D.withAssumptionIds(out, ids);
      if (!mixed && tv.sanitizedFor && labels && labels.size > 0) out = D.withSanitizedFor(out, tv.sanitizedFor);
      return { state, value: out };
    };
    const args = effectiveArgs.map(a => unwrapPromiseValue(a));
    const isAbsent = (a) => !a || (a.kind === D.V.CONCRETE && a.value === undefined);
    const intIn = (a, lo, hi) => !!(a && a.kind === D.V.CONCRETE && typeof a.value === 'number' &&
      Number.isInteger(a.value) && a.value >= lo && a.value <= hi);

    // Boxed primitive wrapper objects (`new String(v)`): `valueOf` and `toString`
    // return the internal `[[PrimitiveValue]]` per ECMA-262 §22.1.3.28 / §22.1.3.34.
    if (tv.kind === D.V.OBJECT && tv.objId && state && state.heap) {
      const bc = D.overlayGet(state.heap, tv.objId);
      if (bc && bc.kind === 'RegExp' && m === 'toString') {
        const rm = D.cellMeta(bc, 'regexVal');
        if (rm && rm.kind === D.V.CONCRETE && rm.value && typeof rm.value === 'object') {
          const src = RX.regexSourceOf(rm.value);
          if (src) {
            const s = '/' + (src.pattern || '(?:)') + '/' + (src.flags || '');
            const labels = mergeLabelSets(rm.labels, tv.labels);
            let out = D.withFormula(D.concrete(s, 'string', loc, labels), SMT.mkConst(s));
            const ids = [];
            if (rm.assumptionIds) for (const id of rm.assumptionIds) ids.push(id);
            if (tv.assumptionIds) for (const id of tv.assumptionIds) ids.push(id);
            if (ids.length > 0) out = D.withAssumptionIds(out, ids);
            const mv = D.mergeVia(rm._via, tv._via);
            if (mv && mv.length > 0) out = D.withVia(out, mv);
            return { state, value: out };
          }
        }
        // Dynamic `new RegExp(pattern, flags)` cell: ECMA-262 §22.2.6.17
        // produces `'/' + ToString(Get(R, 'source')) + '/' + ToString(Get(R, 'flags'))`.
        const rawSrc = (bc.fields && hasOwn(bc.fields, 'source'))
          ? unwrapPromiseValue(bc.fields.source) : D.concrete('(?:)', 'string', loc);
        const rawFlg = (bc.fields && hasOwn(bc.fields, 'flags'))
          ? unwrapPromiseValue(bc.fields.flags) : D.concrete('', 'string', loc);
        const hasComplex = (val) => {
          if (!val || val.kind === D.V.BOTTOM) return false;
          const vs = D.disjunctVariants(val);
          for (let i = 0; i < vs.length; i++) {
            const vv = vs[i];
            if (vv && (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD)) return true;
          }
          return false;
        };
        if (!hasComplex(rawSrc) && !hasComplex(rawFlg)) {
          const slash = D.concrete('/', 'string', loc);
          const db = ctx ? ctx.typeDB : null;
          let out = computeBinOp('+', slash, rawSrc, loc, db, ctx);
          out = computeBinOp('+', out, slash, loc, db, ctx);
          out = computeBinOp('+', out, rawFlg, loc, db, ctx);
          if (tv.labels && tv.labels.size > 0) out = D.withLabels(out, mergeLabelSets(out.labels, tv.labels));
          if (tv.assumptionIds && tv.assumptionIds.length > 0) {
            out = D.withAssumptionIds(out, (out.assumptionIds || []).concat(tv.assumptionIds));
          }
          if (tv._via && tv._via.length > 0) out = D.withVia(out, D.mergeVia(out._via, tv._via));
          return { state, value: out };
        }
        const reached = collectReachableHeapTaint(state, [tv, rawSrc, rawFlg]);
        let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        const mv = D.mergeVia(D.mergeVia(tv._via, rawSrc && rawSrc._via), rawFlg && rawFlg._via);
        if (mv && mv.length > 0) out = D.withVia(out, mv);
        return { state, value: out };
      }
      if (bc && bc.kind === 'Date') {
        const dt = D.cellMeta(bc, 'dateTs');
        if (m === 'valueOf' || m === 'getTime') {
          if (dt && dt.kind !== D.V.BOTTOM) {
            let out = dt;
            const labels = mergeLabelSets(tv.labels, dt.labels);
            if (labels && labels.size > 0 && (!out.labels || out.labels.size === 0)) out = D.withLabels(out, labels);
            const ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
            if (dt.assumptionIds) for (let i = 0; i < dt.assumptionIds.length; i++) ids.push(dt.assumptionIds[i]);
            if (ids.length > 0) out = D.withAssumptionIds(out, ids);
            return { state, value: out };
          }
          return { state, value: D.opaque(tv.assumptionIds || [], 'Number', loc, tv.labels) };
        }
        if (dt && dt.kind === D.V.CONCRETE && typeof dt.value === 'number') {
          const ts = dt.value;
          if (m === 'getUTCFullYear' || m === 'getUTCMonth' || m === 'getUTCDate' || m === 'getUTCDay' ||
              m === 'getUTCHours' || m === 'getUTCMinutes' || m === 'getUTCSeconds' || m === 'getUTCMilliseconds') {
            return derive(new Date(ts)[m](), 'number', [dt]);
          }
          if (m === 'toISOString') {
            if (!Number.isFinite(ts)) {
              return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
            }
            return derive(new Date(ts).toISOString(), 'string', [dt]);
          }
          if (m === 'toUTCString' || m === 'toGMTString') {
            return derive(new Date(ts).toUTCString(), 'string', [dt]);
          }
          if (m === 'toJSON') {
            return Number.isFinite(ts)
              ? derive(new Date(ts).toISOString(), 'string', [dt])
              : derive(null, undefined, [dt]);
          }
        }
      }
      const bp = D.cellMeta(bc, 'primitiveValue');
      if (bp && bp.kind !== D.V.BOTTOM) {
        if (m === 'valueOf' || (m === 'toString' && tv.typeName === 'String')) {
          return { state, value: bp };
        }
        tv = bp;
      }
    }
    // `valueOf` of any primitive-valued abstract value is the value itself.
    if (m === 'valueOf' && (tv.kind === D.V.INTERVAL || tv.kind === D.V.STR_PATTERN || tv.kind === D.V.ONE_OF)) {
      return { state, value: tv };
    }
    // ECMA-262 §22.1.3.28 / §22.1.3.32: String.prototype.toString / valueOf
    // return the primitive String value unchanged (preserving strPattern, formula, facts).
    if ((m === 'valueOf' || m === 'toString') &&
        ((tv.kind === D.V.OPAQUE && tv.typeName === 'String' && !(tv.typeNames && tv.typeNames.size > 1)) ||
         tv.kind === D.V.STR_PATTERN ||
         (tv.kind === D.V.ONE_OF && tv.typeName === 'string'))) {
      return { state, value: tv };
    }
    if (tv.kind === D.V.OPAQUE && tv.typeName === 'Boolean' && !(tv.typeNames && tv.typeNames.size > 1)) {
      if (m === 'valueOf') return { state, value: tv };
      if (m === 'toString') {
        let out = D.oneOf(['false', 'true'], 'string', loc, tv.labels);
        if (tv.assumptionIds && tv.assumptionIds.length > 0) out = D.withAssumptionIds(out, tv.assumptionIds);
        return { state, value: out };
      }
    }
    if (m === 'register' && tv.typeName === 'FinalizationRegistry' && !(tv.typeNames && tv.typeNames.size > 1)) {
      const target = args.length >= 1 ? args[0] : null;
      const isNonWeakPrim = (x) => !x || x.kind === D.V.BOTTOM || x.kind === D.V.INTERVAL || x.kind === D.V.STR_PATTERN ||
        (x.kind === D.V.CONCRETE && typeof x.value !== 'object' && typeof x.value !== 'function' && typeof x.value !== 'symbol') ||
        (x.kind === D.V.CONCRETE && x.value === null) ||
        (x.kind === D.V.ONE_OF && Array.isArray(x.values) && x.values.length > 0 &&
          x.values.every(ov => ov === null || (typeof ov !== 'object' && typeof ov !== 'function' && typeof ov !== 'symbol'))) ||
        (x.kind === D.V.OPAQUE && (x.typeName === 'String' || x.typeName === 'Number' || x.typeName === 'Boolean' || x.typeName === 'BigInt'));
      const tVars = target ? D.disjunctVariants(target) : [];
      if (tVars.length === 0 || tVars.every(isNonWeakPrim)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const unreg = args.length >= 3 ? args[2] : null;
      if (unreg && !(unreg.kind === D.V.CONCRETE && unreg.value === undefined)) {
        const uVars = D.disjunctVariants(unreg);
        if (uVars.length > 0 && uVars.every(isNonWeakPrim)) {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
      }
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    const DATE_SET_ARITY = {
      setTime: 1, setMilliseconds: 1, setUTCMilliseconds: 1,
      setSeconds: 2, setUTCSeconds: 2, setMinutes: 3, setUTCMinutes: 3,
      setHours: 4, setUTCHours: 4, setDate: 1, setUTCDate: 1,
      setMonth: 2, setUTCMonth: 2, setFullYear: 3, setUTCFullYear: 3,
    };
    const DATE_UTC_SETTERS = {
      setTime: true, setUTCMilliseconds: true, setUTCSeconds: true,
      setUTCMinutes: true, setUTCHours: true, setUTCDate: true,
      setUTCMonth: true, setUTCFullYear: true,
    };
    if (hasOwn(DATE_SET_ARITY, m) && tv.typeName === 'Date' && !(tv.typeNames && tv.typeNames.size > 1)) {
      const maxArgs = Math.min(args.length, DATE_SET_ARITY[m]);
      const isDateCellObj = !!(tv.kind === D.V.OBJECT && tv.objId && state && state.heap);
      if (maxArgs > 0 || isDateCellObj) {
        return (async () => {
          const numArgs = [];
          let allConc = true;
          let labels = tv.labels || D.EMPTY_LABELS;
          const ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          for (let i = 0; i < maxArgs; i++) {
            const cr = await coerceToNumberArg(ctx, state, instr, args[i], loc);
            state = cr.state;
            if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
            const cv = cr.value;
            if (cv && cv.labels && cv.labels.size > 0) labels = mergeLabelSets(labels, cv.labels);
            if (cv && cv.assumptionIds) for (let j = 0; j < cv.assumptionIds.length; j++) ids.push(cv.assumptionIds[j]);
            if (cv && cv.kind === D.V.CONCRETE && typeof cv.value === 'number') {
              numArgs.push(cv.value);
            } else {
              allConc = false;
            }
          }
          if (isDateCellObj) {
            const dc = D.overlayGet(state.heap, tv.objId);
            if (dc && dc.kind === 'Date') {
              const prevTs = D.cellMeta(dc, 'dateTs');
              if (prevTs && prevTs.labels && prevTs.labels.size > 0 && m !== 'setTime') {
                labels = mergeLabelSets(labels, prevTs.labels);
              }
              let nextTs;
              if (maxArgs === 0) {
                nextTs = D.withFormula(D.concrete(NaN, 'number', loc, labels), SMT.mkConst(NaN));
              } else if (m === 'setTime' && allConc && numArgs.length === 1) {
                const nt = new Date(numArgs[0]).getTime();
                nextTs = D.withFormula(D.concrete(nt, 'number', loc, labels), SMT.mkConst(nt));
              } else if (hasOwn(DATE_UTC_SETTERS, m) && allConc && prevTs && prevTs.kind === D.V.CONCRETE && typeof prevTs.value === 'number') {
                const tmp = new Date(prevTs.value);
                const nt = tmp[m].apply(tmp, numArgs);
                nextTs = D.withFormula(D.concrete(nt, 'number', loc, labels), SMT.mkConst(nt));
              } else {
                nextTs = D.opaque(ids, 'Number', loc, labels);
              }
              if (ids.length > 0 && nextTs.kind !== D.V.OPAQUE) nextTs = D.withAssumptionIds(nextTs, ids);
              state = replaceHeapCell(state, tv.objId, D.cellWithMeta(dc, 'dateTs', nextTs), !!(weak || dc.isSummary));
              return { state, value: nextTs };
            }
          }
          return { state, value: D.opaque(ids, 'Number', loc, labels) };
        })();
      }
    }
    if ((m === 'toString') && (
        (tv.kind === D.V.CONCRETE && (typeof tv.value === 'number' || typeof tv.value === 'bigint')) ||
        (tv.kind === D.V.OPAQUE && (tv.typeName === 'Number' || tv.typeName === 'BigInt') && !(tv.typeNames && tv.typeNames.size > 1)))) {
      if (isAbsent(args[0])) {
        if (tv.kind === D.V.CONCRETE) return derive(tv.value.toString(), 'string');
        return null;
      }
      if (intIn(args[0], 2, 36)) {
        if (tv.kind === D.V.CONCRETE) return derive(tv.value.toString(args[0].value), 'string');
        return null;
      }
      return (async () => {
        const cr = await coerceToNumberArg(ctx, state, instr, args[0], loc);
        state = cr.state;
        if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
        const rv = cr.value;
        if (rv && rv.kind === D.V.CONCRETE && typeof rv.value === 'number') {
          const ri = Number.isNaN(rv.value) ? 0 : Math.trunc(rv.value);
          if (ri < 2 || ri > 36) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
          }
          if (tv.kind === D.V.CONCRETE) return derive(tv.value.toString(ri), 'string');
        }
        return { state, value: D.opaque([], 'String', loc, tv.labels), mayThrow: true };
      })();
    }
    if (tv.kind !== D.V.CONCRETE) return null;
    const v = tv.value;

    if (typeof v === 'number') {
      if (m === 'valueOf') return { state, value: tv };
      if (m === 'toString' && (isAbsent(args[0]) || intIn(args[0], 2, 36))) {
        return derive(isAbsent(args[0]) ? v.toString() : v.toString(args[0].value), 'string');
      }
      if (m === 'toFixed' && (isAbsent(args[0]) || intIn(args[0], 0, 100))) {
        return derive(isAbsent(args[0]) ? v.toFixed() : v.toFixed(args[0].value), 'string');
      }
      if (m === 'toExponential' && (isAbsent(args[0]) || intIn(args[0], 0, 100))) {
        return derive(isAbsent(args[0]) ? v.toExponential() : v.toExponential(args[0].value), 'string');
      }
      if (m === 'toPrecision' && (isAbsent(args[0]) || intIn(args[0], 1, 100))) {
        return derive(isAbsent(args[0]) ? v.toPrecision() : v.toPrecision(args[0].value), 'string');
      }
      return null;
    }
    if (typeof v === 'boolean') {
      if (m === 'valueOf') return { state, value: tv };
      if (m === 'toString') return derive(String(v), 'string');
      return null;
    }
    if (typeof v === 'bigint') {
      if (m === 'valueOf') return { state, value: tv };
      if (m === 'toString' && (isAbsent(args[0]) || intIn(args[0], 2, 36))) {
        return derive(isAbsent(args[0]) ? v.toString() : v.toString(args[0].value), 'string');
      }
      return null;
    }
    if (typeof v === 'string') {
      if (m === 'valueOf' || m === 'toString') return { state, value: tv };
      if (m === 'isWellFormed' && typeof v.isWellFormed === 'function') {
        return derive(v.isWellFormed(), 'boolean');
      }
      if (m === 'toWellFormed' && typeof v.toWellFormed === 'function') {
        return derive(v.toWellFormed(), 'string');
      }
      if (HTML_WRAPPER_METHODS.has(m) && typeof v[m] === 'function') {
        const allConc = args.every(a => a && a.kind === D.V.CONCRETE &&
          (typeof a.value === 'string' || typeof a.value === 'number' || a.value === undefined));
        if (allConc && args.length <= 1) {
          const res = args.length === 1 && args[0].value !== undefined ? v[m](args[0].value) : v[m]();
          return derive(res, 'string', args);
        }
      }
      return null;
    }
    if (m === 'toString' && v && typeof v === 'object') {
      const src = RX.regexSourceOf(v);
      if (src) return derive('/' + (src.pattern || '(?:)') + '/' + (src.flags || ''), 'string');
    }
    return null;
  }

  return {
    deepCloneValue,
    serializeConcreteHeapJson,
    materializeJsonValue,
    applyBuiltinGlobalCall,
    handleFunctionAndPromise,
    handleStatics,
    handlePrimitives,
  };
}

module.exports = { createCoreBuiltins };
