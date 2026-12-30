// transfer/builtins/core-globals.js — Global builtin call handlers (eval, Function, URI/base64, parseInt/Float, fetch, etc.)
// Strictly iterative, catch-free global builtin transfer handlers.

'use strict';

const { resolveRelativeModulePath } = require('../../ir.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');

const GLOBAL_BUILTIN_NAMES = D.freezeSet([
  'Function', 'AsyncFunction', 'GeneratorFunction', 'AsyncGeneratorFunction',
  'import', 'Object', 'Boolean', 'String', 'Number', 'Symbol',
  'parseInt', 'parseFloat', 'isNaN', 'isFinite',
  'structuredClone', 'atob', 'btoa',
  'decodeURI', 'decodeURIComponent', 'encodeURI', 'encodeURIComponent',
  'escape', 'unescape',
  'RegExp', 'Array', 'fetch',
]);

const GLOBAL_CALLEE_TYPES = D.freezeSet([
  'GlobalAtob', 'GlobalBtoa',
  'GlobalDecodeURIComponent', 'GlobalDecodeURI',
  'GlobalEncodeURIComponent', 'GlobalEncodeURI',
  'GlobalEscape', 'GlobalUnescape',
  'GlobalFetch',
]);

function createCoreGlobals(deps, hooks) {
  const {
    hasOwn, unwrapPromiseValue, wrapPromiseValue, collectReachableHeapTaint,
    extractValueFormula, formulaForValue, buildConcreteRegExpValue,
    allocStatefulRegExpCell, writeHeapCell, getSpreadTail, siteObjId,
    coerceObjectToPrimitive, decodeBase64Strict, encodeBase64Latin1,
    decodeUriSafe, applyConstructValue, tryCompileDynamicFunction,
  } = deps;
  const {
    concretePrimOrRegexToString, coerceToStringArg, wrapNumResult, deepCloneValue,
  } = hooks;

  function applyBuiltinGlobalCall(ctx, state, instr, callee, thisValue, effectiveArgs, loc) {
    if (callee && callee.kind === D.V.CLOSURE) return null;
    const isWinThis = !thisValue ||
      (thisValue.kind === D.V.CONCRETE && thisValue.value === undefined) ||
      thisValue.typeName === 'Window' ||
      thisValue.typeName === 'NodeGlobal' ||
      thisValue.globalName === 'window' ||
      thisValue.globalName === 'self' ||
      thisValue.globalName === 'global' ||
      thisValue.globalName === 'globalThis';
    const directBuiltinName = TDB.builtinNameOf(ctx.typeDB, callee);
    const gName = directBuiltinName || (!thisValue ? instr.calleeName : null);
    const mName = thisValue && isWinThis ? instr.methodName : null;
    const effectiveName = gName || mName;
    if (!(effectiveName && GLOBAL_BUILTIN_NAMES.has(effectiveName)) &&
        !(callee && callee.typeName && GLOBAL_CALLEE_TYPES.has(callee.typeName))) {
      return null;
    }
    return applyBuiltinGlobalCallAsync(ctx, state, instr, callee, thisValue, effectiveArgs, loc, isWinThis, directBuiltinName, effectiveName);
  }

  async function applyBuiltinGlobalCallAsync(ctx, state, instr, callee, thisValue, effectiveArgs, loc, isWinThis, directBuiltinName, effectiveName) {
    const isDirectOrWin = isWinThis || !!directBuiltinName;

    if (effectiveName === 'Function' || effectiveName === 'AsyncFunction' ||
        effectiveName === 'GeneratorFunction' || effectiveName === 'AsyncGeneratorFunction') {
      let dynArgs = effectiveArgs;
      if (coerceObjectToPrimitive && Array.isArray(effectiveArgs) && effectiveArgs.length > 0 &&
          effectiveArgs.some(a => a && D.disjunctVariants(unwrapPromiseValue(a)).some(v => v && v.kind === D.V.OBJECT && v.objId))) {
        dynArgs = effectiveArgs.slice();
        for (let ai = 0; ai < dynArgs.length; ai++) {
          const av = unwrapPromiseValue(dynArgs[ai]);
          if (av && D.disjunctVariants(av).some(v => v && v.kind === D.V.OBJECT && v.objId)) {
            const cr = await coerceObjectToPrimitive(ctx, state, instr, av, 'string', loc);
            state = cr.state;
            if (cr.threw || D.isDefiniteThrow(state)) {
              return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
            }
            if (cr.value && cr.value.kind !== D.V.BOTTOM) dynArgs[ai] = cr.value;
          }
        }
      }
      const dynRes = tryCompileDynamicFunction(ctx, state, callee, dynArgs, loc);
      if (dynRes) {
        if (dynRes.syntaxError) {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'SyntaxError', loc) };
        }
        return { state, value: dynRes.value };
      }
    }

    if (effectiveName === 'import' && isWinThis) {
      const specArg = unwrapPromiseValue(effectiveArgs[0]);
      if (specArg && specArg.kind === D.V.CONCRETE && typeof specArg.value === 'string' &&
          ctx.module && ctx.module._moduleExports && ctx.module._projectFileSet) {
        const curFile = (loc && loc.file) || ctx.module.name || '';
        const targetFile = resolveRelativeModulePath(
          curFile, specArg.value, ctx.module._projectFileSet, ctx.module._importMap, ctx.module._moduleResolveOpts
        );
        const depExports = targetFile ? ctx.module._moduleExports.get(targetFile) : null;
        if (depExports) {
          const nsId = siteObjId(ctx, state, instr, 'dimp');
          const nsFields = Object.create(null);
          const topState = ctx.walk.liveTopState || null;
          for (const expName in depExports) {
            const reg = depExports[expName];
            let ev = D.getReg(state, reg);
            if ((!ev || ev.kind === D.V.BOTTOM) && topState) {
              ev = D.getReg(topState, reg);
            }
            if (ev && ev.kind === D.V.OBJECT && ev.typeName === 'ClosureCell' && ev.objId) {
              const cc = D.overlayGet(state.heap, ev.objId) || (topState && D.overlayGet(topState.heap, ev.objId));
              if (cc && cc.fields && cc.fields.v !== undefined) ev = cc.fields.v;
            }
            nsFields[expName] = (ev && ev.kind !== D.V.BOTTOM) ? ev : D.opaque([], null, loc);
          }
          state = writeHeapCell(state, nsId, Object.freeze({
            kind: 'Object', fields: Object.freeze(nsFields), typeName: 'Module', origin: loc,
          }));
          return { state, value: wrapPromiseValue(D.objectRef(nsId, 'Module', loc), loc) };
        }
      }
      const reached = collectReachableHeapTaint(state, specArg ? [specArg] : []);
      return { state, value: D.opaque(reached.chainIds, 'Promise', loc, reached.labels), mayThrow: true };
    }

    if (effectiveName === 'Object' && isDirectOrWin) {
      const allocEmptyObj = () => {
        const oid = siteObjId(ctx, state, instr, 'obj');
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
              bMeta = Object.freeze({ primitiveValue: srcVal });
            } else {
              bFields.length = D.interval(0, Infinity, loc, undefined, true);
              bNonEnum = D.freezeSet(['length']);
              bMeta = Object.freeze({
                any: D.opaque((srcVal && srcVal.assumptionIds) || [], 'String', loc, srcVal && srcVal.labels),
                widened: D.concrete(true, 'boolean', loc),
                primitiveValue: srcVal || D.opaque([], 'String', loc),
              });
            }
          } else if (srcVal) {
            bMeta = Object.freeze({ primitiveValue: srcVal });
          }
          const cellObj = {
            kind: boxKind,
            builtinBase: boxKind,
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
        } else if (v.kind === D.V.OPAQUE && v.typeNames && v.typeNames.size > 0) {
          let tnAcc = null;
          for (const tn of v.typeNames) {
            let sub;
            if (tn === 'null' || tn === 'undefined') {
              if (!emptyRef) emptyRef = allocEmptyObj();
              sub = emptyRef;
            } else if (tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
                       tn === 'BigInt' || tn === 'Symbol') {
              sub = boxPrimitive(tn, v);
            } else {
              const base = D.opaque(v.assumptionIds || [], tn, loc, v.labels);
              if (v.jsonDecoded) {
                sub = Object.freeze(Object.assign({}, base, v.jsonDepth ? { jsonDecoded: true, jsonDepth: v.jsonDepth } : { jsonDecoded: true }));
              } else if (v.jsonOrProto) {
                sub = Object.freeze(Object.assign({}, base, { jsonOrProto: true }));
              } else {
                sub = base;
              }
            }
            tnAcc = tnAcc ? D.join(tnAcc, sub, ctx.typeDB) : sub;
          }
          out = tnAcc || allocEmptyObj();
        } else if (v.kind === D.V.OPAQUE && v.typeName &&
                   v.typeName !== 'String' && v.typeName !== 'Number' &&
                   v.typeName !== 'Boolean' && v.typeName !== 'BigInt' && v.typeName !== 'Symbol') {
          out = v;
        } else if (v.kind === D.V.OPAQUE && !v.typeName && (v.jsonDecoded || v.jsonOrProto)) {
          const base = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
          const jdMeta = v.jsonDecoded
            ? (v.jsonDepth ? { jsonDecoded: true, jsonDepth: v.jsonDepth } : { jsonDecoded: true })
            : { jsonOrProto: true };
          out = Object.freeze(Object.assign({}, base, jdMeta));
        } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          let oneAcc = null;
          let seenStr = false;
          let seenNum = false;
          let seenBool = false;
          let seenBigInt = false;
          let seenNullish = false;
          let seenOther = false;
          for (let oi = 0; oi < v.values.length; oi++) {
            const x = v.values[oi];
            if (x === null || x === undefined) seenNullish = true;
            else if (typeof x === 'string') seenStr = true;
            else if (typeof x === 'number') seenNum = true;
            else if (typeof x === 'boolean') seenBool = true;
            else if (typeof x === 'bigint') seenBigInt = true;
            else seenOther = true;
          }
          if (seenNullish) {
            if (!emptyRef) emptyRef = allocEmptyObj();
            oneAcc = oneAcc ? D.join(oneAcc, emptyRef, ctx.typeDB) : emptyRef;
          }
          if (seenStr) {
            const b = boxPrimitive('String', v);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          if (seenNum) {
            const b = boxPrimitive('Number', v);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          if (seenBool) {
            const b = boxPrimitive('Boolean', v);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          if (seenBigInt) {
            const b = boxPrimitive('BigInt', v);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          if (seenOther || !oneAcc) {
            const b = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          out = oneAcc;
        } else {
          // ECMA-262 §7.1.18 ToObject: box String/Number/Boolean/BigInt/Symbol
          // primitives into their standard wrapper objects so prototype checks
          // (`Symbol.toStringTag in Object(v)`), `Object.prototype.toString`,
          // and `for..in` enumeration remain exact.
          let boxKind = null;
          if (v.kind === D.V.CONCRETE) {
            if (typeof v.value === 'string') boxKind = 'String';
            else if (typeof v.value === 'number') boxKind = 'Number';
            else if (typeof v.value === 'boolean') boxKind = 'Boolean';
            else if (typeof v.value === 'bigint') boxKind = 'BigInt';
          } else if (v.kind === D.V.INTERVAL) {
            boxKind = 'Number';
          } else if (v.kind === D.V.STR_PATTERN) {
            boxKind = 'String';
          } else if (v.kind === D.V.OPAQUE &&
              (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
               v.typeName === 'BigInt' || v.typeName === 'Symbol')) {
            boxKind = v.typeName;
          }
          if (boxKind) {
            out = boxPrimitive(boxKind, v);
          } else {
            out = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
          }
        }
        acc = acc ? D.join(acc, out, ctx.typeDB) : out;
      }
      const outVal = acc || allocEmptyObj();
      return { state, value: outVal };
    }

    if (effectiveName === 'Boolean' && isDirectOrWin) {
      if (effectiveArgs.length === 0) {
        return { state, value: D.concrete(false, 'boolean', loc) };
      }
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      const tr = D.truthiness(arg);
      if (tr !== null) {
        return { state, value: wrapNumResult(D.concrete(tr, 'boolean', loc), [arg]) };
      }
      return { state, value: wrapNumResult(D.opaque([], 'Boolean', loc), [arg]) };
    }
  
    if (effectiveName === 'String' && isDirectOrWin) {
      if (effectiveArgs.length === 0) {
        return { state, value: D.concrete('', 'string', loc) };
      }
      let arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc) };
      }
      if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
        const cr = await coerceObjectToPrimitive(ctx, state, instr, arg, 'string', loc);
        state = cr.state;
        if (cr.threw || D.isDefiniteThrow(state)) {
          return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
        }
        if (cr.value) arg = cr.value;
      }
      const evalStringVariant = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return null;
        const vVia = D.collectVia(v);
        if (v.kind === D.V.OPAQUE && v.typeName === 'Symbol' && !(v.typeNames && v.typeNames.size > 1)) {
          if (v.symbolName && v.symbolName !== 'any') {
            if (v.symbolName.startsWith('for:')) {
              const s = 'Symbol(' + v.symbolName.slice(4) + ')';
              let out = D.withFormula(D.concrete(s, 'string', loc, v.labels), SMT.mkConst(s));
              if (v.assumptionIds && v.assumptionIds.length > 0) out = D.withAssumptionIds(out, v.assumptionIds);
              if (vVia) out = D.withVia(out, vVia);
              return out;
            }
            if (v.symbolName.startsWith('unique:')) {
              if (v.hasExactDesc) {
                const s = 'Symbol(' + (typeof v.symbolDesc === 'string' ? v.symbolDesc : '') + ')';
                let out = D.withFormula(D.concrete(s, 'string', loc, v.labels), SMT.mkConst(s));
                if (v.assumptionIds && v.assumptionIds.length > 0) out = D.withAssumptionIds(out, v.assumptionIds);
                if (vVia) out = D.withVia(out, vVia);
                return out;
              }
              let out = D.opaque(v.assumptionIds || [], 'String', loc, v.labels);
              if (vVia) out = D.withVia(out, vVia);
              return out;
            }
            const s = 'Symbol(Symbol.' + v.symbolName + ')';
            let out = D.withFormula(D.concrete(s, 'string', loc, v.labels), SMT.mkConst(s));
            if (v.assumptionIds && v.assumptionIds.length > 0) out = D.withAssumptionIds(out, v.assumptionIds);
            if (vVia) out = D.withVia(out, vVia);
            return out;
          }
          let out = D.opaque(v.assumptionIds || [], 'String', loc, v.labels);
          if (vVia) out = D.withVia(out, vVia);
          return out;
        }
        if (v.kind === D.V.CONCRETE) {
          const s = typeof v.value === 'symbol' ? String(v.value) : concretePrimOrRegexToString(v);
          if (s !== null) {
            let out = D.withFormula(D.concrete(s, 'string', loc, v.labels), SMT.mkConst(s));
            if (v.assumptionIds && v.assumptionIds.length > 0) out = D.withAssumptionIds(out, v.assumptionIds);
            if (typeof v.value === 'string' && D.preserveValueMeta) {
              out = D.preserveValueMeta(v, out);
            } else if (v.sanitizedFor && v.labels && v.labels.size > 0) {
              out = D.withSanitizedFor(out, v.sanitizedFor);
            }
            if (vVia) out = D.withVia(out, vVia);
            return out;
          }
        }
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
            v.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) {
          let allStr = true;
          const seen = new Set();
          const strs = [];
          for (let oi = 0; oi < v.values.length; oi++) {
            const x = v.values[oi];
            if (typeof x !== 'string') allStr = false;
            const sx = String(x);
            if (!seen.has(sx)) {
              seen.add(sx);
              strs.push(sx);
            }
          }
          if (strs.length === 1) {
            let out = D.withFormula(D.concrete(strs[0], 'string', loc, v.labels), SMT.mkConst(strs[0]));
            if (v.assumptionIds && v.assumptionIds.length > 0) out = D.withAssumptionIds(out, v.assumptionIds);
            if (allStr && D.preserveValueMeta) out = D.preserveValueMeta(v, out);
            else if (v.sanitizedFor && v.labels && v.labels.size > 0) out = D.withSanitizedFor(out, v.sanitizedFor);
            if (vVia) out = D.withVia(out, vVia);
            return out;
          }
          let out = D.oneOf(strs, 'string', loc, v.labels);
          if (v.assumptionIds && v.assumptionIds.length > 0) out = D.withAssumptionIds(out, v.assumptionIds);
          if (allStr && D.preserveValueMeta) out = D.preserveValueMeta(v, out);
          else if (v.sanitizedFor && v.labels && v.labels.size > 0) out = D.withSanitizedFor(out, v.sanitizedFor);
          if (vVia) out = D.withVia(out, vVia);
          return out;
        }
        if (v.kind === D.V.STR_PATTERN) {
          return v;
        }
        if (v.kind === D.V.OPAQUE && v.typeName === 'String' && !(v.typeNames && v.typeNames.size > 1)) {
          return v;
        }
        if (v.kind === D.V.OPAQUE && v.typeName === 'Boolean' && !(v.typeNames && v.typeNames.size > 1)) {
          let out = D.oneOf(['false', 'true'], 'string', loc, v.labels);
          if (v.assumptionIds && v.assumptionIds.length > 0) out = D.withAssumptionIds(out, v.assumptionIds);
          if (v.sanitizedFor && v.labels && v.labels.size > 0) out = D.withSanitizedFor(out, v.sanitizedFor);
          if (vVia) out = D.withVia(out, vVia);
          return out;
        }
        const reached = collectReachableHeapTaint(state, [v]);
        let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        const argF = extractValueFormula(v);
        if (argF && argF.expr && argF.stringResult) {
          out = D.withFormula(out, argF);
        }
        let outSan = (v.sanitizedFor && reached.labels.size > 0) ? new Set(v.sanitizedFor) : null;
        let isPrim = false;
        if (v.kind === D.V.INTERVAL) isPrim = true;
        else if (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' ||
            v.typeName === 'BigInt' || v.typeName === 'Symbol' || v.typeName === 'String')) {
          isPrim = true;
        }
        if (isPrim) {
          for (const tok of ['!__proto__', '!constructor', '!prototype']) {
            if (D.valueExcludesKey(v, tok)) {
              if (!outSan) outSan = new Set();
              outSan.add(tok);
            }
          }
          if (v.sanitizedFor) {
            for (const tok of v.sanitizedFor) {
              if (D.isKeyExclTok && D.isKeyExclTok(tok) && D.valueExcludesKey(v, tok)) {
                if (!outSan) outSan = new Set();
                outSan.add(tok);
              }
            }
          }
        }
        if (outSan && outSan.size > 0) {
          out = D.withSanitizedFor(out, outSan);
        }
        if (vVia) out = D.withVia(out, vVia);
        return out;
      };
      const variants = D.disjunctVariants(arg);
      let acc = null;
      for (let vi = 0; vi < variants.length; vi++) {
        const sub = evalStringVariant(variants[vi]);
        if (!sub || sub.kind === D.V.BOTTOM) continue;
        acc = acc ? D.join(acc, sub, ctx.typeDB) : sub;
      }
      return { state, value: acc || D.opaque([], 'String', loc) };
    }

    if (effectiveName === 'Number' && isDirectOrWin) {
      if (effectiveArgs.length === 0) {
        return { state, value: D.withFormula(D.concrete(0, 'number', loc), SMT.mkConst(0)) };
      }
      let arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'Number', loc) };
      }
      if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
        const cr = await coerceObjectToPrimitive(ctx, state, instr, arg, 'number', loc);
        state = cr.state;
        if (cr.threw || D.isDefiniteThrow(state)) {
          return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
        }
        if (cr.value) arg = cr.value;
      }
      if (arg.kind === D.V.CONCRETE) {
        if (typeof arg.value === 'symbol') {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const n = Number(arg.value);
        return { state, value: wrapNumResult(D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n)), [arg]) };
      }
      if (arg.kind === D.V.ONE_OF && Array.isArray(arg.values) && arg.values.length > 0 &&
          arg.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function' && typeof x !== 'symbol'))) {
        const seen = new Set();
        const nums = [];
        let hasNaN = false;
        for (let oi = 0; oi < arg.values.length; oi++) {
          const n = Number(arg.values[oi]);
          if (Number.isNaN(n)) {
            if (!hasNaN) { hasNaN = true; nums.push(NaN); }
          } else if (!seen.has(n)) {
            seen.add(n);
            nums.push(n);
          }
        }
        if (nums.length === 1) {
          const base = Number.isNaN(nums[0])
            ? D.concrete(NaN, 'number', loc)
            : D.withFormula(D.concrete(nums[0], 'number', loc), SMT.mkConst(nums[0]));
          return { state, value: wrapNumResult(base, [arg]) };
        }
        return { state, value: wrapNumResult(D.oneOf(nums, 'number', loc), [arg]) };
      }
      if (arg.kind === D.V.INTERVAL) {
        return { state, value: wrapNumResult(arg, [arg]) };
      }
      if (arg.kind === D.V.OPAQUE && arg.typeName === 'Boolean' && !(arg.typeNames && arg.typeNames.size > 1)) {
        return { state, value: wrapNumResult(D.oneOf([0, 1], 'number', loc), [arg]) };
      }
      return { state, value: wrapNumResult(D.opaque([], 'Number', loc), [arg]) };
    }

    if (effectiveName === 'Symbol' && isDirectOrWin) {
      let rawDesc = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      let hasExactDesc = false;
      let symbolDesc = undefined;
      let symLabels = D.EMPTY_LABELS;
      let symChain = [];
      let anyMayThrow = false;
      if (!rawDesc || (rawDesc.kind === D.V.CONCRETE && rawDesc.value === undefined)) {
        hasExactDesc = true;
        symbolDesc = undefined;
        if (rawDesc && rawDesc.labels && rawDesc.labels.size > 0) symLabels = rawDesc.labels;
        if (rawDesc && rawDesc.assumptionIds && rawDesc.assumptionIds.length > 0) symChain = rawDesc.assumptionIds.slice();
      } else {
        const dVars = D.disjunctVariants(rawDesc);
        let sawUndef = false;
        const nonUndef = [];
        for (let di = 0; di < dVars.length; di++) {
          const dv = dVars[di];
          if (!dv || dv.kind === D.V.BOTTOM) continue;
          if (dv.kind === D.V.CONCRETE && dv.value === undefined) {
            sawUndef = true;
          } else {
            nonUndef.push(dv);
          }
        }
        if (nonUndef.length === 0) {
          hasExactDesc = true;
          symbolDesc = undefined;
        } else {
          const toCoerce = nonUndef.length === 1 ? nonUndef[0] : D.disjunct(nonUndef, loc);
          const cr = await coerceToStringArg(ctx, state, instr, toCoerce, loc);
          state = cr.state;
          if (cr.threw || D.isDefiniteThrow(state)) {
            if (!sawUndef) {
              return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
            }
            anyMayThrow = true;
            hasExactDesc = true;
            symbolDesc = undefined;
          } else {
            if (cr.mayThrow) anyMayThrow = true;
            const sv = cr.value;
            if (!sawUndef && sv && sv.kind === D.V.CONCRETE && typeof sv.value === 'string') {
              hasExactDesc = true;
              symbolDesc = sv.value;
            }
            const reached = collectReachableHeapTaint(state, sv && sv !== rawDesc ? [rawDesc, sv] : [rawDesc]);
            symLabels = reached.labels;
            symChain = reached.chainIds;
          }
        }
      }
      const symKey = 'unique:' + siteObjId(ctx, state, instr, 'sym');
      let symIsSummary = false;
      if (ctx && ctx.alloc && ctx.alloc.singletonSymIds) {
        if (ctx.alloc.singletonSymIds.has(symKey)) {
          ctx.alloc.multiAllocSymIds.add(symKey);
          symIsSummary = true;
        } else {
          ctx.alloc.singletonSymIds.add(symKey);
        }
      }
      const extra = { symbolName: symKey };
      if (hasExactDesc) {
        extra.hasExactDesc = true;
        if (typeof symbolDesc === 'string') extra.symbolDesc = symbolDesc;
      }
      if (symIsSummary) extra.symIsSummary = true;
      const out = Object.freeze(Object.assign({}, D.opaque(symChain, 'Symbol', loc, symLabels), extra));
      return anyMayThrow ? { state, value: out, mayThrow: true } : { state, value: out };
    }

    if ((effectiveName === 'parseInt' || effectiveName === 'parseFloat' ||
         effectiveName === 'isNaN' || effectiveName === 'isFinite') && isDirectOrWin) {
      let arg0 = unwrapPromiseValue(effectiveArgs[0]);
      if (arg0 && (arg0.kind === D.V.OBJECT || arg0.kind === D.V.DISJUNCT)) {
        const hint = (effectiveName === 'parseInt' || effectiveName === 'parseFloat') ? 'string' : 'number';
        const cr = await coerceObjectToPrimitive(ctx, state, instr, arg0, hint, loc);
        state = cr.state;
        if (cr.value) arg0 = cr.value;
      }
      if (effectiveName === 'parseInt') {
        let radArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        if (radArg && (radArg.kind === D.V.OBJECT || radArg.kind === D.V.DISJUNCT)) {
          const rcr = await coerceObjectToPrimitive(ctx, state, instr, radArg, 'number', loc);
          state = rcr.state;
          if (rcr.value) radArg = rcr.value;
        }
        if ((arg0 && arg0.kind === D.V.CONCRETE && typeof arg0.value === 'symbol') ||
            (radArg && radArg.kind === D.V.CONCRETE && (typeof radArg.value === 'symbol' || typeof radArg.value === 'bigint'))) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const srcArgs = radArg ? [arg0, radArg] : [arg0];
        if (arg0 && arg0.kind === D.V.CONCRETE &&
            (!radArg || radArg.kind === D.V.CONCRETE)) {
          const n = radArg ? parseInt(String(arg0.value), Number(radArg.value)) : parseInt(String(arg0.value));
          return { state, value: wrapNumResult(D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n)), srcArgs) };
        }
        if (arg0 && arg0.kind === D.V.ONE_OF && Array.isArray(arg0.values) && arg0.values.length > 0 &&
            (!radArg || radArg.kind === D.V.CONCRETE)) {
          const parts = [];
          let anySym = false;
          for (let i = 0; i < arg0.values.length; i++) {
            const v = arg0.values[i];
            if (typeof v === 'symbol') { anySym = true; continue; }
            const n = radArg ? parseInt(String(v), Number(radArg.value)) : parseInt(String(v));
            parts.push(D.concrete(n, 'number', loc));
          }
          if (anySym && parts.length === 0) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          if (parts.length > 0) {
            const out = wrapNumResult(D.joinMany(parts, ctx.typeDB), srcArgs);
            return anySym ? { state, value: out, mayThrow: true } : { state, value: out };
          }
        }
        return { state, value: wrapNumResult(D.opaque([], 'Number', loc), srcArgs) };
      }
      if (effectiveName === 'parseFloat') {
        if (arg0 && arg0.kind === D.V.CONCRETE && typeof arg0.value === 'symbol') {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (arg0 && arg0.kind === D.V.CONCRETE) {
          const n = parseFloat(String(arg0.value));
          return { state, value: wrapNumResult(D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n)), [arg0]) };
        }
        if (arg0 && arg0.kind === D.V.ONE_OF && Array.isArray(arg0.values) && arg0.values.length > 0) {
          const parts = [];
          let anySym = false;
          for (let i = 0; i < arg0.values.length; i++) {
            const v = arg0.values[i];
            if (typeof v === 'symbol') { anySym = true; continue; }
            parts.push(D.concrete(parseFloat(String(v)), 'number', loc));
          }
          if (anySym && parts.length === 0) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          if (parts.length > 0) {
            const out = wrapNumResult(D.joinMany(parts, ctx.typeDB), [arg0]);
            return anySym ? { state, value: out, mayThrow: true } : { state, value: out };
          }
        }
        return { state, value: wrapNumResult(D.opaque([], 'Number', loc), [arg0]) };
      }
      if (effectiveName === 'isNaN') {
        if (arg0 && arg0.kind === D.V.CONCRETE) {
          if (typeof arg0.value === 'symbol' || typeof arg0.value === 'bigint') {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const b = isNaN(arg0.value);
          return { state, value: wrapNumResult(D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b)), [arg0]) };
        }
        if (arg0 && arg0.kind === D.V.INTERVAL) {
          return { state, value: wrapNumResult(D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)), [arg0]) };
        }
        return { state, value: wrapNumResult(D.opaque([], 'Boolean', loc), [arg0]) };
      }
      if (effectiveName === 'isFinite') {
        if (arg0 && arg0.kind === D.V.CONCRETE) {
          if (typeof arg0.value === 'symbol' || typeof arg0.value === 'bigint') {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const b = isFinite(arg0.value);
          return { state, value: wrapNumResult(D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b)), [arg0]) };
        }
        if (arg0 && arg0.kind === D.V.INTERVAL && Number.isFinite(arg0.lo) && Number.isFinite(arg0.hi)) {
          return { state, value: wrapNumResult(D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)), [arg0]) };
        }
        return { state, value: wrapNumResult(D.opaque([], 'Boolean', loc), [arg0]) };
      }
    }
  
    if (effectiveName === 'structuredClone' && isDirectOrWin) {
      const arg = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
      return await deepCloneValue(ctx, state, instr, arg || D.concrete(undefined, undefined, loc), loc, new Map());
    }
  
    if ((callee && callee.typeName === 'GlobalAtob') || (effectiveName === 'atob' && isWinThis)) {
      if (effectiveArgs.length === 0 && !getSpreadTail(effectiveArgs)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const rawArg = unwrapPromiseValue(effectiveArgs[0]);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const decoded = decodeBase64Strict(arg.value);
        if (decoded !== null) {
          let out = D.concrete(decoded, 'string', loc, arg.labels);
          if (arg.assumptionIds && arg.assumptionIds.length > 0) {
            out = D.withAssumptionIds(out, arg.assumptionIds);
          }
          return { state, value: out };
        }
        return { state, threw: true, thrownValue: D.opaque([], 'DOMException', loc) };
      }
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = formulaForValue(ctx, arg || rawArg, loc);
      if (argF && argF.stringResult) {
        out = D.withFormula(out, SMT.mkApp('js.atob', [argF], { stringResult: true }));
      }
      return { state, value: out, mayThrow: true };
    }
  
    if ((callee && callee.typeName === 'GlobalDecodeURIComponent') ||
        (callee && callee.typeName === 'GlobalDecodeURI') ||
        ((effectiveName === 'decodeURIComponent' || effectiveName === 'decodeURI') && isWinThis)) {
      const isComponent = (callee && callee.typeName === 'GlobalDecodeURIComponent') ||
        effectiveName === 'decodeURIComponent';
      const opName = isComponent ? 'decodeURIComponent' : 'decodeURI';
      const rawArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const decoded = decodeUriSafe(arg.value, isComponent);
        if (decoded !== null) {
          let out = D.concrete(decoded, 'string', loc, arg.labels);
          if (arg.assumptionIds && arg.assumptionIds.length > 0) {
            out = D.withAssumptionIds(out, arg.assumptionIds);
          }
          return { state, value: out };
        }
        return { state, threw: true, thrownValue: D.opaque([], 'URIError', loc) };
      }
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = formulaForValue(ctx, arg || rawArg, loc);
      if (argF && argF.stringResult) {
        out = D.withFormula(out, SMT.mkApp('js.' + opName, [argF], { stringResult: true }));
      }
      return { state, value: out, mayThrow: true };
    }
  
    if ((callee && callee.typeName === 'GlobalEncodeURIComponent') ||
        (callee && callee.typeName === 'GlobalEncodeURI') ||
        ((effectiveName === 'encodeURIComponent' || effectiveName === 'encodeURI') && isWinThis)) {
      const isComponent = (callee && callee.typeName === 'GlobalEncodeURIComponent') ||
        effectiveName === 'encodeURIComponent';
      const opName = isComponent ? 'encodeURIComponent' : 'encodeURI';
      // Fact bundles of the encoders' output alphabets (src/taint-facts.js).
      const sanList = isComponent ? ['@encodeURIComponent'] : ['@encodeURI'];
      const rawArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      // Concrete folding: validate UTF-16 surrogates directly (D13).
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        let hasLoneSurrogate = false;
        const sv = arg.value;
        for (let si = 0; si < sv.length; si++) {
          const cu = sv.charCodeAt(si);
          if (cu >= 0xD800 && cu <= 0xDBFF) {
            if (si + 1 < sv.length) {
              const nextCu = sv.charCodeAt(si + 1);
              if (nextCu >= 0xDC00 && nextCu <= 0xDFFF) { si++; continue; }
            }
            hasLoneSurrogate = true;
            break;
          }
          if (cu >= 0xDC00 && cu <= 0xDFFF) {
            hasLoneSurrogate = true;
            break;
          }
        }
        if (hasLoneSurrogate) {
          return { state, threw: true, thrownValue: D.opaque([], 'URIError', loc) };
        }
        const encoded = isComponent ? encodeURIComponent(sv) : encodeURI(sv);
        let out = D.concrete(encoded, 'string', loc, arg.labels);
        if (arg.assumptionIds && arg.assumptionIds.length > 0) {
          out = D.withAssumptionIds(out, arg.assumptionIds);
        }
        if (arg.labels && arg.labels.size > 0) {
          out = D.withSanitizedFor(out, sanList);
        }
        return { state, value: out };
      }
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      if (reached.labels && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, sanList);
      }
      const argF = formulaForValue(ctx, arg || rawArg, loc);
      if (argF && argF.stringResult) {
        out = D.withFormula(out, SMT.mkApp('js.' + opName, [argF], { stringResult: true }));
      }
      return { state, value: out, mayThrow: true };
    }

    if ((callee && callee.typeName === 'GlobalEscape') ||
        (callee && callee.typeName === 'GlobalUnescape') ||
        ((effectiveName === 'escape' || effectiveName === 'unescape') && isWinThis)) {
      const isEsc = (callee && callee.typeName === 'GlobalEscape') || effectiveName === 'escape';
      const rawArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc) };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const resStr = isEsc ? escape(arg.value) : unescape(arg.value);
        let out = D.concrete(resStr, 'string', loc, arg.labels);
        if (arg.assumptionIds && arg.assumptionIds.length > 0) {
          out = D.withAssumptionIds(out, arg.assumptionIds);
        }
        if (isEsc && arg.labels && arg.labels.size > 0) {
          out = D.withSanitizedFor(out, ['@escape']);
        }
        return { state, value: out };
      }
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      if (isEsc && reached.labels && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, ['@escape']);
      }
      return { state, value: out };
    }
  
    if ((callee && callee.typeName === 'GlobalBtoa') || (effectiveName === 'btoa' && isWinThis)) {
      if (effectiveArgs.length === 0 && !getSpreadTail(effectiveArgs)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const rawArg = unwrapPromiseValue(effectiveArgs[0]);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const encoded = encodeBase64Latin1(arg.value);
        if (encoded !== null) {
          let out = D.concrete(encoded, 'string', loc, arg.labels);
          if (arg.assumptionIds && arg.assumptionIds.length > 0) {
            out = D.withAssumptionIds(out, arg.assumptionIds);
          }
          out = D.withSanitizedFor(out, ['@base64']);
          return { state, value: out };
        }
        return { state, threw: true, thrownValue: D.opaque([], 'DOMException', loc) };
      }
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      if (reached.labels && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, ['@base64']);
      }
      return { state, value: out, mayThrow: true };
    }
  
    if (effectiveName === 'RegExp' && isDirectOrWin) {
      const p0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const f1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const f1Undef = !f1 || (f1.kind === D.V.CONCRETE && f1.value === undefined);
      // ECMA-262 §22.2.3.1: RegExp(re) with no flags argument returns `re` unchanged
      // when `re` is already a RegExp instance with untampered `.constructor`.
      if (f1Undef && p0 && p0.kind === D.V.OBJECT && p0.objId) {
        const pc = D.overlayGet(state.heap, p0.objId);
        if (pc && pc.kind === 'RegExp' && !(pc.fields && hasOwn(pc.fields, 'constructor')) &&
            !(pc.getters && hasOwn(pc.getters, 'constructor'))) {
          return { state, value: p0 };
        }
      }
      const reVal = buildConcreteRegExpValue(effectiveArgs[0], effectiveArgs[1], loc, state);
      if (reVal) {
        const flags = (reVal.value && typeof reVal.value.flags === 'string') ? reVal.value.flags : '';
        if (flags.indexOf('g') !== -1 || flags.indexOf('y') !== -1) {
          const allocated = allocStatefulRegExpCell(ctx, state, instr, 'nre', reVal.value, reVal.labels, loc);
          return { state: allocated.state, value: allocated.ref };
        }
        return { state, value: reVal };
      }
      const ctorCallee = (callee && TDB.builtinNameOf(ctx.typeDB, callee) === 'RegExp')
        ? callee
        : D.opaque([], 'GlobalRegExpCtor', loc);
      const res = await applyConstructValue(ctx, state, instr, ctorCallee, effectiveArgs, loc);
      if (res) return res;
      return null;
    }

    // ECMA-262 §23.1.1.1: calling `Array(...values)` as a function is
    // equivalent to `new Array(...values)` with the same arguments.
    if (effectiveName === 'Array' && isDirectOrWin) {
      const ctorCallee = (callee && TDB.builtinNameOf(ctx.typeDB, callee) === 'Array')
        ? callee
        : D.opaque([], 'GlobalArrayCtor', loc);
      const res = await applyConstructValue(ctx, state, instr, ctorCallee, effectiveArgs, loc);
      if (res) return res;
      return null;
    }

    // `fetch("data:...")` on a static, untainted literal `data:` URL performs
    // no network I/O and returns hardcoded page data rather than attacker-
    // controlled network bytes. Tainted `data:` URLs fall through to normal
    // taint-propagating TypeDB handling.
    if ((callee && callee.typeName === 'GlobalFetch') || (effectiveName === 'fetch' && isWinThis)) {
      const urlArg = unwrapPromiseValue(effectiveArgs[0]);
      if (urlArg && urlArg.kind === D.V.CONCRETE && typeof urlArg.value === 'string' &&
          /^data:/i.test(urlArg.value.trim()) && (!urlArg.labels || urlArg.labels.size === 0)) {
        const staticResp = Object.freeze(Object.assign(
          {},
          D.opaque([], 'Response', loc),
          { staticDataUrl: true }
        ));
        return { state, value: wrapPromiseValue(staticResp, loc) };
      }
      return null;
    }

    return null;
  }

  return { applyBuiltinGlobalCall };
}

module.exports = { createCoreGlobals };
