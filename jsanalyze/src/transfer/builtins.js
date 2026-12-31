// transfer/builtins.js — Modular dispatcher for JS & Web-API builtins.
// Composes focused domain handler modules under `src/transfer/builtins/`
// with exact dispatch ordering and zero circular requires.

'use strict';

const D = require('../domain.js');
const BOUNDS = require('../bounds.js');
const { REASONS } = require('../assumptions.js');
const SMT = require('../smt.js');
const TDB = require('../typedb.js');
const { createCoreBuiltins } = require('./builtins/core.js');
const { createArrayHelpers } = require('./builtins/array-helpers.js');
const { createArrayBinaryBuiltins } = require('./builtins/array-binary.js');
const { createArrayMethods } = require('./builtins/array-methods.js');
const { createArrayIterBuiltins } = require('./builtins/array-iter.js');
const { createArrayStatics } = require('./builtins/array-statics.js');
const { createObjectDescriptors } = require('./builtins/object-descriptors.js');
const { createObjectKeysEntries } = require('./builtins/object-keys.js');
const { createObjectProtoMeta } = require('./builtins/object-proto.js');
const { createObjectReflectProto } = require('./builtins/object-reflect.js');
const { createCollectionBuiltins } = require('./builtins/collections.js');
const { createWebBuiltins } = require('./builtins/web.js');
const { createStringRegexpHelpers } = require('./builtins/string-regexp-helpers.js');
const { createStringReplaceBuiltins } = require('./builtins/string-replace.js');
const { createStringMatchBuiltins } = require('./builtins/string-match.js');
const { createStringRegexpBuiltins } = require('./builtins/string-regexp.js');
const { getFunctionById } = require('./primitives.js');
const { refineClosureCellIfRead } = require('../worklist/refine.js');

function decodeBase64Strict(raw) { return SMT.decodeBase64Latin1(raw); }
function encodeBase64Latin1(raw) { return SMT.encodeBase64Latin1(raw); }
function decodeUriSafe(raw, isComponent) { return SMT.decodePercentUtf8(raw, !isComponent); }

const BINARY_CELL_KINDS = D.freezeSet([
  'Blob', 'ArrayBuffer', 'TypedArray', 'DataView', 'WeakRef',
]);

const WEB_INSTANCE_KINDS = D.freezeSet([
  'Proxy', 'URL', 'URLSearchParams', 'Headers', 'FormData',
  'Request', 'Response', 'FileReader', 'AbortController', 'AbortSignal', 'TrustedTypePolicy',
]);

const WEB_INSTANCE_TYPES = D.freezeSet([
  'Request', 'Response', 'FileReader', 'TextEncoder', 'URLSearchParams', 'URL', 'Headers', 'FormData', 'HTMLCanvasElement',
]);

const ARRAY_ITER_METHODS = D.freezeSet([
  'forEach', 'map', 'flatMap', 'filter', 'find', 'findLast',
  'findIndex', 'findLastIndex', 'some', 'every', 'reduce', 'reduceRight',
  'includes', 'indexOf', 'lastIndexOf',
]);

const STRING_REGEXP_METHODS = D.freezeSet([
  '@@matchAll', 'at', 'charAt', 'charCodeAt', 'codePointAt', 'concat', 'endsWith',
  'exec', 'includes', 'indexOf', 'lastIndexOf', 'match', 'matchAll',
  'normalize', 'padEnd', 'padStart', 'raw', 'repeat', 'replace',
  'replaceAll', 'search', 'slice', 'split', 'startsWith', 'substr',
  'substring', 'test', 'toLowerCase', 'toUpperCase', 'trim', 'trimEnd',
  'trimLeft', 'trimRight', 'trimStart',
]);

const OPAQUE_ARRAY_METHODS = D.freezeSet([
  'push', 'pop', 'shift', 'unshift', 'splice', 'reverse', 'sort', 'fill', 'copyWithin',
  'slice', 'concat', 'forEach', 'map', 'flatMap', 'filter',
  'find', 'findLast', 'findIndex', 'findLastIndex', 'some', 'every',
  'reduce', 'reduceRight',
]);

const OBJECT_REFLECT_METHODS = D.freezeSet([
  '__getProto__', '__setProto__', 'hasOwnProperty', 'propertyIsEnumerable',
  'isPrototypeOf', '__defineGetter__', '__defineSetter__',
  '__lookupGetter__', '__lookupSetter__',
]);

function createBuiltins(deps) {
  const {
    DEFAULT_ITERATOR_METHOD, PROMISE_METHODS,
    hasOwn, resolveCallReturnViaDB, applyCallWrites, collectReachableHeapTaint,
    propLookupForVariant, isDefinitelyNotCallable, isArrayCell, inspectArrayCell,
    allocArrayFromValues, replaceHeapCell, isMapCell, isSetCell, isWeakSetCell,
    isGeneratorCell, getSpreadTail,
  } = deps;
  const baseDeps = Object.assign(Object.create(deps), {
    decodeBase64Strict,
    encodeBase64Latin1,
    decodeUriSafe,
  });

  const _web = createWebBuiltins(baseDeps);
  const _core = createCoreBuiltins(baseDeps);
  const _arrayHelpers = createArrayHelpers(baseDeps);
  const _arrayBinary = createArrayBinaryBuiltins(baseDeps, _arrayHelpers);
  const _arrayMethods = createArrayMethods(baseDeps, _arrayHelpers);
  const _arrayIter = createArrayIterBuiltins(baseDeps, _arrayHelpers);
  const _arrayStatics = createArrayStatics(baseDeps, _arrayHelpers);
  const _objDesc = createObjectDescriptors(baseDeps);
  const _objKeys = createObjectKeysEntries(baseDeps, _objDesc);
  const _objProto = createObjectProtoMeta(baseDeps, _objDesc);
  const _objReflect = createObjectReflectProto(baseDeps, _objDesc, _objProto);
  const _collections = createCollectionBuiltins(baseDeps);
  const _stringRegexpHelpers = createStringRegexpHelpers(baseDeps);
  const _stringReplace = createStringReplaceBuiltins(baseDeps, _stringRegexpHelpers);
  const _stringMatch = createStringMatchBuiltins(baseDeps, _stringRegexpHelpers);
  const _stringRegexp = createStringRegexpBuiltins(baseDeps, _stringRegexpHelpers, _stringReplace, _stringMatch);

  function finishArrayInstancesSync(ctx, state, instr, tv, effectiveArgs, loc, weak, m, cell) {
    const arrCell = (tv.objId === 'builtin:Array.prototype' && (!cell || (cell.kind !== 'Array' && cell.kind !== 'Proxy')))
      ? Object.freeze(Object.assign(
          cell ? Object.assign({}, cell) : { origin: null },
          {
            kind: 'Array',
            typeName: 'Array',
            fields: (cell && cell.fields && hasOwn(cell.fields, 'length'))
              ? cell.fields
              : Object.freeze(Object.assign(Object.create(null), cell && cell.fields, {
                  length: D.concrete(0, 'number', loc),
                })),
          }
        ))
      : cell;
    if (!isArrayCell(tv, arrCell)) return null;
    if (tv.objId === 'builtin:Array.prototype' && ctx && _arrayHelpers.PROXY_ARRAY_MUTATE_METHODS.has(m)) {
      ctx.tamper.builtinProtoTouched = true;
    }
    const info = inspectArrayCell(arrCell);
    if (!weak && _arrayHelpers.PROXY_ARRAY_MUTATE_METHODS.has(m)) {
      D.noteAuxMetaRead(state.heap, tv.objId, D.AUX_META_IS_SUMMARY);
    }
    const mutWeak = weak || !!arrCell.isSummary;
    const r1 = _arrayMethods.handle(ctx, state, instr, tv, arrCell, info, effectiveArgs, loc, weak, mutWeak, m);
    if (r1 !== null) {
      if (typeof r1.then === 'function') {
        return (async () => {
          const resolved = await r1;
          if (resolved !== null) return resolved;
          if (!ARRAY_ITER_METHODS.has(m)) return null;
          return _arrayIter.handleArray(ctx, state, instr, tv, arrCell, info, effectiveArgs, loc, weak, mutWeak, m);
        })();
      }
      return r1;
    }
    if (!ARRAY_ITER_METHODS.has(m)) return null;
    return _arrayIter.handleArray(ctx, state, instr, tv, arrCell, info, effectiveArgs, loc, weak, mutWeak, m);
  }

  async function handleArrayInstancesAsync(ctx, state, instr, tv, effectiveArgs, loc, weak, m, cell, checkBinary) {
    if (checkBinary) {
      const binRes = await _arrayBinary.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
      if (binRes !== null) return binRes;
    }
    if (cell && cell.kind === 'Proxy') {
      const proxyRes = await _arrayHelpers.handleProxyArray(
        ctx, state, instr, tv, effectiveArgs, loc, weak, m, handleArrayInstances
      );
      if (proxyRes !== null) return proxyRes;
    }
    return finishArrayInstancesSync(ctx, state, instr, tv, effectiveArgs, loc, weak, m, cell);
  }

  function handleArrayInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m, callee) {
    if (tv.kind !== D.V.OBJECT || !tv.objId) return null;
    let cell;
    if (m === 'push' && tv.objId !== 'builtin:Array.prototype' && effectiveArgs.length >= 1 &&
        !(instr && instr.spreadIndices && instr.spreadIndices.length > 0)) {
      const raw = D.overlayGetRaw(state.heap, tv.objId);
      const isPlainWidenedPush = !!(raw && raw.kind === 'Array' && (raw.typeName === 'Array' || raw.typeName === null) &&
        !raw.getters && !raw.setters && !raw.symbols && !raw.symbolGetters && !raw.symbolSetters &&
        !raw.entries && !(raw.maybeAbsentFields && raw.maybeAbsentFields.has('length')) &&
        !raw.maybeAbsentEntries && !raw.absentOwn &&
        !raw.nonEnum && !raw.nonEnumSymbols && !raw.nonWritable && !raw.nonConfig &&
        !raw.protoUnknown && !raw.copiedFrom && !raw.cwCopiedFrom &&
        !raw.denseBounded &&
        raw.meta && raw.meta.widened && raw.meta.widened.kind === D.V.CONCRETE && raw.meta.widened.value === true &&
        raw.fields && raw.fields.length &&
        raw.fields.length.kind === D.V.INTERVAL && raw.fields.length.hi === Infinity);
      let metaClean = isPlainWidenedPush;
      if (metaClean) {
        for (const mk in raw.meta) {
          if (Object.prototype.hasOwnProperty.call(raw.meta, mk) && mk !== 'any' && mk !== 'widened') {
            metaClean = false;
            break;
          }
        }
      }
      if (metaClean) {
        cell = D.overlayGetField(state.heap, tv.objId, 'length');
      } else {
        cell = D.overlayGet(state.heap, tv.objId);
      }
    } else {
      cell = D.overlayGet(state.heap, tv.objId);
    }
    if (cell && cell.kind === 'Proxy') {
      return handleArrayInstancesAsync(ctx, state, instr, tv, effectiveArgs, loc, weak, m, cell, false);
    }
    if (cell && BINARY_CELL_KINDS.has(cell.kind)) {
      const binRes = _arrayBinary.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
      if (binRes && typeof binRes.then === 'function') {
        return binRes.then((r) => r !== null ? r : finishArrayInstancesSync(ctx, state, instr, tv, effectiveArgs, loc, weak, m, cell));
      }
      if (binRes !== null) return binRes;
    }
    if (tv.objId !== 'builtin:Array.prototype' && !isArrayCell(tv, cell)) {
      if ((m === 'push' || m === 'unshift' || m === 'slice') && cell && !cell.isDomCell &&
          (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Arguments') &&
          callee && callee.kind === D.V.BOUND_METHOD && callee.ownerType === 'Array' && callee.methodName === m) {
        const gr = m === 'slice'
          ? applyGenericArraySlice(ctx, state, instr, tv, cell, effectiveArgs, loc, weak)
          : applyGenericArrayPushUnshift(ctx, state, tv, cell, m, effectiveArgs, loc, weak);
        if (gr) {
          const nextSt = gr.cellMayThrow ? D.setMayThrow(gr.state, true) : gr.state;
          return { state: nextSt, value: gr.value, mayThrow: !!gr.cellMayThrow };
        }
      }
      return null;
    }
    return finishArrayInstancesSync(ctx, state, instr, tv, effectiveArgs, loc, weak, m, cell);
  }

  function handleObjectReflectAndProto(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin) {
    if (tvBuiltin === 'util' && m === 'inherits') {
      const ctor = effectiveArgs.length >= 1 ? effectiveArgs[0] : null;
      const superCtor = effectiveArgs.length >= 2 ? effectiveArgs[1] : null;
      if (!ctor || !superCtor || ctor.kind === D.V.BOTTOM || superCtor.kind === D.V.BOTTOM) {
        return { state, value: D.concrete(undefined, undefined, loc) };
      }
      const lookupProto = (val) => {
        const vs = D.disjunctVariants(val);
        let acc = null;
        for (let i = 0; i < vs.length; i++) {
          const v = vs[i];
          if (!v || v.kind === D.V.BOTTOM) continue;
          const p = propLookupForVariant(ctx, state, v, { propName: 'prototype' }, loc);
          if (p && p.kind !== D.V.BOTTOM) acc = acc ? D.join(acc, p, ctx.typeDB) : p;
        }
        return acc;
      };
      const ctorProto = lookupProto(ctor);
      const superProto = lookupProto(superCtor);
      let nextState = state;
      const ctorVars = D.disjunctVariants(ctor);
      const mutWeak = weak || ctorVars.length > 1;
      for (let i = 0; i < ctorVars.length; i++) {
        const cv = ctorVars[i];
        const cid = (cv && cv.kind === D.V.OBJECT && cv.objId)
          ? cv.objId
          : (cv && cv.kind === D.V.CLOSURE && cv.fnId ? 'fn:' + cv.fnId : null);
        if (!cid) continue;
        const cCell = D.overlayGet(nextState.heap, cid);
        if (cCell) {
          const w = mutWeak || !!cCell.isSummary;
          const prev = cCell.fields && hasOwn(cCell.fields, 'super_') ? cCell.fields.super_ : null;
          const written = (w && prev) ? D.join(prev, superCtor, ctx.typeDB) : superCtor;
          nextState = replaceHeapCell(nextState, cid, D.cellPatchMaps(cCell, { fields: { super_: written } }), w);
        }
      }
      if (!ctorProto || !superProto) {
        return { state: nextState, value: D.concrete(undefined, undefined, loc) };
      }
      const finishInherits = (res) => {
        if (!res) return { state: nextState, value: D.concrete(undefined, undefined, loc) };
        if (res.threw) return res;
        return { state: res.state, value: D.concrete(undefined, undefined, loc) };
      };
      const rProto = _objProto.handle(ctx, nextState, instr, [ctorProto, superProto], loc, weak, 'setPrototypeOf');
      if (rProto && typeof rProto.then === 'function') return rProto.then(finishInherits);
      return finishInherits(rProto);
    }
    if (tvBuiltin === 'Object') {
      const r1 = _objKeys.handle(ctx, state, instr, effectiveArgs, loc, m);
      if (r1 && typeof r1.then === 'function') {
        return r1.then((res1) => {
          if (res1 !== null) return res1;
          const r2 = _objProto.handle(ctx, state, instr, effectiveArgs, loc, weak, m);
          if (r2 && typeof r2.then === 'function') {
            return r2.then((res2) => res2 !== null ? res2 : _objReflect.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin));
          }
          if (r2 !== null) return r2;
          return _objReflect.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin);
        });
      }
      if (r1 !== null) return r1;
      const r2 = _objProto.handle(ctx, state, instr, effectiveArgs, loc, weak, m);
      if (r2 && typeof r2.then === 'function') {
        return r2.then((res2) => res2 !== null ? res2 : _objReflect.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin));
      }
      if (r2 !== null) return r2;
    }
    return _objReflect.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin);
  }

  function isNodeEventEmitterMethod(ctx, state, tv, callee) {
    const db = ctx && ctx.typeDB;
    if (!db || !db.types || !db.types.NodeEventEmitter) return false;
    const isEmitterType = (tn) => {
      let cur = tn;
      const visited = new Set();
      while (typeof cur === 'string' && cur && !visited.has(cur)) {
        if (cur === 'NodeEventEmitter') return true;
        visited.add(cur);
        const td = db.types[cur];
        cur = td ? td.extends : null;
      }
      return false;
    };
    if (callee && callee.kind === D.V.BOUND_METHOD && callee.ownerType &&
        isEmitterType(callee.ownerType)) {
      return true;
    }
    if (tv && tv.typeName && isEmitterType(tv.typeName)) {
      return true;
    }
    if (tv && tv.kind === D.V.OBJECT && tv.objId && state && state.heap) {
      const seen = new Set();
      const stack = [tv.objId];
      while (stack.length > 0) {
        const curId = stack.pop();
        if (!curId || seen.has(curId)) continue;
        seen.add(curId);
        if (curId.startsWith('builtin:') && curId.endsWith('.prototype') &&
            isEmitterType(curId.slice('builtin:'.length, -'.prototype'.length))) {
          return true;
        }
        const c = D.overlayGetStruct(state.heap, curId);
        if (!c) continue;
        if (c.builtinBase && isEmitterType(c.builtinBase)) return true;
        if (c.typeName && isEmitterType(c.typeName)) return true;
        const po = D.cellMeta(c, 'protoOpaque');
        if (po) {
          for (const pv of D.disjunctVariants(po)) {
            if (pv && pv.typeName && isEmitterType(pv.typeName)) return true;
          }
        }
        const protos = D.cellProtos(c);
        for (let i = 0; i < protos.length; i++) {
          if (typeof protos[i] === 'string' && !seen.has(protos[i])) stack.push(protos[i]);
        }
      }
    }
    return false;
  }

  function runVariantHandler(idx, ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin, callee) {
    switch (idx) {
      case 0:
        if (m === 'call' || m === 'apply' || m === 'bind' || PROMISE_METHODS.has(m)) {
          return _core.handleFunctionAndPromise(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 1:
        return handleArrayInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m, callee);
      case 2:
        if (tvBuiltin === 'Object' || tvBuiltin === 'Reflect' ||
            (tvBuiltin === 'util' && m === 'inherits') ||
            (tvBuiltin === 'Proxy' && m === 'revocable') || OBJECT_REFLECT_METHODS.has(m)) {
          return handleObjectReflectAndProto(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin);
        }
        return null;
      case 3:
        if (m === DEFAULT_ITERATOR_METHOD || m === 'values' || m === 'keys' || m === 'entries') {
          return _collections.handleDefaultIterators(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 4:
        if ((tvBuiltin === 'Iterator' && m === 'from') || (tvBuiltin === 'Map' && m === 'groupBy')) {
          return _collections.handleGroupBy(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 5:
        if (m === 'dispatchEvent' ||
            (m === 'emit' && isNodeEventEmitterMethod(ctx, state, tv, callee)) ||
            (m === 'postMessage' && tv.kind === D.V.OBJECT && tv.objId)) {
          return _web.handleMessaging(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 6:
        if (tv.kind === D.V.OBJECT && tv.objId) {
          const cCell = D.overlayGetStruct(state.heap, tv.objId);
          if (isMapCell(tv, cCell) || isSetCell(tv, cCell) || isWeakSetCell(tv, cCell) || isGeneratorCell(tv, cCell)) {
            return _collections.handleInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
          }
        }
        return null;
      case 7:
        if (m === 'forEach' || (tv.typeName && WEB_INSTANCE_TYPES.has(tv.typeName))) {
          return _web.handleInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        if (tv.kind === D.V.OBJECT && tv.objId) {
          const wCell = D.overlayGetStruct(state.heap, tv.objId);
          if (wCell && WEB_INSTANCE_KINDS.has(wCell.kind)) {
            return _web.handleInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
          }
        }
        return null;
      case 8:
        if ((tvBuiltin !== null && tvBuiltin !== 'Array' && tvBuiltin !== 'ArrayBuffer' && tvBuiltin !== 'Buffer') ||
            tv.typeName === 'GlobalRegExp' || tv.typeName === 'GlobalMath' || tv.typeName === 'GlobalNumber') {
          return _core.handleStatics(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 9:
        if (tvBuiltin !== null || (tv.kind === D.V.OPAQUE && tv.typeName === 'NodeProcess' && m === 'binding')) {
          return _arrayStatics.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 10:
        if (tv.typeName === 'TrustedTypePolicyFactory' || tv.globalName === 'trustedTypes' ||
            tv.typeName === 'GlobalURLCtor' || tv.globalName === 'URL' ||
            tv.typeName === 'GlobalAbortSignalCtor' || tv.globalName === 'AbortSignal' ||
            ((tv.typeName === 'GlobalResponseCtor' || tv.typeName === 'Response') && m === 'json')) {
          return _web.handleStatics(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 11:
        return _core.handlePrimitives(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
      case 12:
        if (STRING_REGEXP_METHODS.has(m)) {
          return _stringRegexp.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      case 13:
        if ((tv.kind === D.V.OPAQUE || tv.kind === D.V.TOP) && OPAQUE_ARRAY_METHODS.has(m)) {
          return _arrayIter.handleOpaque(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
        }
        return null;
      default:
        return null;
    }
  }

  async function resumeBuiltinHandlers(startIdx, firstPromise, ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin, callee) {
    const firstRes = await firstPromise;
    if (firstRes) return firstRes;
    for (let i = startIdx + 1; i < 14; i++) {
      const raw = runVariantHandler(i, ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin, callee);
      if (!raw) continue;
      const res = typeof raw.then === 'function' ? await raw : raw;
      if (res) return res;
    }
    return null;
  }

  function applyBuiltinOnVariant(ctx, state, instr, tv, effectiveArgs, loc, weak, callee) {
    const m = instr.methodName;
    if (!m || !tv || tv.kind === D.V.BOTTOM) return null;
    const tvBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    for (let i = 0; i < 14; i++) {
      const raw = runVariantHandler(i, ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin, callee);
      if (!raw) continue;
      if (typeof raw.then === 'function') {
        return resumeBuiltinHandlers(i, raw, ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin, callee);
      }
      return raw;
    }
    return null;
  }

  const applyBuiltinGlobalCall = _core.applyBuiltinGlobalCall;

  function collectReachableLabelsForVia(val, heap, outSet) {
    if (!val || val.kind === D.V.BOTTOM) return;
    const queue = [];
    const visited = new Set();
    const enqueueVal = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      if (v.labels && v.labels.size > 0) {
        for (const l of v.labels) outSet.add(l);
      }
      if (!heap) return;
      const vars = D.disjunctVariants(v);
      for (let i = 0; i < vars.length; i++) {
        const vv = vars[i];
        if (vv && vv.kind === D.V.OBJECT && vv.objId && !visited.has(vv.objId)) {
          visited.add(vv.objId);
          queue.push(vv.objId);
        }
      }
    };
    enqueueVal(val);
    let qi = 0;
    while (qi < queue.length) {
      const cell = D.overlayGet(heap, queue[qi++]);
      if (!cell) continue;
      if (cell.fields) {
        for (const fk in cell.fields) enqueueVal(cell.fields[fk]);
      }
      const anyE = D.cellMeta(cell, 'any');
      if (anyE) enqueueVal(anyE);
      const cw = D.cellMeta(cell, 'computedWrite');
      if (cw) enqueueVal(cw);
      const os = D.cellMeta(cell, 'opaqueSource');
      if (os) enqueueVal(os);
    }
  }

  function propagateBuiltinVia(ctx, res, thisValue, effectiveArgs, state) {
    if (!ctx || !ctx.tamper.protoWrites || !res || res.threw || !res.value) return res;
    const directOutLabels = (res.value.labels && res.value.labels.size > 0) ? res.value.labels : null;
    const outHeap = (res.state && res.state.heap) || (state && state.heap) || null;
    let targetLabels = directOutLabels;
    if (!targetLabels) {
      const resVars = D.disjunctVariants(res.value);
      let hasObjOut = false;
      for (let i = 0; i < resVars.length; i++) {
        if (resVars[i] && resVars[i].kind === D.V.OBJECT && resVars[i].objId) { hasObjOut = true; break; }
      }
      if (!hasObjOut || !outHeap) return res;
      const reachLabels = new Set();
      collectReachableLabelsForVia(res.value, outHeap, reachLabels);
      if (reachLabels.size === 0) return res;
      targetLabels = reachLabels;
    }
    const outVia = [];
    const seen = new Set();
    const pushSteps = (steps) => {
      if (!steps || steps.length === 0) return;
      for (let i = 0; i < steps.length; i++) {
        const st = steps[i];
        const k = D.viaStepKey(st);
        if (!seen.has(k)) { seen.add(k); outVia.push(st); }
      }
    };
    const labelsOverlap = (lbls) => {
      if (!lbls || lbls.size === 0) return false;
      for (const l of lbls) { if (targetLabels.has(l)) return true; }
      return false;
    };
    const collectFromVal = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      const vars = D.disjunctVariants(v);
      const heap = state && state.heap;
      const queue = [];
      const visited = new Set();
      const visitVal = (val, ancVia) => {
        if (!val || val.kind === D.V.BOTTOM) return;
        const vvs = D.disjunctVariants(val);
        for (let vi = 0; vi < vvs.length; vi++) {
          const vv = vvs[vi];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          const ownVia = (vv._via && vv._via.length > 0) ? vv._via : null;
          const effVia = ownVia ? (ancVia ? D.mergeVia(ancVia, ownVia) : ownVia) : ancVia;
          if (effVia && labelsOverlap(vv.labels)) {
            pushSteps(effVia);
          }
          if (heap && vv.kind === D.V.OBJECT && vv.objId && !visited.has(vv.objId)) {
            visited.add(vv.objId);
            queue.push({ objId: vv.objId, via: effVia });
          }
        }
      };
      for (let vi = 0; vi < vars.length; vi++) visitVal(vars[vi], null);
      let qi = 0;
      while (qi < queue.length) {
        const item = queue[qi++];
        const cell = D.overlayGet(heap, item.objId);
        if (!cell) continue;
        if (cell.fields) {
          for (const fk in cell.fields) visitVal(cell.fields[fk], item.via);
        }
        const anyE = D.cellMeta(cell, 'any');
        if (anyE) visitVal(anyE, item.via);
        const cw = D.cellMeta(cell, 'computedWrite');
        if (cw) visitVal(cw, item.via);
        const os = D.cellMeta(cell, 'opaqueSource');
        if (os) visitVal(os, item.via);
      }
    };
    collectFromVal(thisValue);
    if (Array.isArray(effectiveArgs)) {
      for (let ai = 0; ai < effectiveArgs.length; ai++) collectFromVal(effectiveArgs[ai]);
    }
    if (outVia.length === 0) return res;
    const nextVal = D.attachViaIfFlowCarrier(res.value, outVia);
    if (nextVal === res.value) return res;
    return Object.assign({}, res, { value: nextVal });
  }

  function applyBuiltinMethodCall(ctx, state, instr, thisValue, effectiveArgs, loc, callee) {
    const globalRaw = applyBuiltinGlobalCall(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
    if (globalRaw) {
      if (typeof globalRaw.then === 'function') {
        return finishBuiltinAfterGlobal(globalRaw, ctx, state, instr, thisValue, effectiveArgs, loc, callee);
      }
      return propagateBuiltinVia(ctx, globalRaw, thisValue, effectiveArgs, state, loc);
    }
    return applyBuiltinMethodCallBody(ctx, state, instr, thisValue, effectiveArgs, loc, callee);
  }

  async function finishBuiltinAfterGlobal(globalPromise, ctx, state, instr, thisValue, effectiveArgs, loc, callee) {
    const globalRes = await globalPromise;
    if (globalRes) return propagateBuiltinVia(ctx, globalRes, thisValue, effectiveArgs, state, loc);
    const bodyRes = applyBuiltinMethodCallBody(ctx, state, instr, thisValue, effectiveArgs, loc, callee);
    return (bodyRes && typeof bodyRes.then === 'function') ? await bodyRes : bodyRes;
  }

  function applyBuiltinMethodCallBody(ctx, state, instr, thisValue, effectiveArgs, loc, callee) {
    if (!instr.methodName || !thisValue) return null;
    // User-assigned closure property overrides builtin prototype methods,
    // including when joined with a builtin method in a Disjunct callee.
    if (callee && (callee.kind === D.V.CLOSURE ||
        (callee.kind === D.V.DISJUNCT && callee.variants.some(v => v && (v.kind === D.V.CLOSURE || v.boundCall))))) {
      return null;
    }
    const isDirectMemberCall = !!(callee && callee.kind !== D.V.BOUND_METHOD && instr.thisArg);
    const isFunctionProtoInvoke = !!(callee && callee.kind === D.V.BOUND_METHOD &&
      callee.ownerType === 'Function' &&
      (callee.methodName === 'call' || callee.methodName === 'apply' || callee.methodName === 'bind'));
    if (isDirectMemberCall && isDefinitelyNotCallable(ctx, state, instr, callee, thisValue)) {
      return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    }
    const variants = D.disjunctVariants(thisValue);
    if (variants.length === 1) {
      if (isFunctionProtoInvoke && isDefinitelyNotCallable(ctx, state, { methodName: null }, variants[0], null)) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const singleRaw = applyBuiltinOnVariant(ctx, state, instr, variants[0], effectiveArgs, loc, false, callee);
      if (singleRaw) {
        if (typeof singleRaw.then === 'function') {
          return finishSingleVariantBuiltin(singleRaw, ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke);
        }
        return propagateBuiltinVia(ctx, singleRaw, thisValue, effectiveArgs, state, loc);
      }
      return finishSingleVariantFallback(ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke);
    }
    return applyBuiltinMultiVariantAsync(ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke);
  }

  async function finishSingleVariantBuiltin(singlePromise, ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke) {
    const singleRes = await singlePromise;
    if (singleRes) return propagateBuiltinVia(ctx, singleRes, thisValue, effectiveArgs, state, loc);
    const fb = finishSingleVariantFallback(ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke);
    return (fb && typeof fb.then === 'function') ? await fb : fb;
  }

  function applyGenericArrayPushUnshift(ctx, state, tv, tvCell, methodName, effectiveArgs, loc, weak) {
    const kArgs = effectiveArgs.length;
    const stPush = getSpreadTail ? getSpreadTail(effectiveArgs) : null;
    const isPlainWritable = !tvCell.frozen && !tvCell.sealed && !tvCell.nonExtensible &&
      !tvCell.getters && !tvCell.setters && !D.cellMeta(tvCell, 'hasAccessor') &&
      !(tvCell.nonWritable && tvCell.nonWritable.size > 0);
    let exactLen = null;
    let protoClean = false;
    let oldLo = 0;
    let oldHi = Infinity;
    if (isPlainWritable && (methodName === 'push' || methodName === 'unshift')) {
      protoClean = !tvCell.protoUnknown;
      if (protoClean) {
        const seenP = new Set([tv.objId]);
        const pQueue = D.cellProtos(tvCell).slice();
        if (!tvCell.nullProto && pQueue.length === 0) pQueue.push('builtin:Object.prototype');
        for (let qi = 0; qi < pQueue.length; qi++) {
          const pid = pQueue[qi];
          if (pid === null || seenP.has(pid)) continue;
          seenP.add(pid);
          if (pid === 'builtin:Function.prototype' || pid === 'builtin:String.prototype' ||
              pid === 'builtin:Array.prototype') {
            if (!(tvCell.fields && hasOwn(tvCell.fields, 'length'))) { protoClean = false; break; }
          }
          const pc = D.overlayGet(state.heap, pid);
          if (!pc) {
            if (typeof pid === 'string' && pid.startsWith('builtin:')) continue;
            protoClean = false;
            break;
          }
          if (pc.kind === 'Proxy' || pc.protoUnknown || pc.getters || pc.setters ||
              D.cellMeta(pc, 'hasAccessor') || (pc.nonWritable && pc.nonWritable.size > 0)) {
            protoClean = false;
            break;
          }
          const nextPs = D.cellProtos(pc);
          if (nextPs.length > 0) {
            for (let npi = 0; npi < nextPs.length; npi++) pQueue.push(nextPs[npi]);
          } else if (!pc.nullProto && pid !== 'builtin:Object.prototype') {
            pQueue.push('builtin:Object.prototype');
          }
        }
      }
      if (protoClean) {
        const lenVal = propLookupForVariant(ctx, state, tv, { propName: 'length' }, loc);
        if (lenVal && lenVal.kind === D.V.CONCRETE) {
          const lv = lenVal.value;
          if (lv === undefined || lv === null || lv === false || lv === '') {
            exactLen = 0;
          } else if (lv === true) {
            exactLen = 1;
          } else if (typeof lv === 'number' || typeof lv === 'string') {
            const n = Number(lv);
            exactLen = (Number.isNaN(n) || n <= 0)
              ? 0
              : (n === Infinity ? 9007199254740991 : Math.min(Math.trunc(n), 9007199254740991));
          }
          if (exactLen !== null) {
            oldLo = exactLen;
            oldHi = exactLen;
          }
        } else if (lenVal && lenVal.kind === D.V.INTERVAL) {
          oldLo = (typeof lenVal.lo === 'number' && Number.isFinite(lenVal.lo) && lenVal.lo > 0)
            ? Math.min(Math.trunc(lenVal.lo), 9007199254740991) : 0;
          oldHi = (typeof lenVal.hi === 'number' && lenVal.hi >= 0)
            ? (lenVal.hi === Infinity ? Infinity : Math.min(Math.trunc(lenVal.hi), 9007199254740991))
            : Infinity;
        } else if (lenVal && lenVal.kind === D.V.ONE_OF && Array.isArray(lenVal.values) && lenVal.values.length > 0) {
          let lo = Infinity;
          let hi = 0;
          let allNum = true;
          for (let vi = 0; vi < lenVal.values.length; vi++) {
            const lv = lenVal.values[vi];
            if (typeof lv !== 'number' || Number.isNaN(lv)) { allNum = false; break; }
            const clamped = lv <= 0 ? 0 : Math.min(Math.trunc(lv), 9007199254740991);
            if (clamped < lo) lo = clamped;
            if (clamped > hi) hi = clamped;
          }
          if (allNum && lo <= hi) { oldLo = lo; oldHi = hi; }
        }
      }
    }
    const maxExactPush = stPush ? stPush.exactMaxLen : kArgs;
    const minExactPush = stPush ? stPush.minLen : kArgs;
    if (exactLen !== null && maxExactPush != null && exactLen + maxExactPush <= 9007199254740991 &&
        (methodName === 'push' || (methodName === 'unshift' && exactLen === 0))) {
      const oldFields = tvCell.fields || Object.create(null);
      const isWeakWrite = !!(weak || tvCell.isSummary);
      const fieldsPatch = Object.create(null);
      let nextMa = tvCell.maybeAbsentFields ? new Set(tvCell.maybeAbsentFields) : null;
      let nextAo = tvCell.absentOwn ? new Set(tvCell.absentOwn) : null;
      let maChanged = false;
      let aoChanged = false;
      const writeSlot = (k, v, maybeAbsentSlot) => {
        const hadPrev = hasOwn(oldFields, k);
        fieldsPatch[k] = (isWeakWrite && hadPrev) ? D.join(oldFields[k], v, ctx.typeDB) : v;
        if (!isWeakWrite && !maybeAbsentSlot) {
          if (nextMa && nextMa.delete(k)) maChanged = true;
          if (nextAo && nextAo.delete(k)) aoChanged = true;
        } else if (!hadPrev || maybeAbsentSlot) {
          if (!nextMa) nextMa = new Set();
          if (!nextMa.has(k)) { nextMa.add(k); maChanged = true; }
          if (nextAo && nextAo.delete(k)) aoChanged = true;
        }
      };
      for (let i = 0; i < maxExactPush && i < kArgs; i++) {
        writeSlot(String(exactLen + i), effectiveArgs[i], i >= minExactPush);
      }
      const retLen = minExactPush < maxExactPush
        ? D.interval(exactLen + minExactPush, exactLen + maxExactPush, loc, undefined, true)
        : D.concrete(exactLen + maxExactPush, 'number', loc);
      writeSlot('length', retLen, false);
      const canStampDense = !isWeakWrite && !D.cellMeta(tvCell, 'hasHoles') &&
        (exactLen === 0 || tvCell.denseUpToLength === true);
      let extraProps = null;
      if (maChanged || aoChanged || (canStampDense && !tvCell.denseUpToLength)) {
        extraProps = {};
        if (maChanged) extraProps.maybeAbsentFields = nextMa && nextMa.size > 0 ? D.freezeSet(nextMa) : undefined;
        if (aoChanged) extraProps.absentOwn = nextAo && nextAo.size > 0 ? D.freezeSet(nextAo) : undefined;
        if (canStampDense) extraProps.denseUpToLength = true;
      }
      const updatedCell = D.cellPatchMaps(tvCell, { fields: fieldsPatch }, extraProps);
      return {
        state: replaceHeapCell(state, tv.objId, updatedCell, false),
        value: retLen,
        cellMayThrow: false,
      };
    }
    const minK = stPush ? stPush.minLen : kArgs;
    const maxK = stPush ? (stPush.exactMaxLen != null ? stPush.exactMaxLen : Infinity) : kArgs;
    const retLen = D.interval(oldLo + minK, oldHi + maxK, loc, undefined, true);
    let nextStateObj = state;
    if (!tvCell.frozen) {
      const isWeakWrite = !!(weak || tvCell.isSummary);
      const nf = Object.assign(Object.create(null), tvCell.fields);
      const lenWritable = !tvCell.nonWritable && !(tvCell.nonWritableFields && tvCell.nonWritableFields.has('length'));
      if (lenWritable) {
        nf.length = (!isWeakWrite && isPlainWritable && protoClean)
          ? retLen
          : (nf.length ? D.join(nf.length, retLen, ctx.typeDB) : retLen);
      }
      const nextMeta = tvCell.meta ? Object.assign(Object.create(null), tvCell.meta) : Object.create(null);
      let argAcc = null;
      for (let i = 0; i < kArgs; i++) {
        const av = effectiveArgs[i];
        if (av && av.kind !== D.V.BOTTOM) argAcc = argAcc ? D.join(argAcc, av, ctx.typeDB) : av;
      }
      if (stPush && stPush.exactMaxLen == null && stPush.tail && stPush.tail.kind !== D.V.BOTTOM) {
        argAcc = argAcc ? D.join(argAcc, stPush.tail, ctx.typeDB) : stPush.tail;
      }
      if (argAcc && argAcc.kind !== D.V.BOTTOM) {
        // ECMA-262 §23.1.3.23 / §23.1.3.32: `push` / `unshift` only write
        // canonical non-negative integer index properties (`0 .. length - 1`),
        // never arbitrary string keys — keep `computedWriteKey` bounded to
        // non-negative integers instead of setting `meta.any`.
        const maxWritten = oldHi + maxK - 1;
        for (const fk in nf) {
          if (fk === 'length') continue;
          if (/^(?:0|[1-9]\d*)$/.test(fk)) {
            const idx = Number(fk);
            if ((methodName === 'unshift' || (idx >= oldLo && idx <= maxWritten)) && idx < 0xffffffff) {
              nf[fk] = D.join(nf[fk], argAcc, ctx.typeDB);
            }
          }
        }
        const hadUnboundedCw = !!(tvCell.meta && tvCell.meta.computedWrite && !tvCell.meta.computedWriteKey);
        nextMeta.computedWrite = nextMeta.computedWrite ? D.join(nextMeta.computedWrite, argAcc, ctx.typeDB) : argAcc;
        if (!hadUnboundedCw) {
          const idxKey = D.interval(0, Infinity, loc, undefined, true);
          nextMeta.computedWriteKey = nextMeta.computedWriteKey
            ? D.join(nextMeta.computedWriteKey, idxKey, ctx.typeDB)
            : idxKey;
        }
        delete nextMeta.cwCallableTracked;
        delete nextMeta.cwCallableKey;
        delete nextMeta.cwCopiedFrom;
      }
      const nextPatch = {
        fields: Object.freeze(nf),
        meta: Object.freeze(nextMeta),
      };
      if (!isWeakWrite && lenWritable && isPlainWritable && protoClean) {
        if (tvCell.maybeAbsentFields && tvCell.maybeAbsentFields.has('length')) {
          const nextMa = new Set(tvCell.maybeAbsentFields);
          nextMa.delete('length');
          nextPatch.maybeAbsentFields = nextMa.size > 0 ? D.freezeSet(nextMa) : undefined;
        }
        if (tvCell.absentOwn && tvCell.absentOwn.has('length')) {
          const nextAo = new Set(tvCell.absentOwn);
          nextAo.delete('length');
          nextPatch.absentOwn = nextAo.size > 0 ? D.freezeSet(nextAo) : undefined;
        }
        if (methodName === 'push' && !D.cellMeta(tvCell, 'hasHoles') &&
            (exactLen === 0 || tvCell.denseUpToLength === true)) {
          nextPatch.denseUpToLength = true;
        }
      }
      const updatedCell = Object.freeze(Object.assign({}, tvCell, nextPatch));
      nextStateObj = replaceHeapCell(state, tv.objId, updatedCell, !!weak);
    }
    const cellMayThrow = !!(tvCell.frozen || tvCell.sealed || tvCell.nonExtensible || tvCell.nonWritable);
    return { state: nextStateObj, value: retLen, cellMayThrow };
  }

  function applyGenericArraySlice(ctx, state, instr, tv, tvCell, effectiveArgs, loc, weak) {
    // ECMA-262 §23.1.3.26 (`Array.prototype.slice`) + §10.4.2.3 (`ArraySpeciesCreate`):
    // `slice` is intentionally generic over array-like Objects (`Arguments`,
    // custom array-like instances `{ 0: x, length: 1 }`). Because `IsArray(O)`
    // is false for non-Array cells, `ArraySpeciesCreate` always allocates a
    // plain `%Array%` without consulting `O.constructor` or `Symbol.species`.
    if (tvCell.getters || D.cellMeta(tvCell, 'hasAccessor') || tvCell.protoUnknown) {
      return null;
    }
    const isCanonIdxStr = (s) => typeof s === 'string' && /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295;
    const keyMayMatchCanonIdx = (kVal) => {
      if (!kVal || kVal.kind === D.V.BOTTOM) return false;
      const kvs = D.disjunctVariants(kVal);
      for (let ki = 0; ki < kvs.length; ki++) {
        const kv = kvs[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.CONCRETE) {
          if (typeof kv.value === 'symbol') continue;
          if (isCanonIdxStr(String(kv.value))) return true;
          continue;
        }
        if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
          for (let oi = 0; oi < kv.values.length; oi++) {
            const ov = kv.values[oi];
            if (typeof ov === 'symbol') continue;
            if (isCanonIdxStr(String(ov))) return true;
          }
          continue;
        }
        if (kv.kind === D.V.STR_PATTERN || (kv.kind === D.V.OPAQUE && kv.strPattern)) {
          const pat = kv.kind === D.V.STR_PATTERN ? (kv.pattern || kv) : kv.strPattern;
          const pfx = typeof pat.prefix === 'string' ? pat.prefix : '';
          const sfx = typeof pat.suffix === 'string' ? pat.suffix : '';
          if (pfx.length > 0 && !/^\d+$/.test(pfx)) continue;
          if (sfx.length > 0 && !/^\d+$/.test(sfx)) continue;
          return true;
        }
        if (kv.kind === D.V.INTERVAL) {
          if (typeof kv.hi === 'number' && kv.hi < 0) continue;
          return true;
        }
        if (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') continue;
        return true;
      }
      return false;
    };
    const seenP = new Set([tv.objId]);
    const pQueue = D.cellProtos(tvCell).slice();
    if (!tvCell.nullProto && pQueue.length === 0) pQueue.push('builtin:Object.prototype');
    let protoHasNumKeys = false;
    let protoElems = null;
    const addProtoElem = (fv) => {
      if (!fv || fv.kind === D.V.BOTTOM) return;
      protoHasNumKeys = true;
      if (!protoElems) protoElems = [];
      protoElems.push(fv);
    };
    for (let qi = 0; qi < pQueue.length; qi++) {
      const pid = pQueue[qi];
      if (pid === null || seenP.has(pid)) continue;
      seenP.add(pid);
      const pc = D.overlayGet(state.heap, pid);
      if (!pc) {
        if (typeof pid === 'string' && pid.startsWith('builtin:')) continue;
        return null;
      }
      if (pc.kind === 'Proxy' || pc.protoUnknown || pc.getters || D.cellMeta(pc, 'hasAccessor')) {
        return null;
      }
      const pcAny = D.cellMeta(pc, 'any');
      if (pcAny && pcAny.kind !== D.V.BOTTOM) addProtoElem(pcAny);
      const pcCw = D.cellMeta(pc, 'computedWrite');
      if (pcCw && pcCw.kind !== D.V.BOTTOM) {
        const pcCwKey = D.cellMeta(pc, 'computedWriteKey');
        if (!pcCwKey || keyMayMatchCanonIdx(pcCwKey)) addProtoElem(pcCw);
      }
      const pcOs = D.cellMeta(pc, 'opaqueSource');
      if (pcOs && pcOs.kind !== D.V.BOTTOM) addProtoElem(pcOs);
      if (D.cellMeta(pc, 'widened') && !(pcAny && pcAny.kind !== D.V.BOTTOM) && !(pcCw && pcCw.kind !== D.V.BOTTOM)) {
        addProtoElem(D.opaque([], null, loc));
      }
      if (pc.fields) {
        for (const fk in pc.fields) {
          if (isCanonIdxStr(fk)) {
            addProtoElem(pc.fields[fk]);
          }
        }
      }
      const nextPs = D.cellProtos(pc);
      if (nextPs.length > 0) {
        for (let npi = 0; npi < nextPs.length; npi++) pQueue.push(nextPs[npi]);
      } else if (!pc.nullProto && pid !== 'builtin:Object.prototype') {
        pQueue.push('builtin:Object.prototype');
      }
    }
    const lenVal = propLookupForVariant(ctx, state, tv, { propName: 'length' }, loc);
    let exactLen = null;
    let oneOfLens = null;
    let maxLen = null;
    let lenMayThrow = false;
    const toLenClamp = (lv) => {
      if (lv === undefined || lv === null || lv === false || lv === '') return 0;
      if (lv === true) return 1;
      if (typeof lv === 'number' || typeof lv === 'string') {
        const n = Number(lv);
        if (Number.isNaN(n) || n <= 0) return 0;
        return n === Infinity ? 9007199254740991 : Math.min(Math.trunc(n), 9007199254740991);
      }
      return null;
    };
    if (lenVal && lenVal.kind === D.V.CONCRETE) {
      const cl = toLenClamp(lenVal.value);
      if (cl !== null) {
        exactLen = cl;
        maxLen = cl;
      } else {
        lenMayThrow = true;
      }
    } else if (lenVal && lenVal.kind === D.V.ONE_OF && Array.isArray(lenVal.values) && lenVal.values.length > 0) {
      const clamped = [];
      let allOk = true;
      let hi = 0;
      for (let li = 0; li < lenVal.values.length; li++) {
        const cl = toLenClamp(lenVal.values[li]);
        if (cl === null) { allOk = false; break; }
        clamped.push(cl);
        if (cl > hi) hi = cl;
      }
      if (allOk) {
        oneOfLens = clamped;
        maxLen = hi;
      } else {
        lenMayThrow = true;
      }
    } else if (lenVal && lenVal.kind === D.V.INTERVAL) {
      if (typeof lenVal.hi === 'number' && Number.isFinite(lenVal.hi)) {
        maxLen = lenVal.hi <= 0 ? 0 : Math.min(Math.trunc(lenVal.hi), 9007199254740991);
      }
    } else if (lenVal && lenVal.kind === D.V.OPAQUE) {
      const tn = !(lenVal.typeNames && lenVal.typeNames.size > 1) ? lenVal.typeName : null;
      if (tn !== 'Number' && tn !== 'String' && tn !== 'Boolean' && tn !== 'undefined' && tn !== 'null') {
        lenMayThrow = true;
      }
    } else if (lenVal && lenVal.kind !== D.V.STR_PATTERN) {
      lenMayThrow = true;
    }

    const sArg = effectiveArgs[0];
    const eArg = effectiveArgs[1];
    const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
    const eOk = !eArg || (eArg.kind === D.V.CONCRETE && (eArg.value === undefined || typeof eArg.value === 'number'));
    const cellMayThrow = lenMayThrow || !sOk || !eOk;

    const fields = tvCell.fields || Object.create(null);
    const mAny = D.cellMeta(tvCell, 'any');
    const mCw = D.cellMeta(tvCell, 'computedWrite');
    const mOs = D.cellMeta(tvCell, 'opaqueSource');
    const mWid = D.cellMeta(tvCell, 'widened');
    const hasDynMeta = !!(
      (mAny && mAny.kind !== D.V.BOTTOM) ||
      (mCw && mCw.kind !== D.V.BOTTOM) ||
      (mOs && mOs.kind !== D.V.BOTTOM) ||
      mWid
    );
    const srcBaseM = (!weak && tv.objId && !(ctx && ctx.step && ctx.step.inLoopBlock))
      ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
    const sliceTag = srcBaseM ? ('as_' + srcBaseM[1]) : 'as';

    if (exactLen !== null && sOk && eOk && !hasDynMeta) {
      const s = (!sArg || sArg.value === undefined) ? 0 : _arrayHelpers.normRelIndex(sArg.value, exactLen);
      const e = (!eArg || eArg.value === undefined) ? exactLen : _arrayHelpers.normRelIndex(eArg.value, exactLen);
      const count = Math.max(0, e - s);
      if (count <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
        const outElems = [];
        const outMA = new Set();
        for (let i = s; i < e; i++) {
          const sk = String(i);
          if (hasOwn(fields, sk)) {
            const isMa = !!(tvCell.maybeAbsentFields && tvCell.maybeAbsentFields.has(sk));
            if (isMa && protoHasNumKeys) {
              const pv = propLookupForVariant(ctx, state, tv, { propName: sk }, loc);
              outElems.push(pv && pv.kind !== D.V.BOTTOM ? D.join(fields[sk], pv, ctx.typeDB) : fields[sk]);
              outMA.add(String(i - s));
            } else {
              outElems.push(fields[sk]);
              if (isMa) outMA.add(String(i - s));
            }
          } else if (protoHasNumKeys) {
            const pv = propLookupForVariant(ctx, state, tv, { propName: sk }, loc);
            outElems.push(pv && pv.kind !== D.V.BOTTOM ? pv : undefined);
            outMA.add(String(i - s));
          } else {
            outElems.push(undefined);
          }
        }
        const res = allocArrayFromValues(
          ctx, state, instr, sliceTag, outElems, outElems.length, loc,
          outMA.size > 0 ? { maybeAbsentFields: outMA } : undefined
        );
        return { state: res.state, value: res.ref, cellMayThrow };
      }
      BOUNDS.bounded(ctx, REASONS.LOOP_WIDENING, 'MAX_EXACT_LOOP_ITERATIONS',
        'Array.prototype.slice on array-like object exceeded exact unroll length', loc);
    }

    if (oneOfLens && sOk && (!eArg || (eArg.kind === D.V.CONCRETE && eArg.value === undefined)) &&
        !hasDynMeta && !protoHasNumKeys) {
      const sRaw = (!sArg || sArg.value === undefined) ? 0 : _arrayHelpers.toIntOrZero(sArg.value);
      if (sRaw >= 0 && maxLen <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
        let minL = Infinity;
        for (let li = 0; li < oneOfLens.length; li++) if (oneOfLens[li] < minL) minL = oneOfLens[li];
        const outElems = [];
        const outMA = new Set();
        for (let i = sRaw; i < maxLen; i++) {
          const sk = String(i);
          const di = i - sRaw;
          if (hasOwn(fields, sk)) {
            outElems.push(fields[sk]);
            if ((tvCell.maybeAbsentFields && tvCell.maybeAbsentFields.has(sk)) || i >= minL) {
              outMA.add(String(di));
            }
          } else {
            outElems.push(undefined);
          }
        }
        const outLenSet = new Set();
        for (let li = 0; li < oneOfLens.length; li++) outLenSet.add(Math.max(0, oneOfLens[li] - sRaw));
        const outLens = Array.from(outLenSet);
        const lengthVal = outLens.length === 1
          ? D.concrete(outLens[0], 'number', loc)
          : D.oneOf(outLens, 'number', loc);
        const res = allocArrayFromValues(
          ctx, state, instr, sliceTag, outElems, null, loc,
          { lengthVal, maybeAbsentFields: outMA.size > 0 ? outMA : null }
        );
        return { state: res.state, value: res.ref, cellMayThrow };
      }
    }

    if (maxLen === 0) {
      const res0 = allocArrayFromValues(ctx, state, instr, sliceTag, [], 0, loc);
      return { state: res0.state, value: res0.ref, cellMayThrow };
    }

    const elemVals = [];
    for (const fk in fields) {
      if (/^(?:0|[1-9]\d*)$/.test(fk) && Number(fk) < 4294967295) {
        const fv = fields[fk];
        if (fv && fv.kind !== D.V.BOTTOM) elemVals.push(fv);
      }
    }
    if (mAny && mAny.kind !== D.V.BOTTOM) elemVals.push(mAny);
    if (mCw && mCw.kind !== D.V.BOTTOM) elemVals.push(mCw);
    if (mOs && mOs.kind !== D.V.BOTTOM) elemVals.push(mOs);
    if (mWid && !(mAny && mAny.kind !== D.V.BOTTOM) && !(mCw && mCw.kind !== D.V.BOTTOM)) {
      elemVals.push(D.opaque([], null, loc));
    }
    if (protoElems) {
      for (let pi = 0; pi < protoElems.length; pi++) elemVals.push(protoElems[pi]);
    }
    const sliceElem = elemVals.length > 0 ? D.joinMany(elemVals, ctx.typeDB) : null;
    const sliceOpts = maxLen !== null
      ? { lengthVal: D.interval(0, maxLen, loc, undefined, true) }
      : undefined;
    const res = allocArrayFromValues(
      ctx, state, instr, sliceTag, sliceElem ? [sliceElem] : [], null, loc, sliceOpts
    );
    return { state: res.state, value: res.ref, cellMayThrow };
  }

  function finishSingleVariantFallback(ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke) {
    const v0 = variants[0];
    if ((instr.methodName === 'push' || instr.methodName === 'unshift' || instr.methodName === 'slice') &&
        v0 && v0.kind === D.V.OBJECT && v0.objId && callee && callee.kind !== D.V.BOTTOM) {
      const tvCell = D.overlayGet(state.heap, v0.objId);
      if (tvCell && !tvCell.isDomCell &&
          (tvCell.kind === 'Object' || tvCell.kind === 'object' || tvCell.kind === 'Arguments')) {
        const cVars = D.disjunctVariants(callee);
        let hasArrayBm = false;
        let hasOtherCallable = false;
        let hasNonCallable = false;
        for (let ci = 0; ci < cVars.length; ci++) {
          const cv = cVars[ci];
          if (!cv || cv.kind === D.V.BOTTOM) continue;
          if (cv.kind === D.V.BOUND_METHOD && cv.ownerType === 'Array' && cv.methodName === instr.methodName) {
            hasArrayBm = true;
          } else if (isDefinitelyNotCallable(ctx, state, { methodName: null }, cv, null)) {
            hasNonCallable = true;
          } else {
            hasOtherCallable = true;
            break;
          }
        }
        if (hasArrayBm && !hasOtherCallable) {
          const gr = instr.methodName === 'slice'
            ? applyGenericArraySlice(ctx, state, instr, v0, tvCell, effectiveArgs, loc, false)
            : applyGenericArrayPushUnshift(ctx, state, v0, tvCell, instr.methodName, effectiveArgs, loc, false);
          if (gr) {
            let nextStateObj = gr.state;
            const mayThrow = hasNonCallable || gr.cellMayThrow;
            if (mayThrow) nextStateObj = D.setMayThrow(nextStateObj, true);
            return propagateBuiltinVia(ctx, { state: nextStateObj, value: gr.value, mayThrow }, thisValue, effectiveArgs, state, loc);
          }
        }
      }
    }
    const canExpandV0 = !!(v0 && v0.kind === D.V.OPAQUE && !v0.domCell && (
      (v0.typeNames && v0.typeNames.size > 1) ||
      ((!v0.typeName || (v0.typeName === 'Object' && !v0.notArray)) && (
        (v0.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated || ctx.opaque.jsonPropCallableWritten))) ||
        ((v0.jsonDecoded || v0.jsonOrProto) && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)))
      ))
    ));
    if (!canExpandV0) return null;
    return applyBuiltinMultiVariantAsync(ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke);
  }

  async function applyBuiltinMultiVariantAsync(ctx, state, instr, thisValue, effectiveArgs, loc, callee, variants, isDirectMemberCall, isFunctionProtoInvoke) {
    state = D.freezeState(state);
    const savedInstrThrew = ctx.step.instrThrew;
    let anyHandled = false;
    let outState = null;
    let throwOutState = null;
    let outVal = null;
    let anyThrew = false;
    let allThrew = true;
    let anyMayThrow = false;
    let thrownAcc = null;
    let baseStateIncluded = false;
    const survivingThis = [];
    const throwingThis = [];
    const joinVariantState = (s) => {
      if (s === state) {
        if (baseStateIncluded) return;
        baseStateIncluded = true;
      }
      outState = outState ? D.joinStates(outState, s, ctx.typeDB) : s;
    };
    const joinThrowState = (s) => {
      throwOutState = throwOutState ? D.joinStates(throwOutState, s, ctx.typeDB) : s;
    };
    let loopVariants = variants;
    ctx.step.instrThrew = false;
    const coalesced = await _arrayIter.coalesceSummaryIterVariants(ctx, state, instr, variants, effectiveArgs, loc, instr.methodName);
    if ((coalesced && coalesced.result && coalesced.result.sliced) || ctx.step.instrSliced) {
      ctx.step.instrThrew = savedInstrThrew;
      ctx.step.instrSliced = true;
      return { state, value: D.bottom(), sliced: true };
    }
    const hasCoalesced = !!coalesced;
    if (coalesced) {
      anyHandled = true;
      const cr = coalesced.result;
      const cDefThrew = !!(cr.threw || ctx.step.instrThrew || D.isDefiniteThrow(cr.state));
      if (cDefThrew) {
        anyThrew = true;
        const cErr = cr.thrownValue || D.pendingThrown(cr.state) || D.opaque([], 'Error', loc);
        thrownAcc = thrownAcc ? D.join(thrownAcc, cErr, ctx.typeDB) : cErr;
        joinThrowState(cr.state);
        if (cr.state !== state) joinVariantState(cr.state);
      } else {
        joinVariantState(cr.state);
        allThrew = false;
        if (cr.mayThrow || D.mayThrow(cr.state)) anyMayThrow = true;
        if (cr.value && cr.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, cr.value, ctx.typeDB) : cr.value;
        }
      }
      loopVariants = coalesced.remaining;
    }
    const expandedVariants = [];
    const jsonTypesClean = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated || ctx.opaque.jsonPropCallableWritten));
    const jsonOrProtoClean = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated));
    for (let li = 0; li < loopVariants.length; li++) {
      const lv = loopVariants[li];
      if (lv && lv.kind === D.V.OPAQUE && !lv.domCell) {
        if (lv.typeNames && lv.typeNames.size > 1) {
          const hasArr = lv.typeNames.has('Array');
          for (const tn of lv.typeNames) {
            const copy = Object.assign({}, lv, { typeName: tn });
            delete copy.typeNames;
            if (tn === 'Object' && hasArr) copy.notArray = true;
            if (tn !== 'Object' && tn !== 'Array') delete copy.objectOrNull;
            expandedVariants.push(Object.freeze(copy));
          }
          continue;
        }
        const expandJson = !!(lv.jsonDecoded && jsonTypesClean);
        const expandJp = !expandJson && !!((lv.jsonDecoded || lv.jsonOrProto) && jsonOrProtoClean);
        if (expandJson || expandJp) {
          if (!lv.typeName) {
            if (!lv.notArray) {
              const ca = Object.assign({}, lv, { typeName: 'Array' });
              delete ca.objectOrNull;
              expandedVariants.push(Object.freeze(ca));
            }
            const co = Object.assign({}, lv, { typeName: 'Object', notArray: true });
            delete co.objectOrNull;
            expandedVariants.push(Object.freeze(co));
            if (expandJp && !lv.jsonDecoded) {
              const cf = Object.assign({}, lv, { typeName: 'Function' });
              delete cf.notArray;
              delete cf.objectOrNull;
              expandedVariants.push(Object.freeze(cf));
            }
            if (!lv.objectOrNull) {
              for (const ptn of ['String', 'Number', 'Boolean']) {
                const cp = Object.assign({}, lv, { typeName: ptn });
                delete cp.notArray;
                delete cp.notNull;
                expandedVariants.push(Object.freeze(cp));
              }
            }
            if (!lv.notNull) {
              expandedVariants.push(D.concrete(null, 'null', loc, lv.labels));
            }
            continue;
          }
          if (lv.typeName === 'Object' && !lv.notArray) {
            const ca = Object.assign({}, lv, { typeName: 'Array' });
            delete ca.objectOrNull;
            expandedVariants.push(Object.freeze(ca));
            const co = Object.assign({}, lv, { typeName: 'Object', notArray: true });
            delete co.objectOrNull;
            expandedVariants.push(Object.freeze(co));
            continue;
          }
        }
      }
      expandedVariants.push(lv);
    }
    const checkPerVariantCallee = isDirectMemberCall &&
      (callee.kind === D.V.DISJUNCT || (variants.length === 1 && expandedVariants.length > 1));
    // Pre-check non-callable variants against the pre-call state before any
    // surviving disjunct arm mutates `ctx.opaque` flags (mutually exclusive
    // receiver variants do not execute sequentially).
    const runnableVariants = [];
    for (let evi = 0; evi < expandedVariants.length; evi++) {
      const tv = expandedVariants[evi];
      if (isFunctionProtoInvoke && isDefinitelyNotCallable(ctx, state, { methodName: null }, tv, null)) {
        anyHandled = true;
        anyThrew = true;
        throwingThis.push(tv);
        joinThrowState(state);
        const te = D.opaque([], 'TypeError', loc);
        thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
        continue;
      }
      let cachedTvCallee;
      let hasCachedTvCallee = false;
      if (checkPerVariantCallee) {
        cachedTvCallee = propLookupForVariant(ctx, state, tv, {
          object: instr.thisArg, propName: instr.methodName, dest: instr.dest,
        }, loc);
        hasCachedTvCallee = true;
        if (isDefinitelyNotCallable(ctx, state, instr, cachedTvCallee, tv)) {
          anyHandled = true;
          anyThrew = true;
          throwingThis.push(tv);
          joinThrowState(state);
          const te = D.opaque([], 'TypeError', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
          continue;
        }
      }
      runnableVariants.push({ tv, cachedTvCallee, hasCachedTvCallee });
    }
    for (let rvi = 0; rvi < runnableVariants.length; rvi++) {
      const { tv, cachedTvCallee, hasCachedTvCallee } = runnableVariants[rvi];
      ctx.step.instrThrew = false;
      const r = await applyBuiltinOnVariant(ctx, state, instr, tv, effectiveArgs, loc, true, hasCachedTvCallee ? cachedTvCallee : callee);
      if ((r && r.sliced) || ctx.step.instrSliced) {
        ctx.step.instrThrew = savedInstrThrew;
        ctx.step.instrSliced = true;
        return { state, value: D.bottom(), sliced: true };
      }
      if (r) {
        anyHandled = true;
        const vDefThrew = !!(r.threw || ctx.step.instrThrew || D.isDefiniteThrow(r.state));
        if (vDefThrew) {
          anyThrew = true;
          throwingThis.push(tv);
          joinThrowState(r.state);
          const tvErr = r.thrownValue || D.pendingThrown(r.state) || D.opaque([], 'Error', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, tvErr, ctx.typeDB) : tvErr;
        } else {
          survivingThis.push(tv);
          joinVariantState(r.state);
          allThrew = false;
          if (r.mayThrow || D.mayThrow(r.state)) anyMayThrow = true;
          if (r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
      } else {
        // ECMA-262 §13.3.2 / §13.3.6.1: calling a method on `null`/`undefined`,
        // or on a variant whose property lookup provably yields a non-callable
        // value (e.g. `undefined` on a closed Object/primitive/boxed wrapper),
        // throws TypeError on that variant rather than returning an opaque value.
        if (tv && tv.kind === D.V.CONCRETE && (tv.value === null || tv.value === undefined)) {
          anyThrew = true;
          throwingThis.push(tv);
          joinThrowState(state);
          const te = D.opaque([], 'TypeError', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
          continue;
        }
        const tdbRes = resolveCallReturnViaDB(ctx, state, instr, tv, effectiveArgs, loc, callee, false);
        if (tdbRes) {
          if (tdbRes.definiteThrow) {
            anyHandled = true;
            anyThrew = true;
            throwingThis.push(tv);
            joinThrowState(state);
            const de = tdbRes.thrownValue || D.opaque([], 'DOMException', loc);
            thrownAcc = thrownAcc ? D.join(thrownAcc, de, ctx.typeDB) : de;
            continue;
          }
          allThrew = false;
          survivingThis.push(tv);
          const s2 = applyCallWrites(ctx, state, tv, effectiveArgs, tdbRes.desc, loc, tdbRes.callName, tdbRes.value);
          joinVariantState(s2);
          if (tdbRes.mayThrow) {
            anyMayThrow = true;
            if (tdbRes.thrownValue) {
              thrownAcc = thrownAcc ? D.join(thrownAcc, tdbRes.thrownValue, ctx.typeDB) : tdbRes.thrownValue;
            }
          }
          outVal = outVal ? D.join(outVal, tdbRes.value, ctx.typeDB) : tdbRes.value;
        } else {
          let tvCallee = hasCachedTvCallee ? cachedTvCallee : propLookupForVariant(ctx, state, tv, {
            object: instr.thisArg, propName: instr.methodName, dest: instr.dest,
          }, loc);
          let tvState = state;
          let isProxyTv = false;
          if (isDirectMemberCall && tv && tv.kind === D.V.OBJECT && tv.objId) {
            const tvCell = D.overlayGetRaw(state.heap, tv.objId);
            if (tvCell && tvCell.kind === 'Proxy') {
              isProxyTv = true;
              const pr = await _arrayHelpers.readProxyProp(ctx, state, instr, tv, instr.methodName, loc);
              tvState = pr.state;
              if (pr.revoked) {
                anyThrew = true;
                throwingThis.push(tv);
                joinThrowState(tvState);
                const te = D.opaque([], 'TypeError', loc);
                thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
                continue;
              }
              if (pr.value) tvCallee = pr.value;
            }
          }
          if (isDefinitelyNotCallable(ctx, tvState, isProxyTv ? { methodName: null } : instr, tvCallee, isProxyTv ? null : tv)) {
            anyThrew = true;
            throwingThis.push(tv);
            joinThrowState(tvState);
            const te = D.opaque([], 'TypeError', loc);
            thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
            continue;
          }
          if (isProxyTv && _arrayHelpers.PROXY_ARRAY_MUTATE_METHODS.has(instr.methodName) &&
              tvCallee && tvCallee.kind !== D.V.BOTTOM) {
            const cVars = D.disjunctVariants(tvCallee);
            let hasArrayBm = false;
            let hasOtherCallable = false;
            let hasNonCallable = false;
            for (let ci = 0; ci < cVars.length; ci++) {
              const cv = cVars[ci];
              if (!cv || cv.kind === D.V.BOTTOM) continue;
              if (cv.kind === D.V.BOUND_METHOD && cv.ownerType === 'Array' && cv.methodName === instr.methodName) {
                hasArrayBm = true;
              } else if (isDefinitelyNotCallable(ctx, tvState, { methodName: null }, cv, null)) {
                hasNonCallable = true;
              } else {
                hasOtherCallable = true;
                break;
              }
            }
            if (hasArrayBm && !hasOtherCallable) {
              const gr = await _arrayHelpers.handleProxyArray(
                ctx, tvState, instr, tv, effectiveArgs, loc, true, instr.methodName, null, true
              );
              if (gr) {
                anyHandled = true;
                if (hasNonCallable) {
                  anyThrew = true;
                  anyMayThrow = true;
                  const te = D.opaque([], 'TypeError', loc);
                  thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
                }
                const gDefThrew = !!(gr.threw || ctx.step.instrThrew || D.isDefiniteThrow(gr.state));
                if (gDefThrew) {
                  anyThrew = true;
                  throwingThis.push(tv);
                  joinThrowState(gr.state);
                  const gErr = gr.thrownValue || D.pendingThrown(gr.state) || D.opaque([], 'Error', loc);
                  thrownAcc = thrownAcc ? D.join(thrownAcc, gErr, ctx.typeDB) : gErr;
                } else {
                  survivingThis.push(tv);
                  joinVariantState(gr.state);
                  allThrew = false;
                  if (gr.mayThrow || D.mayThrow(gr.state)) anyMayThrow = true;
                  if (gr.value && gr.value.kind !== D.V.BOTTOM) {
                    outVal = outVal ? D.join(outVal, gr.value, ctx.typeDB) : gr.value;
                  }
                }
                continue;
              }
            }
          }
          // ECMA-262 §23.1.3.20 / §23.1.3.26 / §23.1.3.32: `Array.prototype.push`,
          // `slice`, and `unshift` are generic and operate on any ordinary
          // array-like Object (`Arguments`, custom array-like instances),
          // reading/writing numeric indices and `length`.
          if (!isProxyTv && (instr.methodName === 'push' || instr.methodName === 'unshift' || instr.methodName === 'slice') &&
              tv && tv.kind === D.V.OBJECT && tv.objId && tvCallee && tvCallee.kind !== D.V.BOTTOM) {
            const tvCell = D.overlayGet(tvState.heap, tv.objId);
            if (tvCell && !tvCell.isDomCell &&
                (tvCell.kind === 'Object' || tvCell.kind === 'object' || tvCell.kind === 'Arguments')) {
              const cVars = D.disjunctVariants(tvCallee);
              let hasArrayBm = false;
              let hasOtherCallable = false;
              let hasNonCallable = false;
              for (let ci = 0; ci < cVars.length; ci++) {
                const cv = cVars[ci];
                if (!cv || cv.kind === D.V.BOTTOM) continue;
                if (cv.kind === D.V.BOUND_METHOD && cv.ownerType === 'Array' && cv.methodName === instr.methodName) {
                  hasArrayBm = true;
                } else if (isDefinitelyNotCallable(ctx, tvState, { methodName: null }, cv, null)) {
                  hasNonCallable = true;
                } else {
                  hasOtherCallable = true;
                  break;
                }
              }
              if (hasArrayBm && !hasOtherCallable) {
                const gr = instr.methodName === 'slice'
                  ? applyGenericArraySlice(ctx, tvState, instr, tv, tvCell, effectiveArgs, loc, true)
                  : applyGenericArrayPushUnshift(ctx, tvState, tv, tvCell, instr.methodName, effectiveArgs, loc, true);
                if (gr) {
                  anyHandled = true;
                  if (hasNonCallable) {
                    anyThrew = true;
                    anyMayThrow = true;
                    const te = D.opaque([], 'TypeError', loc);
                    thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
                  }
                  if (gr.cellMayThrow) anyMayThrow = true;
                  survivingThis.push(tv);
                  joinVariantState(gr.state);
                  allThrew = false;
                  outVal = outVal ? D.join(outVal, gr.value, ctx.typeDB) : gr.value;
                  continue;
                }
              }
            }
          }
          allThrew = false;
          survivingThis.push(tv);
          joinVariantState(tvState);
          const reached = collectReachableHeapTaint(state, [tv, ...effectiveArgs]);
          let v2 = D.opaque(reached.chainIds, null, loc, reached.labels);
          if (tv && tv.kind === D.V.OPAQUE && tv.jsonDecoded && !tv.domCell &&
              instr.methodName === 'slice' &&
              !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.arrayNonIdxMutated || ctx.opaque.arraySparseMutated))) {
            const sliceTampered = (pid) => {
              const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
              if (!pc) return false;
              if (D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'any')) return true;
              return !!(
                (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'slice')) ||
                (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'slice'))
              );
            };
            if (!sliceTampered('builtin:String.prototype') &&
                !sliceTampered('builtin:Array.prototype') &&
                !sliceTampered('builtin:Object.prototype')) {
              v2 = Object.freeze(Object.assign({}, v2, { jsonDecoded: true }));
            }
          }
          outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
        }
      }
    }
    ctx.step.instrThrew = savedInstrThrew;
    if (!anyHandled) return null;
    if (anyThrew && allThrew) {
      return { state: throwOutState || outState || state, threw: true, thrownValue: thrownAcc || D.opaque([], 'Error', loc) };
    }
    let finalState = outState || state;
    if (anyThrew) {
      if (throwOutState && throwOutState !== state) {
        finalState = D.joinStates(finalState, throwOutState, ctx.typeDB);
      }
      finalState = D.setDefiniteThrow(finalState, false);
      finalState = D.setMayThrow(finalState, true);
      if (thrownAcc) finalState = D.addPendingThrown(finalState, thrownAcc);
    }
    const baseRes = propagateBuiltinVia(ctx, {
      state: finalState,
      value: outVal || D.concrete(undefined, undefined, loc),
      mayThrow: anyThrew || anyMayThrow,
    }, thisValue, effectiveArgs, state, loc);
    // ECMA-262 §13.3.6.1: when a method call on a Disjunct receiver provably
    // throws on some variants (`throwingThis`, e.g. `null`/`undefined` or a
    // non-callable own JSON property) and succeeds on others (`survivingThis`),
    // split the normal continuation (receiver narrowed to `survivingThis`) from
    // the throwing continuation (receiver narrowed to `throwingThis`) so both
    // normal flow and any enclosing `catch` handler stay exact.
    if (anyThrew && !hasCoalesced && instr.thisArg != null &&
        survivingThis.length > 0 && throwingThis.length > 0) {
      const narrowedOk = D.joinMany(survivingThis, ctx.typeDB);
      const narrowedErr = D.joinMany(throwingThis, ctx.typeDB);
      // Freeze both arm bases first: `state` is transiently mutable inside
      // `worklist.js`, so mutating `okSt` and `errSt` without freezing would
      // alias both arms onto the same mutable state object.
      const okBase = D.freezeState(outState || state);
      const errBase = D.freezeState(throwOutState || state);
      const curFn = (ctx && ctx.module && ctx.step.currentFnId)
        ? getFunctionById(ctx.module, ctx.step.currentFnId)
        : null;
      const callerDefs = curFn && curFn._defs;
      let okSt = D.setDefiniteThrow(okBase, false);
      if (D.getReg(okSt, instr.thisArg) === thisValue && narrowedOk && narrowedOk !== thisValue) {
        okSt = D.refineReg(okSt, instr.thisArg, narrowedOk);
        if (callerDefs) okSt = refineClosureCellIfRead(okSt, callerDefs, instr.thisArg, narrowedOk);
      }
      let errSt = errBase;
      if (D.getReg(errSt, instr.thisArg) === thisValue && narrowedErr && narrowedErr !== thisValue) {
        errSt = D.refineReg(errSt, instr.thisArg, narrowedErr);
        if (callerDefs) errSt = refineClosureCellIfRead(errSt, callerDefs, instr.thisArg, narrowedErr);
      }
      return Object.assign({}, baseRes, {
        splitOutputs: [
          { state: okSt, value: baseRes.value, mayThrow: anyMayThrow },
          { state: errSt, value: D.bottom(), threw: true, thrownValue: thrownAcc || D.opaque([], 'TypeError', loc) },
        ],
      });
    }
    return baseRes;
  }

  return {
    applyBuiltinOnVariant,
    deepCloneValue: _core.deepCloneValue,
    serializeConcreteHeapJson: _core.serializeConcreteHeapJson,
    materializeJsonValue: _core.materializeJsonValue,
    isSafeBaseUrlArg: _web.isSafeBaseUrlArg,
    constructLiveUrl: _web.constructLiveUrl,
    applyBuiltinGlobalCall: _core.applyBuiltinGlobalCall,
    applyBuiltinMethodCall,
  };
}

module.exports = { createBuiltins };
