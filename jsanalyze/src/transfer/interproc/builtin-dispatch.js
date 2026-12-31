// transfer/interproc/builtin-dispatch.js — ECMA-262 Object.prototype.toString
// tagging, array-like view materialization, and builtin bound-method dispatch
// extracted from transfer/interproc.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const TDB = require('../../typedb.js');
const { REASONS } = require('../../assumptions.js');
const { parseJsonSafe } = require('../../json-safe.js');
const { resolveRelativeModulePath } = require('../../ir/classes-modules.js');
const { getFunctionById } = require('../primitives.js');
const { refineClosureCellIfRead } = require('../../worklist/refine.js');
const { coalesceSplitsForCaller } = require('./recursion-helpers.js');

const ARRAY_MUTATING_METHODS = D.freezeSet([
  'push', 'pop', 'shift', 'unshift', 'splice', 'reverse', 'sort', 'fill', 'copyWithin',
]);

function createBuiltinDispatch(deps, hooks) {
  const {
    dbType, unwrapPromiseValue, iteratedElementTypeForValue, evalObjectHasKey,
    markMayThrow, isArrayCell, allocArrayFromValues, applyBuiltinMethodCall,
    resolveProxyChain, propLookupForVariant, cellHasCustomProtoForMeta,
    writeHeapCell, materializeJsonValue, emitTaintFlow, isNonCallableValue, isLiveEmptyDomCollection,
  } = deps;
  const { invokeCalleeValue } = hooks;

  function objectToStringTagSingle(state, val, db) {
    if (!val) return 'Undefined';
    if (val.typeName === 'Promise' || val._promiseBox || val.resolutionValue !== undefined || val.rejectionValue !== undefined) {
      return 'Promise';
    }
    const target = val;
    if (target.kind === D.V.CONCRETE && target.value === undefined) return 'Undefined';
    if (target.kind === D.V.CONCRETE && target.value === null) return 'Null';
    if (target.kind === D.V.CONCRETE) {
      if (target.value instanceof RegExp ||
          (typeof target.value === 'object' && target.value && typeof target.value.pattern === 'string')) {
        return 'RegExp';
      }
      const tv = typeof target.value;
      if (tv === 'string') return 'String';
      if (tv === 'number') return 'Number';
      if (tv === 'boolean') return 'Boolean';
      if (tv === 'bigint') return 'BigInt';
      return null;
    }
    if (target.kind === D.V.ONE_OF) {
      if (target.typeName === 'string') return 'String';
      if (target.typeName === 'number') return 'Number';
      if (target.typeName === 'boolean') return 'Boolean';
      return null;
    }
    if (target.kind === D.V.INTERVAL) return 'Number';
    if (target.kind === D.V.STR_PATTERN) return 'String';
    if (target.kind === D.V.CLOSURE || target.kind === D.V.BOUND_METHOD || target.boundCall) return 'Function';
    if (target.kind === D.V.KEY_LIST) return 'Array';
    if (target.kind === D.V.OBJECT && target.objId) {
      if (target.objId === 'builtin:Function.prototype') return 'Function';
      if (target.objId === 'builtin:Array.prototype') return 'Array';
      if (target.objId === 'builtin:Number.prototype') return 'Number';
      if (target.objId === 'builtin:String.prototype') return 'String';
      if (target.objId === 'builtin:Boolean.prototype') return 'Boolean';
      if (target.objId === 'builtin:BigInt.prototype') return 'BigInt';
      if (target.objId === 'builtin:Symbol.prototype') return 'Symbol';
      if (target.objId === 'builtin:Map.prototype') return 'Map';
      if (target.objId === 'builtin:Set.prototype') return 'Set';
      if (target.objId === 'builtin:WeakMap.prototype') return 'WeakMap';
      if (target.objId === 'builtin:WeakSet.prototype') return 'WeakSet';
      if (target.objId === 'builtin:Promise.prototype') return 'Promise';
      if (target.objId === 'builtin:DataView.prototype') return 'DataView';
      if (target.objId === 'builtin:ArrayBuffer.prototype') return 'ArrayBuffer';
      if (target.objId === 'builtin:SharedArrayBuffer.prototype') return 'SharedArrayBuffer';
      const c = D.overlayGetStruct(state.heap, target.objId);
      if (!c) return 'Object';
      if (c.kind === 'Proxy') {
        const chain = resolveProxyChain(state, target, null);
        if (chain.targets.length === 1 && !chain.revoked) {
          const pt = chain.targets[0];
          if (pt && (pt.kind === D.V.CLOSURE || pt.kind === D.V.BOUND_METHOD || pt.boundCall)) return 'Function';
          if (pt && pt.kind === D.V.OBJECT && pt.objId) {
            const pc = D.overlayGetStruct(state.heap, pt.objId);
            if (pc && (pc.kind === 'Array' || pt.typeName === 'Array')) return 'Array';
            if (pc && pc.kind === 'Class') return 'Function';
          }
        }
        return 'Object';
      }
      if (c.kind === 'Array' || target.typeName === 'Array') return 'Array';
      if (c.kind === 'RegExp' || target.typeName === 'RegExp') return 'RegExp';
      if (c.kind === 'Class') return 'Function';
      if (c.kind === 'TypedArray') return c.typeName || target.typeName || 'Uint8Array';
      if (c.kind === 'ArrayBuffer') return c.typeName === 'SharedArrayBuffer' ? 'SharedArrayBuffer' : 'ArrayBuffer';
      if (c.kind === 'DataView') return 'DataView';
      if (c.kind === 'Arguments') return 'Arguments';
      if (c.kind === 'Iterator') {
        const itName = c.typeName || target.typeName || 'Iterator';
        if (itName === 'ArrayIterator') return 'Array Iterator';
        if (itName === 'MapIterator') return 'Map Iterator';
        if (itName === 'SetIterator') return 'Set Iterator';
        if (itName === 'StringIterator') return 'String Iterator';
        if (itName === 'RegExpStringIterator') return 'RegExp String Iterator';
        return 'Iterator';
      }
      if (c.kind === 'Map' || c.kind === 'Set' || c.kind === 'Date' || c.kind === 'Error' ||
          c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean' ||
          c.kind === 'WeakMap' || c.kind === 'WeakSet' || c.kind === 'WeakRef' ||
          c.kind === 'Generator' || c.kind === 'URL' || c.kind === 'URLSearchParams' ||
          c.kind === 'Headers' || c.kind === 'FormData' || c.kind === 'Request' ||
          c.kind === 'Response' || c.kind === 'AbortController' || c.kind === 'AbortSignal' ||
          c.kind === 'MessagePort' || c.kind === 'BroadcastChannel' || c.kind === 'TrustedTypePolicy') {
        return c.kind;
      }
      if (c.kind === 'Blob') return c.typeName === 'File' ? 'File' : 'Blob';
      if (c.kind === 'Event') return c.typeName || 'Event';
      return 'Object';
    }
    if (target.kind === D.V.OPAQUE && target.typeName && !(target.typeNames && target.typeNames.size > 1)) {
      if (target.typeName === 'String') return 'String';
      if (target.typeName === 'Boolean') return 'Boolean';
      if (target.typeName === 'Number') return 'Number';
      if (target.typeName === 'BigInt') return 'BigInt';
      if (target.typeName === 'Symbol') return 'Symbol';
      if (target.jsonDecoded || target.jsonOrProto || target.typeName === 'Object') return null;
      if (target.typeName === 'Function') return 'Function';
      if (target.typeName === 'Document') return 'HTMLDocument';
      if (db && dbType(db, target.typeName)) {
        const td = dbType(db, target.typeName);
        if (td && (td.call || td.construct)) return 'Function';
        if (td && td.builtinName) return td.builtinName;
        return target.typeName;
      }
    }
    return null;
  }

  function objectToStringTag(state, val, db) {
    if (val && val.kind === D.V.DISJUNCT && Array.isArray(val.variants) && val.variants.length > 0) {
      let common = null;
      for (let i = 0; i < val.variants.length; i++) {
        const t = objectToStringTagSingle(state, val.variants[i], db);
        if (!t) return null;
        if (common === null) common = t;
        else if (common !== t) return null;
      }
      return common;
    }
    return objectToStringTagSingle(state, val, db);
  }

  function cjsDirnameOf(filePath) {
    const norm = String(filePath || '').replace(/\\/g, '/');
    const slash = norm.lastIndexOf('/');
    if (slash < 0) return '.';
    return slash === 0 ? '/' : norm.slice(0, slash);
  }

  async function execCjsRequire(ctx, state, instr, fromFile, effArgs, loc) {
    const specVal = unwrapPromiseValue(effArgs && effArgs.length > 0 ? effArgs[0] : null);
    let specs = null;
    if (specVal && specVal.kind === D.V.CONCRETE && typeof specVal.value === 'string') {
      specs = [specVal.value];
    } else if (specVal && specVal.kind === D.V.ONE_OF && Array.isArray(specVal.values) &&
               specVal.values.length > 0 && specVal.values.every(v => typeof v === 'string')) {
      specs = specVal.values;
    }
    if (!specs) {
      if (ctx.taintEnabled && specVal && specVal.labels && specVal.labels.size > 0) {
        emitTaintFlow(ctx, {
          type: 'code',
          severity: 'critical',
          prop: 'require',
          exploit: 'path-traversal',
        }, loc, specVal, 'CjsRequire');
      }
      const a = ctx.assumptions.raise(
        REASONS.OPAQUE_CALL,
        'dynamic require() specifier could not be resolved statically',
        loc,
        { affects: 'require' }
      );
      return { state, value: D.opaque([a.id], null, loc) };
    }

    const resolveSingleSpec = async (curState, spec) => {
      const mod = ctx.module;
      const cjsResolveOpts = {
        nodeModules: !!(mod && mod._nodeModules),
        jsonFiles: (mod && mod._cjsJsonFiles) || null,
        resolvedSpecifiers: (mod && mod._resolvedSpecifiers) || null,
        condition: 'require',
      };
      // 1. Local / loaded CommonJS project or node_modules JS module
      //    (real Node.js caching & circular require semantics; traced until native call).
      if (mod && mod._cjsModules && mod._cjsModulesSet) {
        const targetFile = resolveRelativeModulePath(
          fromFile, spec, mod._cjsModulesSet, mod._importMap, cjsResolveOpts
        );
        if (targetFile && mod._cjsModules.has(targetFile)) {
          const modId = 'cjs_mod:' + targetFile;
          const expId = 'cjs_exp:' + targetFile;
          const existingModCell = D.overlayGet(curState.heap, modId);
          if (existingModCell && existingModCell.fields && existingModCell.fields.exports !== undefined) {
            return { state: curState, value: existingModCell.fields.exports };
          }
          const preCjsRawHeap = D.overlayWithoutReadLog(curState.heap);
          const preCjsHeapTrie = D.overlayFreeze(preCjsRawHeap)._trie;
          const expRef = D.objectRef(expId, 'Object', loc);
          const modRef = D.objectRef(modId, 'Object', loc);
          const boundReq = D.boundMethod('CjsRequire', targetFile, loc);
          const dirName = cjsDirnameOf(targetFile);
          const modFn = mod._cjsModules.get(targetFile);
          const incomingResume = ctx.walk && ctx.walk.resumeCallIn;
          let postSetupState;
          if (incomingResume && incomingResume.cjsTargetFile === targetFile &&
              incomingResume.fnId === modFn.id &&
              incomingResume.outerPreHeapTrie === preCjsHeapTrie &&
              incomingResume.cjsPostSetupState) {
            postSetupState = incomingResume.cjsPostSetupState;
            const prevReadLog = curState.heap && curState.heap._readLog;
            curState = prevReadLog
              ? D.withHeap(postSetupState, D.overlayWithReadLog(D.overlayWithoutReadLog(postSetupState.heap), prevReadLog))
              : postSetupState;
            if (ctx.cjs && ctx.cjs.cache) ctx.cjs.cache.set(targetFile, modId);
          } else {
            if (!ctx.alloc.multiAllocObjIds.has(expId)) ctx.alloc.singletonObjIds.add(expId);
            if (!ctx.alloc.multiAllocObjIds.has(modId)) ctx.alloc.singletonObjIds.add(modId);
            curState = writeHeapCell(curState, expId, Object.freeze({
              kind: 'Object',
              fields: Object.freeze(Object.create(null)),
              typeName: 'Object',
              origin: loc,
            }));
            const modFields = Object.create(null);
            modFields.exports = expRef;
            modFields.id = D.concrete(targetFile, 'string', loc);
            modFields.filename = D.concrete(targetFile, 'string', loc);
            modFields.path = D.concrete(dirName, 'string', loc);
            modFields.loaded = D.concrete(false, 'boolean', loc);
            modFields.require = boundReq;
            curState = writeHeapCell(curState, modId, Object.freeze({
              kind: 'Object',
              fields: Object.freeze(modFields),
              typeName: 'Object',
              origin: loc,
            }));
            postSetupState = D.freezeState(curState);
            if (ctx.cjs && ctx.cjs.cache) ctx.cjs.cache.set(targetFile, modId);
          }

          const closureVal = D.closure(modFn.id, null, null, loc);
          const modArgs = [
            expRef,
            boundReq,
            modRef,
            D.concrete(targetFile, 'string', loc),
            D.concrete(dirName, 'string', loc),
          ];
          const res = await invokeCalleeValue(ctx, curState, instr, closureVal, expRef, modArgs, loc);
          if ((res && res.sliced) || ctx.step.instrSliced) {
            if (ctx.cjs && ctx.cjs.cache) ctx.cjs.cache.delete(targetFile);
            if (ctx.walk && ctx.walk.resumeCallOut && ctx.walk.resumeCallOut.fnId === modFn.id) {
              ctx.walk.resumeCallOut.outerPreHeapTrie = preCjsHeapTrie;
              ctx.walk.resumeCallOut.cjsTargetFile = targetFile;
              ctx.walk.resumeCallOut.cjsPostSetupState = postSetupState;
            }
            ctx.step.instrSliced = true;
            return { state: curState, value: D.bottom(), sliced: true };
          }
          let nextState = (res && res.state) ? res.state : curState;
          const afterModCell = D.overlayGet(nextState.heap, modId);
          if (afterModCell && afterModCell.fields) {
            const updatedFields = Object.assign(Object.create(null), afterModCell.fields, {
              loaded: D.concrete(true, 'boolean', loc),
            });
            nextState = writeHeapCell(nextState, modId, Object.freeze(Object.assign({}, afterModCell, {
              fields: Object.freeze(updatedFields),
            })));
            const finalExports = afterModCell.fields.exports !== undefined ? afterModCell.fields.exports : expRef;
            return { state: nextState, value: finalExports };
          }
          return { state: nextState, value: expRef };
        }
      }

      // 2. Local / loaded JSON module (`require('./data.json')`, `require('pkg/package.json')`).
      if (mod && mod._cjsJsonFiles) {
        const jsonFile = resolveRelativeModulePath(
          fromFile, spec, mod._cjsJsonFiles, mod._importMap,
          Object.assign({ allowJson: true }, cjsResolveOpts)
        );
        if (jsonFile && typeof mod._cjsJsonFiles[jsonFile] === 'string') {
          const jsonCacheId = 'cjs_json:' + jsonFile;
          const cachedCell = D.overlayGet(curState.heap, jsonCacheId);
          if (cachedCell && cachedCell.fields && cachedCell.fields.v !== undefined) {
            return { state: curState, value: cachedCell.fields.v };
          }
          const parsed = parseJsonSafe(mod._cjsJsonFiles[jsonFile]);
          if (parsed.ok) {
            const mat = materializeJsonValue(ctx, curState, instr, parsed.value, null, null, loc);
            const boxFields = Object.create(null);
            boxFields.v = mat.value;
            const nextState = writeHeapCell(mat.state, jsonCacheId, Object.freeze({
              kind: 'Object',
              fields: Object.freeze(boxFields),
              typeName: 'Object',
              origin: loc,
            }));
            if (ctx.cjs && ctx.cjs.cache) ctx.cjs.cache.set(jsonFile, jsonCacheId);
            return { state: nextState, value: mat.value };
          }
          const a = ctx.assumptions.raise(
            REASONS.UNIMPLEMENTED,
            'JSON module `' + jsonFile + '` could not be parsed',
            loc,
            { affects: spec }
          );
          return { state: curState, value: D.opaque([a.id], null, loc) };
        }
      }

      // 3. Declarative platform built-in module in `ctx.typeDB.modules` (`fs`, `node:child_process`, ...).
      const builtInType = TDB.lookupModule(ctx.typeDB, spec);
      if (builtInType) {
        return { state: curState, value: D.opaque([], builtInType, loc) };
      }

      // 4. Native binary addon (.node) or unresolved external CommonJS package.
      const isNativeAddon = /\.node$/i.test(spec);
      const a = ctx.assumptions.raise(
        REASONS.EXTERNAL_MODULE,
        isNativeAddon
          ? ('native Node.js addon `' + spec + '` cannot be analyzed statically')
          : ('external CommonJS module `' + spec + '` was not analyzed'),
        loc,
        { affects: spec }
      );
      return { state: curState, value: D.opaque([a.id], null, loc) };
    };

    if (specs.length === 1) {
      return await resolveSingleSpec(state, specs[0]);
    }
    let joinedState = null;
    let joinedVal = D.bottom();
    for (let i = 0; i < specs.length; i++) {
      const r = await resolveSingleSpec(state, specs[i]);
      if ((r && r.sliced) || ctx.step.instrSliced) {
        if (ctx.walk) ctx.walk.resumeCallOut = null;
        ctx.step.instrSliced = true;
        return { state, value: D.bottom(), sliced: true };
      }
      joinedState = joinedState ? D.joinStates(joinedState, r.state, ctx.typeDB) : r.state;
      joinedVal = D.join(joinedVal, r.value, ctx.typeDB);
    }
    return { state: joinedState || state, value: joinedVal };
  }

  function dispatchBuiltinBoundMethod(ctx, state, instr, effCallee, effThis, effArgs, loc) {
    if (!effCallee || effCallee.kind !== D.V.BOUND_METHOD) return null;
    if (effCallee.ownerType === 'CjsRequire') {
      return execCjsRequire(ctx, state, instr, effCallee.methodName || '', effArgs, loc);
    }
    if (effCallee.namespaceName && effCallee.methodName) {
      const nsRecv = D.opaque([], effCallee.ownerType, loc);
      const nsInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: effCallee.methodName,
        explicitThis: effThis,
        args: (instr && Array.isArray(instr.args)) ? instr.args : [],
        spreadAt: (instr && instr.spreadAt) || null,
        spreadIndices: (instr && instr.spreadIndices) || null,
      };
      const res = applyBuiltinMethodCall(ctx, state, nsInstr, nsRecv, effArgs, loc, effCallee);
      if (res && typeof res.then === 'function') return res.then(r => r || null);
      return res || null;
    }
    if ((effCallee.ownerType === 'AsyncIterator' && effCallee.methodName === '@@asyncIterator') ||
        (effCallee.ownerType === 'Iterator' && effCallee.methodName === '@@iterator')) {
      return { state, value: effThis || D.concrete(undefined, undefined, loc) };
    }
    if (effCallee.ownerType === 'RegExp' && effCallee.methodName === '@@matchAll') {
      const maInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: '@@matchAll',
        thisArg: null,
        args: [],
        spreadAt: null,
      };
      const maRes = applyBuiltinMethodCall(ctx, state, maInstr, effThis, effArgs, loc, effCallee);
      if (maRes && typeof maRes.then === 'function') return maRes.then(r => r || null);
      return maRes || null;
    }
    if (effCallee.ownerType === 'Function' && effCallee.methodName === 'toString') {
      const target = unwrapPromiseValue(effThis);
      const bn = TDB.builtinNameOf(ctx.typeDB, target);
      if (bn) {
        return { state, value: D.concrete('function ' + bn + '() { [native code] }', 'string', loc) };
      }
      if (target && target.kind === D.V.BOUND_METHOD && target.methodName) {
        return { state, value: D.concrete('function ' + target.methodName + '() { [native code] }', 'string', loc) };
      }
      return { state, value: D.opaque([], 'String', loc) };
    }
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'toString') {
      const protoHasToStringTag = (pid) => {
        const pc = state && state.heap ? D.overlayGetStruct(state.heap, pid) : null;
        if (!pc) return false;
        if (pc.symbols && Object.prototype.hasOwnProperty.call(pc.symbols, 'toStringTag')) {
          const tv = pc.symbols.toStringTag;
          const mayBeStr = D.disjunctVariants(tv).some(sv => {
            if (!sv || sv.kind === D.V.BOTTOM) return false;
            if (sv.kind === D.V.CONCRETE) return typeof sv.value === 'string';
            if (sv.kind === D.V.ONE_OF) return Array.isArray(sv.values) && sv.values.some(x => typeof x === 'string');
            if (sv.kind === D.V.INTERVAL || sv.kind === D.V.OBJECT || sv.kind === D.V.CLOSURE || sv.kind === D.V.BOUND_METHOD) return false;
            if (sv.kind === D.V.OPAQUE && sv.typeName && sv.typeName !== 'String') return false;
            return true;
          });
          if (mayBeStr) return true;
        }
        if (pc.symbolGetters && (Object.prototype.hasOwnProperty.call(pc.symbolGetters, 'toStringTag') ||
            Object.prototype.hasOwnProperty.call(pc.symbolGetters, 'any'))) return true;
        if (D.cellMeta(pc, 'anySymbol')) return true;
        if (cellHasCustomProtoForMeta(state, pc, true)) return true;
        return false;
      };
      const vars = D.disjunctVariants(effThis);
      const origHeap = state.heap;
      const rawGroups = (vars.length >= 2 &&
        instr && typeof instr.thisArg === 'string' &&
        D.getReg(state, instr.thisArg) === effThis)
        ? new Map()
        : null;
      const addToBucket = (vr, vTag) => {
        if (!rawGroups) return;
        const bk = (vTag && vTag.kind === D.V.CONCRETE && typeof vTag.value === 'string')
          ? ('c:' + vTag.value)
          : 'other';
        let g = rawGroups.get(bk);
        if (!g) { g = { argVars: [], tagVal: null }; rawGroups.set(bk, g); }
        g.argVars.push(vr);
        g.tagVal = g.tagVal ? D.join(g.tagVal, vTag, ctx.typeDB) : vTag;
      };
      let acc = null;
      let allKnown = vars.length > 0;
      let hasProxyVar = false;
      for (let i = 0; i < vars.length; i++) {
        const vr = vars[i];
        if (vr && vr.kind === D.V.OBJECT && vr.objId) {
          const vc = D.overlayGetStruct(state.heap, vr.objId);
          if (vc && vc.kind === 'Proxy') { hasProxyVar = true; break; }
        }
      }
      const applyToStringVariant = (vr, customTagVal) => {
        if (customTagVal && customTagVal.kind === D.V.CONCRETE && typeof customTagVal.value === 'string') {
          let v = D.concrete('[object ' + customTagVal.value + ']', 'string', loc, customTagVal.labels);
          if (customTagVal.assumptionIds && customTagVal.assumptionIds.length > 0) {
            v = D.withAssumptionIds(v, customTagVal.assumptionIds);
          }
          acc = acc ? D.join(acc, v) : v;
          addToBucket(vr, v);
          return true;
        }
        if (customTagVal && (customTagVal.typeName === 'String' || customTagVal.kind === D.V.STR_PATTERN ||
            (customTagVal.kind === D.V.ONE_OF && customTagVal.typeName === 'string'))) {
          const v = D.opaque(customTagVal.assumptionIds || [], 'String', loc, customTagVal.labels);
          acc = acc ? D.join(acc, v) : v;
          addToBucket(vr, v);
          return true;
        }
        const tag = objectToStringTag(state, vr, ctx.typeDB);
        if (tag) {
          const v = D.concrete('[object ' + tag + ']', 'string', loc);
          acc = acc ? D.join(acc, v) : v;
          addToBucket(vr, v);
          return true;
        }
        if (vr && vr.kind === D.V.ONE_OF && Array.isArray(vr.values) && vr.values.length > 0) {
          const objTagMut = protoHasToStringTag('builtin:Object.prototype');
          const tagSet = new Set();
          let ok = true;
          for (let vi = 0; vi < vr.values.length; vi++) {
            const elem = vr.values[vi];
            if (elem === undefined) { tagSet.add('[object Undefined]'); continue; }
            if (elem === null) { tagSet.add('[object Null]'); continue; }
            const te = typeof elem;
            if (te === 'boolean' && !objTagMut && !protoHasToStringTag('builtin:Boolean.prototype')) {
              tagSet.add('[object Boolean]');
            } else if (te === 'number' && !objTagMut && !protoHasToStringTag('builtin:Number.prototype')) {
              tagSet.add('[object Number]');
            } else if (te === 'string' && !objTagMut && !protoHasToStringTag('builtin:String.prototype')) {
              tagSet.add('[object String]');
            } else if (te === 'bigint' && !objTagMut && !protoHasToStringTag('builtin:BigInt.prototype')) {
              tagSet.add('[object BigInt]');
            } else if ((elem instanceof RegExp || (te === 'object' && elem && typeof elem.pattern === 'string')) &&
                       !objTagMut && !protoHasToStringTag('builtin:RegExp.prototype')) {
              tagSet.add('[object RegExp]');
            } else {
              ok = false;
              break;
            }
          }
          if (ok && tagSet.size > 0) {
            const tags = Array.from(tagSet);
            const v = tags.length === 1 ? D.concrete(tags[0], 'string', loc) : D.oneOf(tags, 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            return true;
          }
        }
        if (vr && vr.kind === D.V.OPAQUE && vr.typeNames && vr.typeNames.size > 0) {
          const objTagMut = protoHasToStringTag('builtin:Object.prototype');
          const objTagClean = !objTagMut && !protoHasToStringTag('builtin:Array.prototype');
          const isJsonOrProto = !!(vr.jsonDecoded || vr.jsonOrProto) && !(ctx && ctx.opaque.toStringTagMutated);
          const tagSet = new Set();
          let ok = true;
          for (const tn of vr.typeNames) {
            if (tn === 'Array' && objTagClean && isJsonOrProto) {
              tagSet.add('[object Array]');
            } else if (tn === 'Object' && objTagClean && isJsonOrProto) {
              if (vr.jsonOrProto && !vr.jsonDecoded) {
                if (protoHasToStringTag('builtin:Number.prototype') ||
                    protoHasToStringTag('builtin:Boolean.prototype') ||
                    (!vr.noStringProto && protoHasToStringTag('builtin:String.prototype'))) {
                  ok = false;
                  break;
                }
                tagSet.add('[object Object]');
                if (!vr.notArray) tagSet.add('[object Array]');
                if (!vr.noStringProto) tagSet.add('[object String]');
                tagSet.add('[object Number]');
                tagSet.add('[object Boolean]');
              } else {
                tagSet.add('[object Object]');
                if (!vr.notArray) tagSet.add('[object Array]');
              }
            } else if (tn === 'Function' && objTagClean && !protoHasToStringTag('builtin:Function.prototype') &&
                       !(ctx && ctx.opaque.toStringTagMutated)) {
              tagSet.add('[object Function]');
            } else if (tn === 'String' && !objTagMut && !protoHasToStringTag('builtin:String.prototype')) {
              tagSet.add('[object String]');
            } else if (tn === 'Number' && !objTagMut && !protoHasToStringTag('builtin:Number.prototype')) {
              tagSet.add('[object Number]');
            } else if (tn === 'Boolean' && !objTagMut && !protoHasToStringTag('builtin:Boolean.prototype')) {
              tagSet.add('[object Boolean]');
            } else if (tn === 'BigInt' && !objTagMut && !protoHasToStringTag('builtin:BigInt.prototype')) {
              tagSet.add('[object BigInt]');
            } else if (tn === 'Symbol' && !objTagMut && !protoHasToStringTag('builtin:Symbol.prototype')) {
              tagSet.add('[object Symbol]');
            } else if (tn === 'Null' || tn === 'null') {
              tagSet.add('[object Null]');
            } else if (tn === 'Undefined' || tn === 'undefined') {
              tagSet.add('[object Undefined]');
            } else {
              ok = false;
              break;
            }
          }
          if (ok && tagSet.size > 0) {
            const tags = Array.from(tagSet);
            const v = tags.length === 1 ? D.concrete(tags[0], 'string', loc) : D.oneOf(tags, 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            return true;
          }
        }
        if (vr && vr.kind === D.V.OPAQUE && (vr.jsonDecoded || vr.jsonOrProto) && !(ctx && ctx.opaque.toStringTagMutated)) {
          const objTagClean = !protoHasToStringTag('builtin:Object.prototype') &&
            !protoHasToStringTag('builtin:Array.prototype');
          if (vr.typeName === 'Array' && objTagClean) {
            const v = D.concrete('[object Array]', 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            return true;
          }
          if (vr.typeName === 'Object' && objTagClean) {
            if (vr.jsonOrProto && !vr.jsonDecoded) {
              if (!protoHasToStringTag('builtin:Number.prototype') &&
                  !protoHasToStringTag('builtin:Boolean.prototype') &&
                  (vr.noStringProto || !protoHasToStringTag('builtin:String.prototype'))) {
                const tags = ['[object Object]'];
                if (!vr.notArray) tags.push('[object Array]');
                if (!vr.noStringProto) tags.push('[object String]');
                tags.push('[object Number]', '[object Boolean]');
                const v = D.oneOf(tags, 'string', loc);
                acc = acc ? D.join(acc, v) : v;
                addToBucket(vr, v);
                return true;
              }
            } else {
              const v = vr.notArray
                ? D.concrete('[object Object]', 'string', loc)
                : D.oneOf(['[object Object]', '[object Array]'], 'string', loc);
              acc = acc ? D.join(acc, v) : v;
              addToBucket(vr, v);
              return true;
            }
          }
          if (vr.jsonOrProto && vr.typeName === 'Function' && objTagClean && !protoHasToStringTag('builtin:Function.prototype')) {
            const v = D.concrete('[object Function]', 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            return true;
          }
          if (!vr.typeName && objTagClean &&
              !protoHasToStringTag('builtin:String.prototype') &&
              !protoHasToStringTag('builtin:Number.prototype') &&
              !protoHasToStringTag('builtin:Boolean.prototype') &&
              (!vr.jsonOrProto || !protoHasToStringTag('builtin:Function.prototype'))) {
            const baseTags = vr.objectOrNull
              ? ['[object Object]', '[object Array]', '[object Null]']
              : (vr.jsonDecoded
                ? ['[object Object]', '[object Array]', '[object String]', '[object Number]', '[object Boolean]', '[object Null]']
                : ['[object Object]', '[object Array]', '[object Function]', '[object String]', '[object Number]', '[object Boolean]', '[object Null]', '[object Undefined]']);
            let tags = vr.notArray ? baseTags.filter(t => t !== '[object Array]') : baseTags;
            if (vr.notNull) tags = tags.filter(t => t !== '[object Null]');
            const v = tags.length === 1
              ? D.concrete(tags[0], 'string', loc)
              : D.oneOf(tags, 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            return true;
          }
        }
        allKnown = false;
        if (!rawGroups) return false;
        addToBucket(vr, D.opaque([], 'String', loc));
        return true;
      };
      const finishToString = () => {
        const joinedVal = (allKnown && acc) ? acc : D.opaque([], 'String', loc);
        if (rawGroups && rawGroups.size >= 2 && state.heap === origHeap && !D.isDefiniteThrow(state)) {
          const thisReg = instr.thisArg;
          const ordered = [];
          const pushKey = (k) => {
            if (rawGroups.has(k)) {
              ordered.push({ key: k, g: rawGroups.get(k) });
              rawGroups.delete(k);
            }
          };
          pushKey('c:[object Object]');
          pushKey('c:[object Array]');
          pushKey('c:[object Function]');
          for (const [k, g] of rawGroups) {
            if (ordered.length < 3) {
              ordered.push({ key: k, g });
            } else {
              let tail = ordered.length === 4 ? ordered[3] : null;
              if (!tail) {
                tail = { key: 'other', g: { argVars: [], tagVal: null } };
                ordered.push(tail);
              }
              for (let ai = 0; ai < g.argVars.length; ai++) tail.g.argVars.push(g.argVars[ai]);
              tail.g.tagVal = tail.g.tagVal ? D.join(tail.g.tagVal, g.tagVal, ctx.typeDB) : g.tagVal;
            }
          }
          if (ordered.length >= 2) {
            const baseState = D.freezeState(state);
            const curFn = (ctx && ctx.module && ctx.step.currentFnId)
              ? getFunctionById(ctx.module, ctx.step.currentFnId)
              : null;
            const callerDefs = curFn && curFn._defs;
            const splitOutputs = [];
            for (let oi = 0; oi < ordered.length; oi++) {
              const og = ordered[oi].g;
              const gThis = og.argVars.length === 1 ? og.argVars[0] : D.joinMany(og.argVars, ctx.typeDB);
              let gSt = D.refineReg(baseState, thisReg, gThis);
              if (callerDefs) gSt = refineClosureCellIfRead(gSt, callerDefs, thisReg, gThis);
              splitOutputs.push({ state: gSt, value: og.tagVal });
            }
            const finalToStrSplits = coalesceSplitsForCaller(
              splitOutputs, curFn, instr ? instr.dest : null, baseState.heap, ctx.typeDB
            );
            if (finalToStrSplits.length >= 2) {
              return { state: baseState, value: joinedVal, splitOutputs: finalToStrSplits };
            }
            if (finalToStrSplits.length === 1) {
              return { state: finalToStrSplits[0].state, value: finalToStrSplits[0].value };
            }
          }
        }
        return { state, value: joinedVal };
      };
      if (hasProxyVar) {
        return (async () => {
          for (let i = 0; i < vars.length; i++) {
            const vr = vars[i];
            let customTagVal = null;
            if (vr && vr.kind === D.V.OBJECT && vr.objId) {
              const vc = D.overlayGetStruct(state.heap, vr.objId);
              if (vc && vc.kind === 'Proxy') {
                const chain = resolveProxyChain(state, vr, 'get');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (chain.revoked) state = markMayThrow(state);
                const symKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: 'toStringTag' }));
                for (let ti = 0; ti < chain.traps.length; ti++) {
                  const tr = chain.traps[ti];
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, symKey, vr], loc);
                  state = r.state;
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    customTagVal = customTagVal ? D.join(customTagVal, r.value, ctx.typeDB) : r.value;
                  }
                }
                for (let ti = 0; ti < chain.targets.length; ti++) {
                  const tv = propLookupForVariant(ctx, state, chain.targets[ti], { propName: 'toStringTag', propKind: 'symbol' }, loc);
                  if (tv && tv.kind !== D.V.BOTTOM) {
                    customTagVal = customTagVal ? D.join(customTagVal, tv, ctx.typeDB) : tv;
                  }
                }
              } else {
                customTagVal = propLookupForVariant(ctx, state, vr, { propName: 'toStringTag', propKind: 'symbol' }, loc);
              }
            }
            if (!applyToStringVariant(vr, customTagVal)) break;
          }
          return finishToString();
        })();
      }
      for (let i = 0; i < vars.length; i++) {
        const vr = vars[i];
        const customTagVal = (vr && vr.kind === D.V.OBJECT && vr.objId)
          ? propLookupForVariant(ctx, state, vr, { propName: 'toStringTag', propKind: 'symbol' }, loc)
          : null;
        if (!applyToStringVariant(vr, customTagVal)) break;
      }
      return finishToString();
    }
    // `Object.prototype.valueOf` returns its receiver unchanged.
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'valueOf' && effThis) {
      const recv = unwrapPromiseValue(effThis);
      if (recv && recv.kind !== D.V.BOTTOM &&
          !(recv.kind === D.V.CONCRETE && (recv.value === null || recv.value === undefined))) {
        return { state, value: recv };
      }
    }
    // ECMA-262 §20.4.3.4 (`Symbol.prototype.valueOf`): returns `thisSymbolValue(this)`
    // (a Symbol primitive) and throws `TypeError` for any non-Symbol receiver.
    if (effCallee.ownerType === 'Symbol' && effCallee.methodName === 'valueOf' && effThis) {
      const recv = unwrapPromiseValue(effThis);
      const rVars = D.disjunctVariants(recv);
      let mayBeSym = false;
      let mayThrow = false;
      const symLabelSet = new Set();
      const symIds = [];
      for (let ri = 0; ri < rVars.length; ri++) {
        const rv = rVars[ri];
        if (!rv || rv.kind === D.V.BOTTOM) continue;
        if (rv.kind === D.V.OBJECT && rv.objId) {
          const rc = D.overlayGetStruct(state.heap, rv.objId);
          if (rc && rc.kind === 'Symbol') {
            mayBeSym = true;
            if (rv.labels) for (const l of rv.labels) symLabelSet.add(l);
          } else {
            mayThrow = true;
          }
        } else if (rv.kind === D.V.OPAQUE && !rv.jsonDecoded &&
            (!rv.typeName || rv.typeName === 'Symbol') &&
            (!rv.typeNames || rv.typeNames.size === 0 || rv.typeNames.has('Symbol'))) {
          mayBeSym = true;
          if (rv.labels) for (const l of rv.labels) symLabelSet.add(l);
          if (rv.assumptionIds) for (const id of rv.assumptionIds) symIds.push(id);
        } else {
          mayThrow = true;
        }
      }
      const nextSt = mayThrow ? markMayThrow(state) : state;
      if (!mayBeSym) return { state: nextSt, value: D.bottom() };
      const symLabels = symLabelSet.size > 0 ? D.freezeSet(symLabelSet) : D.EMPTY_LABELS;
      return { state: nextSt, value: D.opaque(symIds, 'Symbol', loc, symLabels) };
    }
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'hasOwnProperty') {
      const recv = unwrapPromiseValue(effThis);
      const rc = (recv && recv.kind === D.V.OBJECT && recv.objId) ? D.overlayGetStruct(state.heap, recv.objId) : null;
      if (!(rc && rc.kind === 'Proxy')) {
        const res = evalObjectHasKey(state, effThis, effArgs[0], false, loc, ctx.typeDB, ctx);
        if (res) return { state, value: res };
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }
    // ECMA-262 §20.1.3.5 (`Object.prototype.toLocaleString`):
    // returns `Invoke(this, "toString")`. Throws `TypeError` on `null`/`undefined`.
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'toLocaleString' && effThis) {
      const recv = unwrapPromiseValue(effThis);
      const rVars = D.disjunctVariants(recv);
      const nonNullVars = [];
      let mayThrowLs = false;
      for (let ri = 0; ri < rVars.length; ri++) {
        const rv = rVars[ri];
        if (!rv || rv.kind === D.V.BOTTOM) continue;
        if (rv.kind === D.V.CONCRETE && (rv.value === null || rv.value === undefined)) {
          mayThrowLs = true;
          continue;
        }
        nonNullVars.push(rv);
      }
      if (nonNullVars.length === 0) {
        return { state: markMayThrow(state), value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const nextSt = mayThrowLs ? markMayThrow(state) : state;
      let toStrCallee = null;
      for (let ri = 0; ri < nonNullVars.length; ri++) {
        const tsV = propLookupForVariant(ctx, nextSt, nonNullVars[ri], { propName: 'toString' }, loc);
        if (tsV && tsV.kind !== D.V.BOTTOM) {
          toStrCallee = toStrCallee ? D.join(toStrCallee, tsV, ctx.typeDB) : tsV;
        }
      }
      if (!toStrCallee || toStrCallee.kind === D.V.BOTTOM) {
        return { state: markMayThrow(nextSt), value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const cVars = D.disjunctVariants(toStrCallee);
      const keptCallees = [];
      let droppedSelf = false;
      for (let ci = 0; ci < cVars.length; ci++) {
        const cv = cVars[ci];
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        if (cv.kind === D.V.BOUND_METHOD && cv.ownerType === 'Object' && cv.methodName === 'toLocaleString') {
          // Direct `toLocaleString -> toLocaleString` cycle diverges with `RangeError`.
          droppedSelf = true;
          continue;
        }
        keptCallees.push(cv);
      }
      const stForCall = droppedSelf ? markMayThrow(nextSt) : nextSt;
      if (keptCallees.length === 0) {
        return { state: stForCall, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
      }
      const effToStr = keptCallees.length === 1 ? keptCallees[0] : D.joinMany(keptCallees, ctx.typeDB);
      const effRecv = nonNullVars.length === 1 ? nonNullVars[0] : D.joinMany(nonNullVars, ctx.typeDB);
      return invokeCalleeValue(ctx, stForCall, instr, effToStr, effRecv, [], loc);
    }
    // Any other detached prototype method (`Array.prototype.slice.call(x)`,
    // `String.prototype.trim.call(s)`, `Number.prototype.toFixed.call(n, 2)`,
    // `Function.prototype.bind.call(fn, thisArg)`):
    // run the receiver-typed built-in model with the explicit `this`.
    if (effThis && effCallee.methodName &&
        (effCallee.ownerType !== 'Function' ||
         effCallee.methodName === 'call' ||
         effCallee.methodName === 'apply' ||
         effCallee.methodName === 'bind')) {
      let dispatchThis = effThis;
      let fnCallMayThrow = false;
      if (effCallee.ownerType === 'Function' &&
          (effCallee.methodName === 'call' || effCallee.methodName === 'apply' || effCallee.methodName === 'bind')) {
        // ECMA-262 §20.2.3.1/.2/.3 step 2: If IsCallable(func) is false, throw TypeError.
        const tvList = D.disjunctVariants(dispatchThis);
        if (tvList.length > 0) {
          const callableVars = [];
          for (let ti = 0; ti < tvList.length; ti++) {
            const tv = tvList[ti];
            if (!tv || tv.kind === D.V.BOTTOM) continue;
            if (isNonCallableValue(state, tv)) {
              fnCallMayThrow = true;
              continue;
            }
            callableVars.push(tv);
          }
          if (callableVars.length === 0) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (fnCallMayThrow) {
            dispatchThis = callableVars.length === 1 ? callableVars[0] : D.joinMany(callableVars, ctx.typeDB);
          }
        }
      }
      if (dispatchThis.kind === D.V.OPAQUE && dispatchThis.jsonDecoded &&
          (!dispatchThis.typeName || dispatchThis.typeName === 'Object') &&
          (effCallee.ownerType === 'String' || effCallee.ownerType === 'Array' ||
           effCallee.ownerType === 'Number' || effCallee.ownerType === 'Boolean')) {
        dispatchThis = Object.freeze(Object.assign({}, dispatchThis, { typeName: effCallee.ownerType }));
      }
      const callThisReg = (instr && instr.thisArg != null && D.getReg(state, instr.thisArg) === effThis)
        ? instr.thisArg
        : ((instr && instr.methodName === 'call' &&
            Array.isArray(instr.args) && instr.args.length >= 1 &&
            !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
            !(instr.spreadAt && instr.spreadAt.length > 0) &&
            instr.args[0] != null && D.getReg(state, instr.args[0]) === effThis)
          ? instr.args[0]
          : null);
      const detachedInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: effCallee.methodName,
        thisArg: callThisReg,
        args: [],
        spreadAt: null,
      };
      // An Array method borrowed for an array-LIKE object
      // (`[].slice.call({0: x, length: 1})`) reads `length` and the
      // index properties: run the Array model on that view ONLY for
      // non-mutating methods. Mutating methods (push, pop, shift, unshift,
      // splice, reverse, sort, fill, copyWithin) must operate on the real
      // receiver so writes to index properties and `length` persist.
      const attachMayThrow = (r) => (r ? (fnCallMayThrow ? Object.assign({}, r, { mayThrow: true }) : r) : null);
      if (effCallee.ownerType === 'Array' && !ARRAY_MUTATING_METHODS.has(effCallee.methodName)) {
        const view = arrayLikeView(ctx, state, detachedInstr, dispatchThis, loc);
        if (view) {
          const vRes = applyBuiltinMethodCall(ctx, view.state, detachedInstr, view.value, effArgs, loc, effCallee);
          if (vRes && typeof vRes.then === 'function') {
            return vRes.then((r) => {
              if (r) return attachMayThrow(r);
              const bm = applyBuiltinMethodCall(ctx, state, detachedInstr, dispatchThis, effArgs, loc, effCallee);
              return (bm && typeof bm.then === 'function') ? bm.then(attachMayThrow) : attachMayThrow(bm);
            });
          }
          if (vRes) return attachMayThrow(vRes);
        }
      }
      if (effCallee.methodName === 'next' && (
          effCallee.ownerType === 'MapIterator' || effCallee.ownerType === 'SetIterator' ||
          effCallee.ownerType === 'ArrayIterator' || effCallee.ownerType === 'StringIterator' ||
          effCallee.ownerType === 'RegExpStringIterator' || effCallee.ownerType === 'Generator')) {
        const expBrand = effCallee.ownerType;
        const recvVars = D.disjunctVariants(dispatchThis);
        const isBadIterBrand = (rv) => {
          if (!rv || rv.kind === D.V.BOTTOM) return true;
          if (rv.kind === D.V.CONCRETE || rv.kind === D.V.INTERVAL || rv.kind === D.V.STR_PATTERN ||
              rv.kind === D.V.CLOSURE || rv.kind === D.V.BOUND_METHOD) return true;
          if (rv.kind === D.V.OBJECT && rv.objId) {
            const rc = D.overlayGetStruct(state.heap, rv.objId);
            if (!rc) return false;
            if (expBrand === 'Generator') return rc.kind !== 'Generator';
            if (rc.kind !== 'Iterator') return true;
            if (rc.typeName && rc.typeName !== 'Iterator' && rc.typeName !== expBrand) return true;
            return false;
          }
          if (rv.kind === D.V.OPAQUE && rv.typeName && rv.typeName !== 'Object' && rv.typeName !== 'Iterator' && rv.typeName !== expBrand) {
            return true;
          }
          return false;
        };
        if (recvVars.length > 0 && recvVars.every(isBadIterBrand)) {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
      }
      const bmRes = applyBuiltinMethodCall(ctx, state, detachedInstr, dispatchThis, effArgs, loc, effCallee);
      if (bmRes && typeof bmRes.then === 'function') return bmRes.then(attachMayThrow);
      if (bmRes) return attachMayThrow(bmRes);
    }
    return null;
  }

  // arrayLikeView — the Array an Array.prototype method sees when its
  // receiver is a plain object with a `length` and index properties.
  // Returns `{ state, value }` (a fresh Array holding the indexed
  // elements; exact when `length` is a known integer, otherwise a
  // widened one), or null when the receiver is not such an object —
  // real arrays, `arguments` and typed collections keep their own models.
  function arrayLikeView(ctx, state, instr, recv, loc) {
    const v = unwrapPromiseValue(recv);
    // A host list (`NodeList`, `HTMLCollection`, `FileList`): unknown
    // length, elements of the type the TypeDB says it iterates.
    if (v && v.kind === D.V.OPAQUE && v.typeName && v.typeName !== 'Array') {
      const elemType = iteratedElementTypeForValue(ctx, v);
      if (!elemType) return null;
      if (isLiveEmptyDomCollection(state, v)) {
        const emptyRes = allocArrayFromValues(ctx, state, instr, 'alv', [], 0, loc);
        return { state: emptyRes.state, value: emptyRes.ref };
      }
      let elem = D.opaque(v.assumptionIds || [], elemType, loc, v.labels);
      if ((v.typeName === 'NodeList' || v.typeName === 'HTMLCollection') &&
          typeof v.domCell === 'string' && v.domCell.startsWith('celchild:')) {
        elem = D.withDomCell(elem, v.domCell.replace(/\.(?:childNodes|children)$/, ''));
        if (v.domHtml) {
          elem = Object.freeze(Object.assign({}, elem, { domHtml: v.domHtml }));
        }
      } else if ((v.typeName === 'NodeList' || v.typeName === 'HTMLCollection') && v.domMainDoc === true) {
        elem = Object.freeze(Object.assign({}, elem, { domMainDoc: true }));
      }
      const hostRes = allocArrayFromValues(ctx, state, instr, 'alv', [elem], null, loc);
      return { state: hostRes.state, value: hostRes.ref };
    }
    if (!v || v.kind !== D.V.OBJECT || !v.objId) return null;
    const cell = D.overlayGet(state.heap, v.objId);
    if (!cell || !cell.fields ||
        (cell.kind !== 'Object' && cell.kind !== 'object' &&
         cell.kind !== 'Arguments' && cell.kind !== 'TypedArray')) {
      return null;
    }
    if (isArrayCell(v, cell) || cell.fields.length === undefined) return null;
    let bufAny = null;
    if (cell.kind === 'TypedArray' && cell.fields.buffer &&
        cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
      const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
      if (bc && bc.kind === 'ArrayBuffer') bufAny = D.cellMeta(bc, 'any') || null;
    }
    const lenV = cell.fields.length;
    const exact = (lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
      Number.isInteger(lenV.value) && lenV.value >= 0) ? lenV.value : null;
    const items = [];
    if (exact !== null) {
      for (let i = 0; i < exact; i++) {
        const fv = cell.fields[String(i)];
        if (fv !== undefined) {
          items.push(fv);
        } else if (cell.kind === 'TypedArray') {
          items.push(bufAny || D.cellMeta(cell, 'any') || D.concrete(0, 'number', loc));
        } else {
          items.push(D.concrete(undefined, undefined, loc));
        }
      }
    } else {
      let joined = bufAny;
      for (const k in cell.fields) {
        if (!/^\d+$/.test(k)) continue;
        joined = joined ? D.join(joined, cell.fields[k]) : cell.fields[k];
      }
      const dyn = D.cellMeta(cell, 'any') || D.cellMeta(cell, 'opaqueSource') || null;
      if (dyn) joined = joined ? D.join(joined, dyn) : dyn;
      if (joined) items.push(joined);
    }
    const res = allocArrayFromValues(ctx, state, instr, 'alv', items, exact, loc);
    return { state: res.state, value: res.ref };
  }

  return {
    objectToStringTagSingle,
    objectToStringTag,
    dispatchBuiltinBoundMethod,
    arrayLikeView,
  };
}

module.exports = Object.freeze({
  createBuiltinDispatch,
});
