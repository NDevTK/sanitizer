// transfer/eval-ops/instanceof.js — Prototype-chain and Proxy-aware `instanceof`
// evaluation (`evalProtoInstanceof`).
//
// Extracted from `src/transfer/eval-ops.js`. Strictly iterative; zero catch clauses.

'use strict';

const D = require('../../domain.js');
const { getFunctionById, classProtoParentId, intrinsicDefaultParentId } = require('../primitives.js');

function createInstanceof(deps) {
  const {
    hasOwn,
    dbType,
    unwrapPromiseValue,
    markMayThrow,
    markDefiniteThrow,
    builtinProtoChain,
    builtinProtoId,
    builtinInstanceTypeOfCtor,
    resolveProxyChain,
    invokeCalleeValue,
  } = deps;

  async function evalProtoInstanceof(ctx, state, objVal, ctorVal, loc, instr) {
    if (!state || !state.heap || !objVal || !ctorVal) return { state, value: null };
    const db = ctx ? ctx.typeDB : null;
    const ctorVars = D.disjunctVariants(unwrapPromiseValue(ctorVal));
    const objVars = D.disjunctVariants(unwrapPromiseValue(objVal));
    if (ctorVars.length === 0 || objVars.length === 0) return { state, value: null };
    // Expand any Proxy object variants via `resolveProxyChain(..., 'getPrototypeOf')`,
    // invoking live `getPrototypeOf` traps per ECMA-262 §7.3.20 / §10.5.1.
    const expandedObjs = [];
    let anyRevokedDefThrow = false;
    let anyTrapBottom = false;
    for (let oi = 0; oi < objVars.length; oi++) {
      const ov = objVars[oi];
      if (!ov || ov.kind === D.V.BOTTOM) continue;
      if (ov.kind === D.V.OBJECT && ov.objId) {
        const c = D.overlayGetStruct(state.heap, ov.objId);
        if (c && c.kind === 'Proxy') {
          const chain = resolveProxyChain(state, ov, 'getPrototypeOf');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            if (objVars.length === 1) {
              state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
              return { state, value: D.bottom(), threw: true };
            }
            anyRevokedDefThrow = true;
            state = markMayThrow(state);
            continue;
          }
          if (chain.revoked) state = markMayThrow(state);
          for (let ti = 0; ti < chain.traps.length; ti++) {
            const tr = chain.traps[ti];
            const r = await invokeCalleeValue(
              ctx, state, instr || { _id: 'proxy_io_gpo' }, tr.trap, tr.handler, [tr.target], loc
            );
            state = r.state;
            if (D.isDefiniteThrow(state)) {
              if (objVars.length === 1 && chain.traps.length === 1 && chain.targets.length === 0) {
                return { state, value: D.bottom(), threw: true };
              }
              continue;
            }
            if (!r.value || r.value.kind === D.V.BOTTOM) {
              anyTrapBottom = true;
              continue;
            }
            const pVars = D.disjunctVariants(r.value);
            if (pVars.length === 0) {
              anyTrapBottom = true;
            } else {
              for (let pi = 0; pi < pVars.length; pi++) {
                const pv = pVars[pi];
                if (!pv || pv.kind === D.V.BOTTOM) continue;
                expandedObjs.push({ ov: pv, isDirectProto: true });
              }
            }
          }
          for (let ti = 0; ti < chain.targets.length; ti++) {
            expandedObjs.push({ ov: chain.targets[ti], isDirectProto: false });
          }
          continue;
        }
      }
      expandedObjs.push({ ov, isDirectProto: false });
    }
    if (expandedObjs.length === 0) {
      if (anyRevokedDefThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom(), threw: true };
      }
      if (anyTrapBottom) {
        return { state, value: D.bottom() };
      }
    }
    const isPrimOpaque = (tn) => (
      tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol'
    );
    const isDefPrimVal = (v) => {
      if (!v) return false;
      if (v.kind === D.V.CONCRETE) {
        return v.value === null || (typeof v.value !== 'object' && typeof v.value !== 'function');
      }
      if (v.kind === D.V.ONE_OF) {
        return Array.isArray(v.values) && v.values.length > 0 &&
          v.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
      }
      if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
      if (v.kind === D.V.OPAQUE) {
        if (v.typeNames && v.typeNames.size > 1) {
          for (const tn of v.typeNames) {
            if (!isPrimOpaque(tn) && tn !== 'Undefined' && tn !== 'undefined' && tn !== 'Null' && tn !== 'null') {
              return false;
            }
          }
          return true;
        }
        return !!(v.typeName && (isPrimOpaque(v.typeName) ||
          v.typeName === 'Undefined' || v.typeName === 'undefined' ||
          v.typeName === 'Null' || v.typeName === 'null'));
      }
      return false;
    };
    const isDefObjVal = (v) => {
      if (!v) return false;
      if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) return true;
      if (v.kind === D.V.CONCRETE) return !!(v.value && (typeof v.value === 'object' || typeof v.value === 'function'));
      if (v.kind === D.V.OPAQUE && v.typeName && !(v.typeNames && v.typeNames.size > 1)) {
        return !isDefPrimVal(v);
      }
      return false;
    };
    const isDefNonCallableCtor = (cv) => {
      if (isDefPrimVal(cv)) return true;
      if (cv && cv.kind === D.V.OBJECT && cv.objId) {
        const c = D.overlayGet(state.heap, cv.objId);
        if (c && c.kind !== 'Class' && c.kind !== 'Proxy' && c.kind !== 'Function' &&
            !D.cellMeta(c, 'ctor') && !D.cellMeta(c, 'opaqueSource')) {
          return true;
        }
      }
      if (cv && cv.kind === D.V.OPAQUE && cv.typeName &&
          !(cv.typeNames && cv.typeNames.size > 1) && !cv.boundCall && db) {
        if (cv.typeName === 'Object' || cv.typeName === 'Function' ||
            cv.typeName === 'Window' || cv.typeName === 'NodeGlobal') {
          return false;
        }
        if (builtinInstanceTypeOfCtor(db, cv)) return false;
        const td = dbType(db, cv.typeName);
        if (td && !td.call && !td.construct) {
          return true;
        }
      }
      return false;
    };
    const evalPair = async (ov, cv, isDirectProto) => {
      let targetProto = null;
      let targetClass = null;
      let targetProtoExtra = null;
      let targetBuiltin = null;
      if (cv && cv.kind === D.V.CLOSURE && cv.fnCell) {
        const fnCell = D.overlayGetField(state.heap, cv.fnCell, 'prototype');
        if (fnCell && fnCell.fields && hasOwn(fnCell.fields, 'prototype')) {
          const customP = fnCell.fields.prototype;
          if (isDefPrimVal(customP)) {
            if (isDefPrimVal(ov)) return D.concrete(false, 'boolean', loc);
            if (isDefObjVal(ov)) return { __throwTypeError: true };
            return { __mayThrowAndFalse: true };
          }
          if (!customP || customP.kind !== D.V.OBJECT || !customP.objId) return null;
          const pc = D.overlayGetStruct(state.heap, customP.objId);
          if (pc && pc.kind === 'Proxy') return null;
          targetProto = customP.objId;
        } else {
          targetProto = cv.fnCell + ':proto';
        }
      } else if (cv && cv.kind === D.V.OBJECT && cv.objId) {
        const clsCell = D.overlayGetField(state.heap, cv.objId, 'prototype');
        if (clsCell && D.cellMeta(clsCell, 'ctor')) {
          targetClass = cv.objId;
          targetProto = cv.objId + ':proto';
          if (clsCell.fields && hasOwn(clsCell.fields, 'prototype')) {
            const cp = clsCell.fields.prototype;
            if (isDefPrimVal(cp)) {
              if (isDefPrimVal(ov)) return D.concrete(false, 'boolean', loc);
              if (isDefObjVal(ov)) return { __throwTypeError: true };
              return { __mayThrowAndFalse: true };
            }
            if (cp && cp.kind === D.V.OBJECT && cp.objId) targetProtoExtra = cp.objId;
          }
        } else {
          return null;
        }
      } else if (cv && cv.kind === D.V.OPAQUE && cv.typeName && db) {
        const instType = builtinInstanceTypeOfCtor(db, cv);
        if (!instType) return null;
        targetBuiltin = instType;
        targetProto = builtinProtoId(instType);
      } else {
        return null;
      }
      // Primitives (never `instanceof` anything) vs object-valued concrete literals (RegExp).
      if (ov.kind === D.V.CONCRETE) {
        if (ov.value && typeof ov.value === 'object') {
          const isRe = ov.typeName === 'RegExp' || ov.value instanceof RegExp ||
            typeof ov.value.pattern === 'string' || ov.value.value instanceof RegExp;
          if (isRe) {
            if (targetBuiltin) return D.concrete(targetBuiltin === 'RegExp' || targetBuiltin === 'Object', 'boolean', loc);
            return D.concrete(false, 'boolean', loc);
          }
          return null;
        }
        return D.concrete(false, 'boolean', loc);
      }
      if (ov.kind === D.V.ONE_OF || ov.kind === D.V.INTERVAL || ov.kind === D.V.STR_PATTERN) {
        return D.concrete(false, 'boolean', loc);
      }
      if (ov.kind === D.V.BOUND_METHOD) {
        const fnProtoCell = D.overlayGetStruct(state.heap, 'builtin:Function.prototype');
        const hasCustomFnProto = !!(fnProtoCell && (fnProtoCell.nullProto || fnProtoCell.protoUnknown || fnProtoCell.proto || (fnProtoCell.protos && fnProtoCell.protos.length > 0)));
        if (!hasCustomFnProto) {
          if (targetBuiltin) {
            return D.concrete(builtinProtoChain(db, 'Function').includes(targetBuiltin), 'boolean', loc);
          }
          return D.concrete(targetProto === 'builtin:Function.prototype' || targetProto === 'builtin:Object.prototype' ||
            targetProtoExtra === 'builtin:Function.prototype' || targetProtoExtra === 'builtin:Object.prototype', 'boolean', loc);
        }
      }
      if (ov.kind === D.V.CLOSURE) {
        const fc = ov.fnCell ? D.overlayGetStruct(state.heap, ov.fnCell) : null;
        const hasCustomFnProto = !!(fc && (fc.nullProto || fc.protoUnknown || fc.proto || (fc.protos && fc.protos.length > 0)));
        if (!hasCustomFnProto) {
          if (targetBuiltin) {
            const fn = ov.functionId && ctx && ctx.module ? getFunctionById(ctx.module, ov.functionId) : null;
            const effFnType = (fn && fn.isAsync && fn.isGenerator) ? 'AsyncGeneratorFunction'
              : (fn && fn.isGenerator) ? 'GeneratorFunction'
              : (fn && fn.isAsync) ? 'AsyncFunction'
              : 'Function';
            return D.concrete(builtinProtoChain(db, effFnType).includes(targetBuiltin), 'boolean', loc);
          }
          return D.concrete(false, 'boolean', loc);
        }
        // Fall through to the heap-cell prototype-chain walk below with `fc`.
      }
      if (ov.kind === D.V.OPAQUE && (ov.jsonDecoded || ov.jsonOrProto)) {
        if (!(ctx && ctx.opaque.metaMutated)) {
          // ECMA-262 §25.5.1: `JSON.parse(text)` (without reviver) yields only
          // JSON primitives, plain Objects (`Object.prototype`), or Arrays
          // (`Array.prototype`); `jsonOrProto` additionally admits Functions
          // (`Function.prototype`), never Date/RegExp/Map/Set/TypedArray/Buffer.
          const allowFn = !!ov.jsonOrProto && !ov.jsonDecoded;
          if (targetBuiltin) {
            if (targetBuiltin !== 'Object' && targetBuiltin !== 'Array' && (!allowFn || targetBuiltin !== 'Function')) {
              return D.concrete(false, 'boolean', loc);
            }
          } else if (targetProto &&
              targetProto !== 'builtin:Object.prototype' &&
              targetProto !== 'builtin:Array.prototype' &&
              (!allowFn || targetProto !== 'builtin:Function.prototype') &&
              (!targetProtoExtra || (targetProtoExtra !== 'builtin:Object.prototype' &&
                targetProtoExtra !== 'builtin:Array.prototype' &&
                (!allowFn || targetProtoExtra !== 'builtin:Function.prototype')))) {
            return D.concrete(false, 'boolean', loc);
          }
        } else if (!(ctx && ctx.opaque.jsonOrProtoMutated)) {
          const isJsonProtoBuiltin = (b) => b === 'Object' || b === 'Array' || b === 'Function' ||
            b === 'String' || b === 'Number' || b === 'Boolean';
          const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
            p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
          if (targetBuiltin && !isJsonProtoBuiltin(targetBuiltin)) {
            return D.concrete(false, 'boolean', loc);
          }
          if (!targetBuiltin && typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
              !isJsonBuiltinProtoId(targetProto) &&
              (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
            return D.concrete(false, 'boolean', loc);
          }
        }
      }
      if (ov.kind === D.V.OPAQUE && ov.typeName) {
        if (isPrimOpaque(ov.typeName)) return D.concrete(false, 'boolean', loc);
        if (targetBuiltin && db && dbType(db, ov.typeName)) {
          const ovTd = dbType(db, ov.typeName);
          const ovChain = (ovTd && (ovTd.call || ovTd.construct) && ov.typeName !== targetBuiltin)
            ? ['Function', 'Object']
            : builtinProtoChain(db, ov.typeName);
          if (ovChain.includes(targetBuiltin)) return D.concrete(true, 'boolean', loc);
          // If `targetBuiltin` is a subtype of `ov.typeName` (e.g. `HTMLElement instanceof HTMLFormElement`
          // or `Object instanceof FormData`), the concrete instance might be that subtype.
          if (ov.typeName === 'Object' || builtinProtoChain(db, targetBuiltin).includes(ov.typeName)) {
            return null;
          }
          return D.concrete(false, 'boolean', loc);
        }
        if (!targetBuiltin && db && dbType(db, ov.typeName) &&
            ov.typeName !== 'Object' && ov.typeName !== 'Function' &&
            !(ov.typeNames && ov.typeNames.size > 1) &&
            !(ctx && ctx.opaque && ctx.opaque.metaMutated) &&
            typeof targetProto === 'string' && !targetProto.startsWith('builtin:') &&
            (!targetProtoExtra || (typeof targetProtoExtra === 'string' && !targetProtoExtra.startsWith('builtin:')))) {
          // ECMA-262 §13.10.2 (OrdinaryHasInstance) + WebIDL §3.7.4:
          // A host / WebIDL / closed built-in opaque instance `ov` inherits only
          // along its intrinsic prototype chain (`ovChain` and any host subtype
          // prototypes). When neither `ov.domCell` nor any intrinsic prototype
          // has had its [[Prototype]] mutated (`!ctx.opaque.metaMutated`), and
          // `C.prototype` is a user-allocated prototype that does not itself
          // extend a host/non-Object prototype compatible with `ov.typeName`
          // (e.g. a custom element `class MyEl extends HTMLElement`), `ov instanceof C`
          // is provably `false`.
          const ovTd = dbType(db, ov.typeName);
          const ovChain = (ovTd && (ovTd.call || ovTd.construct))
            ? ['Function', 'Object']
            : builtinProtoChain(db, ov.typeName);
          let chainClean = true;
          if (ov.domCell) {
            const dc = D.overlayGetStruct(state.heap, ov.domCell);
            if (dc && (dc.nullProto || dc.protoUnknown || dc.proto || (dc.protos && dc.protos.length > 0))) {
              chainClean = false;
            }
          }
          const nonObjProtos = new Set();
          for (let ci = 0; ci < ovChain.length && chainClean; ci++) {
            const bpId = builtinProtoId(ovChain[ci]);
            if (!bpId) continue;
            if (ovChain[ci] !== 'Object') nonObjProtos.add(bpId);
            const bc = D.overlayGetStruct(state.heap, bpId);
            if (bc && (bc.nullProto || bc.protoUnknown || bc.proto || (bc.protos && bc.protos.length > 0))) {
              chainClean = false;
            }
          }
          const protoExtendsHost = (pid) => {
            if (!pid) return false;
            const seenP = new Set();
            const workP = [pid];
            while (workP.length > 0) {
              const curId = workP.pop();
              if (!curId || seenP.has(curId)) continue;
              seenP.add(curId);
              if (nonObjProtos.has(curId)) return true;
              if (typeof curId === 'string' && curId.startsWith('builtin:') && curId.endsWith('.prototype')) {
                const curType = curId.slice(8, -10);
                if (curType && curType !== 'Object' && builtinProtoChain(db, curType).includes(ov.typeName)) {
                  return true;
                }
                continue;
              }
              if (typeof curId === 'string' && curId.endsWith(':proto')) {
                const clsId = curId.slice(0, -6);
                const clsCell = D.overlayGetStruct(state.heap, clsId);
                if (clsCell && clsCell.kind === 'Class') {
                  const parentVal = D.cellMeta(clsCell, 'parent');
                  if (parentVal) {
                    const pVars = D.disjunctVariants(parentVal);
                    for (let pvi = 0; pvi < pVars.length; pvi++) {
                      const pv = pVars[pvi];
                      if (!pv || pv.kind === D.V.BOTTOM) continue;
                      if (pv.kind === D.V.CONCRETE && pv.value === null) continue;
                      if (pv.kind === D.V.OBJECT && pv.objId) {
                        const pCell = D.overlayGet(state.heap, pv.objId);
                        if (pCell && pCell.kind === 'Class') {
                          workP.push(pv.objId + ':proto');
                        } else if (pCell && pCell.fields && pCell.fields.prototype) {
                          const ppVars = D.disjunctVariants(pCell.fields.prototype);
                          for (let q = 0; q < ppVars.length; q++) {
                            const ppv = ppVars[q];
                            if (!ppv || ppv.kind === D.V.BOTTOM || (ppv.kind === D.V.CONCRETE && ppv.value === null)) continue;
                            if (ppv.kind === D.V.OBJECT && ppv.objId) workP.push(ppv.objId);
                            else return true;
                          }
                        } else {
                          workP.push(pv.objId + ':proto');
                        }
                      } else if (pv.kind === D.V.CLOSURE && pv.fnCell) {
                        const fCell = D.overlayGet(state.heap, pv.fnCell);
                        if (fCell && fCell.fields && fCell.fields.prototype) {
                          const ppVars = D.disjunctVariants(fCell.fields.prototype);
                          for (let q = 0; q < ppVars.length; q++) {
                            const ppv = ppVars[q];
                            if (!ppv || ppv.kind === D.V.BOTTOM || (ppv.kind === D.V.CONCRETE && ppv.value === null)) continue;
                            if (ppv.kind === D.V.OBJECT && ppv.objId) workP.push(ppv.objId);
                            else return true;
                          }
                        } else {
                          workP.push(pv.fnCell + ':proto');
                        }
                      } else {
                        const bn = builtinInstanceTypeOfCtor(db, pv);
                        if (!bn) return true;
                        if (bn !== 'Object') workP.push('builtin:' + bn + '.prototype');
                      }
                    }
                  }
                }
              }
              const pc = D.overlayGetStruct(state.heap, curId);
              if (!pc) {
                const cp = classProtoParentId(state, curId);
                if (typeof cp === 'string' && cp !== 'builtin:Object.prototype') workP.push(cp);
                continue;
              }
              if (pc.protoUnknown) return true;
              const ps = D.cellProtoIds(pc);
              if (ps.length === 0 && !pc.nullProto) {
                const cp = classProtoParentId(state, curId);
                if (typeof cp === 'string' && cp !== 'builtin:Object.prototype') workP.push(cp);
              }
              for (let pi = 0; pi < ps.length; pi++) {
                const nxt = ps[pi];
                if (typeof nxt === 'string' && nxt !== 'builtin:Object.prototype') {
                  workP.push(nxt);
                }
              }
            }
            return false;
          };
          if (chainClean && !protoExtendsHost(targetProto) && !protoExtendsHost(targetProtoExtra)) {
            return D.concrete(false, 'boolean', loc);
          }
        }
        return null;
      }
      if ((ov.kind === D.V.OBJECT && ov.objId) || (ov.kind === D.V.CLOSURE && ov.fnCell)) {
        const cellId = ov.kind === D.V.CLOSURE ? ov.fnCell : ov.objId;
        const isIntrinsicProto = typeof cellId === 'string' &&
          cellId.startsWith('builtin:') && cellId.endsWith('.prototype');
        const cell = D.overlayGetStruct(state.heap, cellId);
        if (!cell && !isDirectProto && !isIntrinsicProto) return null;
        let matched = false;
        let anyUnknown = false;
        if (!isDirectProto && cell && targetClass && Array.isArray(cell.classChain) && cell.classChain.includes(targetClass)) {
          matched = true;
        }
        const reachedBuiltins = [];
        let endsAtNull = isDirectProto ? true : !!(cell && cell.nullProto);
        if (!matched) {
          const seen = new Set();
          const seenProxyChain = new Set();
          let startIds = isDirectProto ? [cellId] : (cell ? D.cellProtoIds(cell) : []);
          if (!isDirectProto && isIntrinsicProto && startIds.length === 0 && !(cell && (cell.nullProto || cell.protoUnknown))) {
            const defP = intrinsicDefaultParentId(db, cellId);
            if (defP === null) endsAtNull = true;
            else if (typeof defP === 'string') startIds = [defP];
          }
          let multiProto = isDirectProto ? false : (startIds.length > 1 || (startIds.length > 0 && !!(cell && cell.nullProto)));
          const work = startIds.slice();
          const targetMatchesFnProto = !!(
            targetBuiltin === 'Object' || targetBuiltin === 'Function' ||
            targetProto === 'builtin:Object.prototype' || targetProto === 'builtin:Function.prototype' ||
            targetProtoExtra === 'builtin:Object.prototype' || targetProtoExtra === 'builtin:Function.prototype'
          );
          const isJsonProtoBuiltin = (b) => b === 'Object' || b === 'Array' || b === 'Function' ||
            b === 'String' || b === 'Number' || b === 'Boolean';
          const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
            p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
          // ECMA-262 §7.3.21: an unknown [[Prototype]] bounded by `protoOpaque`
          // (or returned by an intermediate Proxy's `getPrototypeOf` trap)
          // can only make `OrdinaryHasInstance(C, o)` true if some variant `pv`
          // can equal `C.prototype` or inherit from `C.prototype`.
          const checkProtoValue = (pv) => {
            if (!pv || pv.kind === D.V.BOTTOM) return;
            if (pv.kind === D.V.CONCRETE) {
              if (pv.value === null) { endsAtNull = true; return; }
              if (typeof pv.value !== 'object' && typeof pv.value !== 'function') return;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.ONE_OF) {
              if (Array.isArray(pv.values) && pv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) {
                if (pv.values.includes(null)) endsAtNull = true;
                return;
              }
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) return;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              multiProto = true;
              if (!seen.has(pv.objId)) work.push(pv.objId);
              return;
            }
            if (pv.kind === D.V.BOUND_METHOD) {
              if (targetMatchesFnProto) anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.CLOSURE) {
              if (pv.fnCell) {
                multiProto = true;
                if (!seen.has(pv.fnCell)) work.push(pv.fnCell);
              } else if (targetMatchesFnProto) {
                anyUnknown = true;
              }
              return;
            }
            if (pv.kind === D.V.OPAQUE) {
              const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
              if (tns && tns.size > 0) {
                let allPrim = true;
                for (const tn of tns) {
                  if (!isPrimOpaque(tn)) { allPrim = false; break; }
                }
                if (allPrim) return;
              }
              if (pv.typeName && !(pv.typeNames && pv.typeNames.size > 1)) {
                const pvTd = db ? dbType(db, pv.typeName) : null;
                if (pv.typeName === 'Function' || (pvTd && (pvTd.call || pvTd.construct))) {
                  if (targetMatchesFnProto) anyUnknown = true;
                  return;
                }
              }
              if (pv.jsonDecoded || pv.jsonOrProto) {
                if (!(ctx && ctx.opaque.metaMutated)) {
                  const allowExt = !!pv.jsonOrProto && !pv.jsonDecoded;
                  const okB = targetBuiltin
                    ? (allowExt ? isJsonProtoBuiltin(targetBuiltin) : (targetBuiltin === 'Object' || targetBuiltin === 'Array'))
                    : false;
                  const okP = (p) => allowExt ? isJsonBuiltinProtoId(p) : (p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype');
                  if (okB || (targetProto && okP(targetProto)) || (targetProtoExtra && okP(targetProtoExtra))) {
                    anyUnknown = true;
                  }
                  return;
                }
                if (!(ctx && ctx.opaque.jsonOrProtoMutated)) {
                  if (targetBuiltin && !isJsonProtoBuiltin(targetBuiltin)) return;
                  if (!targetBuiltin && typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
                      !isJsonBuiltinProtoId(targetProto) &&
                      (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
                    return;
                  }
                }
              }
            }
            anyUnknown = true;
          };
          const checkProtoOpaque = (fullCell) => {
            const po = D.cellMeta(fullCell, 'protoOpaque');
            if (!po || po.kind === D.V.BOTTOM) { anyUnknown = true; return; }
            const pvs = D.disjunctVariants(po);
            for (let pi = 0; pi < pvs.length && !anyUnknown; pi++) {
              checkProtoValue(pvs[pi]);
            }
          };
          if (!isDirectProto && cell && cell.protoUnknown) {
            const fullRoot = D.overlayGet(state.heap, cellId);
            checkProtoOpaque(fullRoot || cell);
          }
          while (work.length > 0) {
            const cur = work.pop();
            if (typeof cur !== 'string' || seen.has(cur)) continue;
            seen.add(cur);
            if (cur === targetProto || (targetProtoExtra && cur === targetProtoExtra)) {
              matched = true;
              if (!multiProto) break;
              continue;
            }
            if (cur.startsWith('builtin:') && cur.endsWith('.prototype')) {
              const bt = cur.slice('builtin:'.length, -'.prototype'.length);
              if (bt) reachedBuiltins.push(bt);
            }
            const pc = D.overlayGetStruct(state.heap, cur);
            if (!pc) {
              const ip = intrinsicDefaultParentId(db, cur);
              if (ip === null) { endsAtNull = true; continue; }
              if (typeof ip === 'string') {
                if (!seen.has(ip)) work.push(ip);
                continue;
              }
              const pp = classProtoParentId(state, cur);
              if (pp !== undefined) {
                if (pp === null) endsAtNull = true;
                else if (!seen.has(pp)) work.push(pp);
                continue;
              }
              if (!cur.startsWith('builtin:') && !cur.endsWith(':proto')) anyUnknown = true;
              continue;
            }
            if (pc.kind === 'Proxy') {
              // ECMA-262 §7.3.21 + §10.5.1: OrdinaryHasInstance advances past a
              // Proxy link in the [[Prototype]] chain by invoking its
              // [[GetPrototypeOf]] trap (or forwarding to [[ProxyTarget]]).
              if (seenProxyChain.has(cur)) continue;
              seenProxyChain.add(cur);
              const pChain = resolveProxyChain(state, D.objectRef(cur, 'Object', loc), 'getPrototypeOf');
              if (pChain.revoked) state = markMayThrow(state);
              if (pChain.traps.length === 0 && pChain.targets.length === 0) {
                if (!pChain.revoked) anyUnknown = true;
                continue;
              }
              if (pChain.traps.length + pChain.targets.length > 1) multiProto = true;
              for (let ti = 0; ti < pChain.traps.length; ti++) {
                const tr = pChain.traps[ti];
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                state = r.state;
                if (!r.value || r.value.kind === D.V.BOTTOM) continue;
                const rVars = D.disjunctVariants(r.value);
                if (rVars.length > 1) multiProto = true;
                for (let pi = 0; pi < rVars.length; pi++) checkProtoValue(rVars[pi]);
              }
              for (let ti = 0; ti < pChain.targets.length; ti++) {
                const pt = pChain.targets[ti];
                if (pt && pt.kind === D.V.OBJECT && pt.objId) {
                  const ptCell = D.overlayGetStruct(state.heap, pt.objId);
                  if (ptCell) {
                    if (ptCell.protoUnknown) {
                      const fullPt = D.overlayGet(state.heap, pt.objId);
                      checkProtoOpaque(fullPt || ptCell);
                    }
                    if (ptCell.nullProto && pt.objId !== 'builtin:Object.prototype') endsAtNull = true;
                    const ptNext = D.cellProtoIds(ptCell);
                    if (ptNext.length > 0) {
                      for (let ni = 0; ni < ptNext.length; ni++) {
                        if (!seen.has(ptNext[ni])) work.push(ptNext[ni]);
                      }
                    } else if (!ptCell.nullProto && pt.objId !== 'builtin:Object.prototype') {
                      const impBt = (ptCell.kind === 'array' || ptCell.kind === 'Array') ? 'Array'
                        : (ptCell.kind === 'Class' ? 'Function' : (ptCell.typeName || ptCell.kind));
                      const impPid = (impBt && impBt !== 'Object' && impBt !== 'object' && db && dbType(db, impBt))
                        ? builtinProtoId(impBt) : 'builtin:Object.prototype';
                      if (impPid && !seen.has(impPid)) work.push(impPid);
                    }
                  } else {
                    anyUnknown = true;
                  }
                } else {
                  checkProtoValue(pt);
                }
              }
              continue;
            }
            if (pc.protoUnknown) {
              const fullPc = D.overlayGet(state.heap, cur);
              checkProtoOpaque(fullPc || pc);
            }
            if (pc.nullProto && cur !== 'builtin:Object.prototype') endsAtNull = true;
            const nextIds = D.cellProtoIds(pc);
            if (nextIds.length > 0) {
              for (let ni = 0; ni < nextIds.length; ni++) {
                if (!seen.has(nextIds[ni])) work.push(nextIds[ni]);
              }
            } else if (!pc.nullProto && cur !== 'builtin:Object.prototype') {
              const ip = intrinsicDefaultParentId(db, cur);
              if (ip === null) {
                endsAtNull = true;
              } else if (typeof ip === 'string') {
                if (!seen.has(ip)) work.push(ip);
              } else {
                const pp = classProtoParentId(state, cur);
                if (pp === null) endsAtNull = true;
                else if (typeof pp === 'string' && !seen.has(pp)) work.push(pp);
                else if (pc.kind && pc.kind !== 'Object' && pc.kind !== 'object') {
                  const impBt = (pc.kind === 'array' || pc.kind === 'Array') ? 'Array'
                    : (pc.kind === 'Class' ? 'Function' : (pc.typeName || pc.kind));
                  if (impBt && db && dbType(db, impBt)) {
                    const impPid = builtinProtoId(impBt);
                    if (impPid && !seen.has(impPid)) work.push(impPid);
                  }
                } else if (isDirectProto && !cur.startsWith('builtin:')) {
                  if (!seen.has('builtin:Object.prototype')) work.push('builtin:Object.prototype');
                }
              }
            }
          }
          if (matched && multiProto) anyUnknown = true;
        }
        if (!matched && !anyUnknown && targetBuiltin && db) {
          for (let bi = 0; bi < reachedBuiltins.length; bi++) {
            if (builtinProtoChain(db, reachedBuiltins[bi]).includes(targetBuiltin)) {
              matched = true;
              break;
            }
          }
          if (!matched && !endsAtNull && !isIntrinsicProto && !isDirectProto && cell) {
            const effType = ov.kind === D.V.CLOSURE
              ? 'Function'
              : ((cell.kind === 'array' || cell.kind === 'Array')
                ? 'Array'
                : (cell.kind === 'Class' ? 'Function' : (ov.typeName || cell.typeName || 'Object')));
            if (builtinProtoChain(db, effType).includes(targetBuiltin)) {
              matched = true;
            }
          }
        }
        if (anyUnknown) return null;
        return D.concrete(matched, 'boolean', loc);
      }
      return null;
    };
    let acc = null;
    let anyThrowCtor = false;
    let anyUnknown = false;
    for (let oi = 0; oi < expandedObjs.length; oi++) {
      const entry = expandedObjs[oi];
      for (let ci = 0; ci < ctorVars.length; ci++) {
        const cv = ctorVars[ci];
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        if (isDefNonCallableCtor(cv)) {
          anyThrowCtor = true;
          continue;
        }
        const r = await evalPair(entry.ov, cv, entry.isDirectProto);
        if (!r) { anyUnknown = true; break; }
        if (r.__throwTypeError) {
          anyThrowCtor = true;
          continue;
        }
        if (r.__mayThrowAndFalse) {
          anyThrowCtor = true;
          const fv = D.concrete(false, 'boolean', loc);
          acc = acc ? D.join(acc, fv) : fv;
          continue;
        }
        acc = acc ? D.join(acc, r) : r;
      }
      if (anyUnknown) break;
    }
    if (anyUnknown) {
      if (anyThrowCtor) state = markMayThrow(state);
      return { state, value: null };
    }
    if (anyThrowCtor) {
      if (!acc) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom(), threw: true };
      }
      state = markMayThrow(state);
    }
    return { state, value: acc };
  }

  return {
    evalProtoInstanceof,
  };
}

module.exports = Object.freeze({ createInstanceof });
