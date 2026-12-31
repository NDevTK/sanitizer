// transfer/props/get-index.js — computed index lookup (obj[key]), dense
// array / string / Map / Set / TypedArray indexing, and prototype-chain
// dynamic key matching.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const BOUNDS = require('../../bounds.js');
const { OP } = require('../../ir.js');
const { REASONS } = require('../../assumptions.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const {
  FN_PROTO_KEYS,
  KNOWN_BUILTIN_CTOR_PROPS,
  KNOWN_PRIM_PROTO_PROPS,
  PRIMITIVE_OPAQUE_TYPES,
  boundMethodCellKey,
  builtinProtoHasOpaqueMeta,
  builtinProtoHasUnknown,
  computePropTamperSig,
  cwKeyCouldMatchProp,
  exactStrKey,
  isDefinitelyNullishVariant,
  keyDisjointFromPattern,
  narrowComputedWriteForKey,
  numericKeyCouldMatchProp,
  opaqueWriteKeysDisjoint,
  protoRefTypeName,
  replayHeapReadLog,
  strPatternMatches,
  strPatternOfKey,
  tagSpecialFieldImplicitKey,
} = require('./helpers.js');
const {
  JSON_CALLABLE_KIND,
  NON_CALLABLE_JSON_OR_PROTO_TYPES,
  jsonPropCallableKindsMask,
  jsonPropCallableMayMatchKey,
  narrowJsonOrProtoCallableVal,
  protoCellHasNoExoticStringProto,
  protoCellStaysInJsonClosure,
  valueMayBeCallable,
  valueMayContainExoticStringProto,
  valueStaysInJsonClosure,
} = require('./json-closure.js');
const { tagProtoPollutionRead } = require('./proto-provenance.js');
const { createGetIndexOpaque } = require('./get-index-opaque.js');

const OBJECT_PROTO_METHOD_KEYS = Object.freeze(
  D.OBJECT_PROTO_KEYS.filter(k => k !== 'constructor' && k !== '__proto__')
);
const ARRAY_PROTO_METHOD_KEYS = Object.freeze(
  Object.getOwnPropertyNames(Array.prototype).filter(
    k => k !== 'length' && k !== 'constructor' && typeof Array.prototype[k] === 'function'
  )
);

function createGetIndex(deps, hooks) {
  const {
    accessorClosures, allocArrayFromValues, coerceObjectToPrimitive, collectMapEntries, collectSetElements, dbType, extractStringCandidates, getFunctionById, hasOwn, instrLoc, invokeAccessor, invokeCalleeValue, markDefiniteThrow, markMayThrow, mergeLabelSets, receiverNullishThrowKind, resolveProxyChain, unwrapPromiseValue
  } = deps;
  const {
    PROMISE_METHODS, applyGetProp, attachViaIfFlowCarrier, builtinCtorValue, builtinProtoId, closureDefaultProtoId, ctorGlobalProtoStart, dynamicProtoChainIds, flushDirectIndexOut, highestNumericKey, inBoundsSetMatchesToken, indexKeyCouldBeSymbol, isDefinitelyNumberVal, isKeyInBoundsForDenseArray, lookupFnCellCustomProto, primitiveWrapperType, propLookupForVariant, protoOpaqueReadValue, pushProtoChainIndexMatches, resolveDynRef, resolveOwnKeyRefToken, resolveSummaryArrRegToken, toProxyTrapKey
  } = hooks;

  const { lookupOpaqueIndex } = createGetIndexOpaque(deps, {
    builtinCtorValue, builtinProtoId, ctorGlobalProtoStart, dynamicProtoChainIds,
    flushDirectIndexOut, inBoundsSetMatchesToken, indexKeyCouldBeSymbol,
    isDefinitelyNumberVal, keyCouldBeSpecial, keyMatchesSpecialOnlyCoerced,
    primIndexLookup, propLookupForVariant, protoOpaqueReadValue,
    pushProtoChainIndexMatches, resolveOwnKeyRefToken, resolveSummaryArrRegToken,
  });

  function getMultiUseRegSet(fn) {
    if (!fn || !fn.cfg || !fn.cfg.blocks) return null;
    if (fn._multiUseRegSet !== undefined) return fn._multiUseRegSet;
    const counts = new Map();
    const bump = (r) => {
      if (typeof r === 'string' && r.length > 1 && r.charCodeAt(0) === 37) {
        counts.set(r, (counts.get(r) || 0) + 1);
      }
    };
    const scanObj = (obj, skipDest) => {
      if (!obj || typeof obj !== 'object') return;
      for (const k in obj) {
        if (skipDest && k === 'dest') continue;
        const v = obj[k];
        if (typeof v === 'string') {
          bump(v);
        } else if (Array.isArray(v)) {
          for (let i = 0; i < v.length; i++) {
            const it = v[i];
            if (typeof it === 'string') bump(it);
            else if (it && typeof it === 'object') {
              if (typeof it.value === 'string') bump(it.value);
              if (typeof it.key === 'string') bump(it.key);
            }
          }
        }
      }
    };
    const blocks = fn.cfg.blocks;
    const iter = (blocks instanceof Map) ? blocks.values() : Object.values(blocks);
    for (const blk of iter) {
      if (!blk) continue;
      if (Array.isArray(blk.instructions)) {
        for (let i = 0; i < blk.instructions.length; i++) {
          scanObj(blk.instructions[i], true);
        }
      }
      if (blk.terminator) scanObj(blk.terminator, false);
    }
    const multi = new Set();
    for (const [r, c] of counts) {
      if (c >= 2) multi.add(r);
    }
    fn._multiUseRegSet = multi;
    return multi;
  }

  function applyGetIndex(ctx, state, instr, noSplit) {
    const _outerIdxDedup = ctx && ctx.step ? ctx.step.idxProtoDedup : null;
    if (!_outerIdxDedup) return applyGetIndexInner(ctx, state, instr, noSplit);
    ctx.step.idxProtoDedup = null;
    const res = applyGetIndexInner(ctx, state, instr, noSplit);
    if (res && typeof res.then === 'function') {
      return res.then(
        (v) => { ctx.step.idxProtoDedup = _outerIdxDedup; return v; },
        (e) => { ctx.step.idxProtoDedup = _outerIdxDedup; throw e; }
      );
    }
    ctx.step.idxProtoDedup = _outerIdxDedup;
    return res;
  }

  function applyGetIndexInner(ctx, state, instr, noSplit) {
    const loc = instrLoc(ctx, instr);
    const obj = D.getReg(state, instr.object);
    const key = D.getReg(state, instr.key);
    if (!obj || obj.kind === D.V.BOTTOM || !key || key.kind === D.V.BOTTOM) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (key && ((key.kind === D.V.OBJECT && key.objId) ||
        (key.kind === D.V.DISJUNCT && D.disjunctVariants(key).some(v => v && v.kind === D.V.OBJECT && v.objId)))) {
      const kr = coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
      if (kr && typeof kr.then === 'function') {
        return kr.then((r) => applyGetIndexPostCoerce(ctx, r.state, instr, noSplit, obj, (r.value && r.value !== key) ? r.value : key, loc));
      }
      return applyGetIndexPostCoerce(ctx, kr.state, instr, noSplit, obj, (kr.value && kr.value !== key) ? kr.value : key, loc);
    }
    return applyGetIndexPostCoerce(ctx, state, instr, noSplit, obj, key, loc);
  }

  function applyGetIndexPostCoerce(ctx, state, instr, noSplit, obj, key, loc) {
    if (instr.superProp && key) {
      const isSymKey = !!(key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
      const keyCands = isSymKey
        ? [key.symbolName || 'any']
        : extractStringCandidates(key);
      if (keyCands.length > 0) {
        return (async () => {
          let joined = null;
          let curSt = state;
          for (const ks of keyCands) {
            const subInstr = {
              op: OP.GET_PROP,
              dest: instr.dest,
              object: instr.object,
              propName: ks,
              propKind: isSymKey ? 'symbol' : undefined,
              superProp: true,
              superFallbackThis: instr.superFallbackThis,
              superIsProtoObj: instr.superIsProtoObj,
              _id: instr._id,
            };
            curSt = await applyGetProp(ctx, curSt, subInstr);
            const v = D.getReg(curSt, instr.dest);
            if (v && v.kind !== D.V.BOTTOM) joined = joined ? D.join(joined, v) : v;
          }
          return D.setReg(curSt, instr.dest, joined || D.concrete(undefined, undefined, loc));
        })();
      }
    }
    const keyIsPromiseMethod = key && key.kind === D.V.CONCRETE &&
      typeof key.value === 'string' && PROMISE_METHODS.has(key.value);
    if (obj && !keyIsPromiseMethod) {
      obj = unwrapPromiseValue(obj);
    }
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    let dynEntry = null;
    let dynKeyHit = null;
    let pendingDynHit = null;
    if (!instr.superProp && state.dynIdx) {
      const oRef = resolveDynRef(ctx, state, instr.object);
      const kRef = resolveDynRef(ctx, state, instr.key);
      if (oRef && kRef) {
        const dk = oRef.key + '\0' + kRef.key;
        if (hasOwn(state.dynIdx, dk)) {
          dynEntry = state.dynIdx[dk];
          dynKeyHit = dk;
          if (ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(dk)) {
            if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
            ctx.walk.entryDynIdxHitKeys.add(dk);
          }
          // `ctx.opaque.metaMutated` / `integrityMutated` / `jsonOrProtoMutated`
          // are flow-insensitive and may have flipped after the entry was made.
          if (dynEntry.coveredObjIds) {
            const hasJsonCov = dynEntry.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1;
            const hasJpCov = dynEntry.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1;
            if ((hasJsonCov || hasJpCov) && (
                ctx.opaque.metaMutated ||
                (hasJpCov && ctx.opaque.jsonOrProtoMutated) ||
                (ctx.opaque.integrityMutated && dynEntry.objIds && dynEntry.objIds.indexOf('@opaqueWrite') !== -1))) {
              dynEntry = null;
              dynKeyHit = null;
            }
          }
        }
        if (dynEntry) {
          if (!dynEntry.partial) {
            let hitVal = dynEntry.val;
            if (hitVal && hitVal.kind !== D.V.BOTTOM && key && key.kind !== D.V.BOTTOM) {
              const isExclImp = (vv) => !!(vv && vv.implicitProtoKey && D.keyValueExcludesProp(key, vv.implicitProtoKey));
              if (hitVal.kind === D.V.DISJUNCT && Array.isArray(hitVal.variants)) {
                let dropped = false;
                const kept = [];
                for (let vi = 0; vi < hitVal.variants.length; vi++) {
                  const vv = hitVal.variants[vi];
                  if (isExclImp(vv)) dropped = true;
                  else kept.push(vv);
                }
                if (dropped) {
                  hitVal = kept.length === 0 ? D.bottom() : (kept.length === 1 ? kept[0] : D.disjunct(kept, hitVal.provenance));
                }
              } else if (isExclImp(hitVal)) {
                hitVal = D.bottom();
              }
            }
            let hitSt = D.setReg(state, instr.dest, hitVal);
            if (instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
              hitSt = D.addDynIdxSameValReg(hitSt, dk, instr.dest);
            }
            const needsSpSplit = !noSplit && ctx && ctx.step.callSplitStates == null &&
              key && key.kind !== D.V.CONCRETE &&
              hitVal && hitVal.kind === D.V.DISJUNCT && Array.isArray(hitVal.variants) && hitVal.variants.length >= 2 &&
              hitVal.variants.some(vv => vv && (vv.implicitProtoKey === '__proto__' || vv.implicitProtoKey === 'constructor' || vv.implicitProtoKey === 'prototype') &&
                cwKeyCouldMatchProp(key, vv.implicitProtoKey));
            if (needsSpSplit) {
              pendingDynHit = hitSt;
            } else {
              return hitSt;
            }
          }
        }
      }
    }
    // ECMA-262 §10.1.8.1 / §23.1.3.23: when reading `arr[arr.length - 1]` (or
    // correlated `o[k][o[k].length - 1]`) and `state.denseRel.tail` soundly
    // tracks the exact last element with no intervening mutation, return it
    // directly while logging heap/prototype reads for summary-cache soundness.
    let activeTailEntry = null;
    if (!instr.superProp && state.denseRel && state.denseRel.tail &&
        typeof instr.object === 'string' && obj && obj.kind !== D.V.BOTTOM &&
        resolveSelfLengthDelta(ctx, state, instr) === -1) {
      let tailEntry = null;
      const rTailKey = 'r:' + instr.object;
      if (hasOwn(state.denseRel.tail, rTailKey)) {
        tailEntry = state.denseRel.tail[rTailKey];
      } else if (state.dynIdx) {
        for (const dk in state.dynIdx) {
          const de = state.dynIdx[dk];
          if (!de || de.partial) continue;
          if (de.aliasReg !== instr.object &&
              (!Array.isArray(de.sameValRegs) || de.sameValRegs.indexOf(instr.object) === -1)) {
            continue;
          }
          const dTailKey = 'd:' + dk;
          if (hasOwn(state.denseRel.tail, dTailKey)) {
            tailEntry = state.denseRel.tail[dTailKey];
            break;
          }
        }
      }
      if (tailEntry && tailEntry.val && tailEntry.val.kind !== D.V.BOTTOM) {
        activeTailEntry = tailEntry;
        const oVars = D.disjunctVariants(obj);
        let allSafeArr = oVars.length > 0;
        let arrCount = 0;
        if (allSafeArr && state.heap) {
          D.overlayGet(state.heap, 'builtin:Array.prototype');
          D.overlayGet(state.heap, 'builtin:Object.prototype');
          for (let vi = 0; vi < oVars.length; vi++) {
            const ov = oVars[vi];
            if (!ov || ov.kind === D.V.BOTTOM) continue;
            if (ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
            if (ov.kind !== D.V.OBJECT || !ov.objId) { allSafeArr = false; break; }
            if (tailEntry.watchIds.indexOf(ov.objId) === -1) { allSafeArr = false; break; }
            const oc = D.overlayGet(state.heap, ov.objId);
            if (!D.isSafeArrayTailCell(state.heap, oc, ov.objId)) {
              allSafeArr = false;
              break;
            }
            arrCount++;
          }
        } else {
          allSafeArr = false;
        }
        if (allSafeArr && arrCount > 0) {
          return D.setReg(state, instr.dest, tailEntry.val);
        }
      }
    }
    // ECMA-262 §10.1.8.1: when reading `arr[idx - 1]` on an unmutated ordinary
    // Array and `state.denseRel.prevElem` soundly tracks `arr[idx - 1]` from
    // `idx_next = idx + 1`, return the tracked element directly while logging
    // heap/prototype reads for summary-cache soundness.
    if (!instr.superProp && state.denseRel && state.denseRel.prevElem &&
        typeof instr.key === 'string' && obj && obj.kind === D.V.OBJECT && obj.objId) {
      const curFnPe = (ctx && ctx.module && ctx.step.currentFnId != null)
        ? getFunctionById(ctx.module, ctx.step.currentFnId)
        : null;
      const defsPe = curFnPe && curFnPe._defs;
      const keyDefPe = defsPe ? defsPe.get(instr.key) : null;
      if (keyDefPe && keyDefPe.op === OP.BINOP && keyDefPe.operator === '-' &&
          typeof keyDefPe.left === 'string' && typeof keyDefPe.right === 'string') {
        const rhsV = D.getReg(state, keyDefPe.right);
        if (rhsV && rhsV.kind === D.V.CONCRETE && rhsV.value === 1) {
          const baseIdxReg = keyDefPe.left;
          const peKey = obj.objId + '\0' + baseIdxReg;
          const peEntry = hasOwn(state.denseRel.prevElem, peKey) ? state.denseRel.prevElem[peKey] : null;
          if (peEntry && peEntry.val && peEntry.val.kind !== D.V.BOTTOM &&
              D.isPositiveNumVal(D.getReg(state, baseIdxReg)) && state.heap) {
            D.overlayGet(state.heap, 'builtin:Array.prototype');
            D.overlayGet(state.heap, 'builtin:Object.prototype');
            const ocPe = D.overlayGet(state.heap, obj.objId);
            if (D.isSafeArrayElemCell(state.heap, ocPe, obj.objId)) {
              return D.setReg(state, instr.dest, peEntry.val);
            }
          }
        }
      }
    }
    const splitDisjunctSpecialReceiver = (baseSt, spKeyStr) => {
      if (spKeyStr !== 'constructor' && spKeyStr !== '__proto__' && spKeyStr !== 'prototype') return null;
      const curObj = D.getReg(baseSt, instr.object);
      if (!curObj || curObj.kind !== D.V.DISJUNCT ||
          !Array.isArray(curObj.variants) || curObj.variants.length < 2) {
        return null;
      }
      const curFn = (ctx && ctx.module && ctx.step.currentFnId != null)
        ? getFunctionById(ctx.module, ctx.step.currentFnId)
        : null;
      const multiSet = getMultiUseRegSet(curFn);
      if (!multiSet || !multiSet.has(instr.object)) return null;
      const protoMutatedFor = (protoId) => {
        const pc = baseSt.heap ? D.overlayGet(baseSt.heap, protoId) : null;
        if (!pc) return false;
        if (pc.fields && pc.fields[spKeyStr] !== undefined) return true;
        if (spKeyStr === '__proto__' && protoId === 'builtin:Object.prototype') {
          // ECMA-262 §10.4.7.1 / §B.2.2.1.2: ordinary `Object.prototype[k] = v`
          // invokes the immutable-prototype `__proto__` setter and cannot create
          // an own `'__proto__'` data property unless `definedOwnProto` or deleted.
          if (D.cellMeta(pc, 'definedOwnProto')) return true;
        } else if (D.cellMeta(pc, 'computedWrite') &&
            cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), spKeyStr)) {
          return true;
        }
        if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasDeletedProp')) return true;
        return false;
      };
      const opMut = protoMutatedFor('builtin:Object.prototype');
      const apMut = spKeyStr === 'constructor' ? protoMutatedFor('builtin:Array.prototype') : opMut;
      const fpMut = spKeyStr === 'constructor' ? protoMutatedFor('builtin:Function.prototype') : opMut;
      const buckets = new Map();
      let hasIntact = false;
      let sawNullish = false;
      for (let vi = 0; vi < curObj.variants.length; vi++) {
        const v = curObj.variants[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) {
          // Nullish receivers always throw TypeError on property access and
          // cannot produce a normal value (`mayThrow` is set below / on line 173).
          sawNullish = true;
          continue;
        }
        let bKey = 'other';
        if (v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(baseSt.heap, v.objId);
          const hasOwnField = !!(cell && cell.fields && cell.fields[spKeyStr] !== undefined);
          const hasOpaqueSrc = !!(cell && D.cellMeta(cell, 'opaqueSource'));
          const isArrLike = !!(cell && (cell.kind === 'Array' || cell.kind === 'TypedArray' || cell.kind === 'Arguments'));
          const hasNonIdxAny = !!(cell && !isArrLike && D.cellMeta(cell, 'any'));
          const isBuiltinId = v.objId.startsWith('builtin:');
          const hasCustomProto = !!(cell && (
            cell.protoUnknown ||
            (cell.nullProto && v.objId !== 'builtin:Object.prototype') ||
            (!isBuiltinId && D.cellProtos(cell).length > 0) ||
            (isBuiltinId && v.objId !== 'builtin:Object.prototype' &&
              D.cellProtos(cell).some(p => p !== 'builtin:Object.prototype'))
          ));
          // ECMA-262 §10.1.9.1 / §B.2.2.1.2: ordinary `o[k] = v` (`computedWrite`)
          // cannot create an own `'__proto__'` data property on an object that
          // inherits the intact `Object.prototype.__proto__` accessor (it invokes
          // the setter, which is tracked by `hasCustomProto` above).
          const hasMatchCw = !!(cell && (
            (spKeyStr === '__proto__' && !hasCustomProto && !opMut)
              ? D.cellMeta(cell, 'definedOwnProto')
              : (D.cellMeta(cell, 'computedWrite') &&
                  cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), spKeyStr))
          ));
          const bk = (cell && cell.kind === 'Array') || v.typeName === 'Array' ? 'Array'
            : ((cell && cell.kind === 'Function') ? 'Function' : 'Object');
          const inheritedMut = isBuiltinId
            ? (spKeyStr === 'prototype' || spKeyStr === '__proto__' ? opMut : false)
            : (bk === 'Array' ? apMut : (bk === 'Function' ? fpMut : opMut));
          if (!hasOwnField && !hasMatchCw && !hasOpaqueSrc && !hasNonIdxAny && !hasCustomProto && !inheritedMut) {
            if (spKeyStr === 'prototype' && bk !== 'Function') {
              bKey = 'intact:nonFn';
            } else if (isBuiltinId) {
              bKey = 'intact:' + v.objId;
            } else {
              bKey = 'intact:' + bk;
            }
            hasIntact = true;
          } else {
            bKey = 'custom';
          }
        }
        let arr = buckets.get(bKey);
        if (!arr) { arr = []; buckets.set(bKey, arr); }
        arr.push(v);
      }
      if (!hasIntact || buckets.size < 2 || buckets.size > 4) return null;
      const frozenBase = D.freezeState(sawNullish ? markMayThrow(baseSt) : baseSt);
      const bucketList = Array.from(buckets.values());
      const outSplits = [];
      for (let bi = 0; bi < bucketList.length; bi++) {
        const bVars = bucketList[bi];
        const bVal = bVars.length === 1 ? bVars[0] : D.disjunct(bVars, loc);
        const bSt = D.refineReg(frozenBase, instr.object, bVal);
        const res = applyGetIndex(ctx, bSt, instr, true);
        if (res && typeof res.then === 'function') {
          return (async () => {
            outSplits.push(await res);
            for (let bj = bi + 1; bj < bucketList.length; bj++) {
              const bv2 = bucketList[bj];
              const v2 = bv2.length === 1 ? bv2[0] : D.disjunct(bv2, loc);
              const s2 = D.refineReg(frozenBase, instr.object, v2);
              outSplits.push(await applyGetIndex(ctx, s2, instr, true));
            }
            return outSplits.length >= 2 ? outSplits : null;
          })();
        }
        outSplits.push(res);
      }
      return outSplits.length >= 2 ? outSplits : null;
    };
    // ECMA-262 §14.7.5.9 (EnumerateObjectProperties) + §B.2.2.1.2 (`__proto__`
    // setter on `Object.prototype`): intrinsic `Object.prototype.__proto__`,
    // `*.prototype.constructor`, and `Function.prototype` are non-enumerable.
    // When `key` is proven to be an enumerable property name of `instr.object`
    // (`ownKeyOf` or `forInOf`) and is narrowed to `'__proto__'`, `'constructor'`,
    // or `'prototype'`, drop any `ObjectRef` receiver variant that definitely
    // cannot yield an enumerable property of that name.
    const canCellHaveOwnEnumSpecialKey = (st, cell, objId, sk) => {
      if (!cell) {
        if (typeof objId === 'string' && objId.startsWith('builtin:') && objId.endsWith('.prototype')) {
          return false;
        }
        return true;
      }
      if (cell.kind === 'Proxy' || D.cellMeta(cell, 'opaqueSource') ||
          D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'hasDeletedProp')) {
        return true;
      }
      const isArrLike = cell.kind === 'Array' || cell.kind === 'TypedArray' || cell.kind === 'Arguments';
      if (!isArrLike && D.cellMeta(cell, 'any')) return true;
      if (cell.fields && hasOwn(cell.fields, sk) && !(cell.nonEnum && cell.nonEnum.has(sk))) return true;
      if (cell.getters && hasOwn(cell.getters, sk) && !(cell.nonEnum && cell.nonEnum.has(sk))) return true;
      const cw = D.cellMeta(cell, 'computedWrite');
      if (cw && cw.kind !== D.V.BOTTOM) {
        const cwKey = D.cellMeta(cell, 'computedWriteKey');
        if (cwKeyCouldMatchProp(cwKey, sk)) {
          if (sk !== '__proto__') return true;
          // ECMA-262 §10.1.9.1 + §B.2.2.1.2: ordinary `o[k] = v` only creates
          // an own `'__proto__'` when `definedOwnProto`, `nullProto`,
          // `protoUnknown`, mutated `Object.prototype.__proto__`, or a prototype
          // branch that does not reach intact `Object.prototype.__proto__`.
          const opCell = st.heap ? D.overlayGet(st.heap, 'builtin:Object.prototype') : null;
          if (cell.nullProto || cell.protoUnknown || D.cellMeta(cell, 'definedOwnProto') ||
              (opCell && ((opCell.fields && hasOwn(opCell.fields, '__proto__')) ||
                D.cellMeta(opCell, 'hasDeletedProp') ||
                D.cellMeta(opCell, 'definedOwnProto') ||
                D.cellMeta(opCell, 'opaqueSource')))) {
            return true;
          }
          const cSeen = new Set([objId]);
          const cQueue = D.cellProtos(cell).slice();
          for (let qi = 0; qi < cQueue.length; qi++) {
            const pid = cQueue[qi];
            if (pid === null) return true;
            if (pid === 'builtin:Object.prototype' || cSeen.has(pid)) continue;
            cSeen.add(pid);
            if (typeof pid !== 'string') return true;
            const pc = st.heap ? D.overlayGet(st.heap, pid) : null;
            if (!pc) {
              if (pid.startsWith('builtin:') && pid.endsWith('.prototype')) continue;
              return true;
            }
            if (pc.nullProto || pc.protoUnknown ||
                (pc.fields && hasOwn(pc.fields, '__proto__')) ||
                (pc.getters && hasOwn(pc.getters, '__proto__')) ||
                (pc.setters && hasOwn(pc.setters, '__proto__')) ||
                D.cellMeta(pc, 'definedOwnProto') || D.cellMeta(pc, 'opaqueSource')) {
              return true;
            }
            const nps = D.cellProtos(pc);
            for (let ni = 0; ni < nps.length; ni++) cQueue.push(nps[ni]);
          }
        }
      }
      return false;
    };
    const canObjRefYieldEnumSpecialKey = (st, ov, sk, ownOnly) => {
      if (ov && ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) return false;
      if (!ov || ov.kind !== D.V.OBJECT || !ov.objId || !st || !st.heap) return true;
      const cell = D.overlayGet(st.heap, ov.objId);
      if (canCellHaveOwnEnumSpecialKey(st, cell, ov.objId, sk)) return true;
      if (ownOnly) return false;
      if (!cell) return !(ov.objId.startsWith('builtin:') && ov.objId.endsWith('.prototype'));
      if (cell.protoUnknown || D.cellMeta(cell, 'hadProtoReplaced')) return true;
      const pushDefaultBuiltinProtos = (c, oid, q) => {
        if (!c || c.nullProto || oid === 'builtin:Object.prototype') return;
        if (c.kind === 'Array') q.push('builtin:Array.prototype');
        else if (c.kind === 'Function' || c.kind === 'Class') q.push('builtin:Function.prototype');
        else if (c.kind && c.kind !== 'object' && c.kind !== 'Object' && ctx && ctx.typeDB && dbType(ctx.typeDB, c.kind)) {
          q.push('builtin:' + c.kind + '.prototype');
        }
        q.push('builtin:Object.prototype');
      };
      const pSeen = new Set([ov.objId]);
      const pQueue = D.cellProtos(cell).slice();
      if (pQueue.length === 0) pushDefaultBuiltinProtos(cell, ov.objId, pQueue);
      for (let pi = 0; pi < pQueue.length; pi++) {
        const pid = pQueue[pi];
        if (pid === null || pSeen.has(pid)) continue;
        pSeen.add(pid);
        if (typeof pid !== 'string') return true;
        const pc = D.overlayGet(st.heap, pid);
        if (canCellHaveOwnEnumSpecialKey(st, pc, pid, sk)) return true;
        if (pc) {
          if (pc.protoUnknown || D.cellMeta(pc, 'hadProtoReplaced')) return true;
          const nps = D.cellProtos(pc);
          if (nps.length > 0) {
            for (let ni = 0; ni < nps.length; ni++) pQueue.push(nps[ni]);
          } else {
            pushDefaultBuiltinProtos(pc, pid, pQueue);
          }
        } else if (pid.startsWith('builtin:') && pid.endsWith('.prototype') && pid !== 'builtin:Object.prototype') {
          pQueue.push('builtin:Object.prototype');
        }
      }
      return false;
    };
    const narrowObjByEnumerableSpecialKey = (st, keyVal, sk) => {
      if (!st || !keyVal || (sk !== '__proto__' && sk !== 'constructor' && sk !== 'prototype')) {
        return { state: st, narrowed: false, infeasible: false };
      }
      const recvTok = resolveOwnKeyRefToken(ctx, st, instr.object, false);
      if (!recvTok) return { state: st, narrowed: false, infeasible: false };
      const kvs = D.disjunctVariants(keyVal);
      if (kvs.length === 0) return { state: st, narrowed: false, infeasible: false };
      const isOwnKey = kvs.every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvTok));
      const isForInKey = !isOwnKey && kvs.every(kv => kv && kv.forInOf && kv.forInOf.has(recvTok));
      if (!isOwnKey && !isForInKey) return { state: st, narrowed: false, infeasible: false };
      const curObj = D.getReg(st, instr.object);
      const ovs = D.disjunctVariants(curObj);
      if (ovs.length === 0) return { state: st, narrowed: false, infeasible: false };
      const kept = [];
      for (let vi = 0; vi < ovs.length; vi++) {
        if (canObjRefYieldEnumSpecialKey(st, ovs[vi], sk, isOwnKey)) kept.push(ovs[vi]);
      }
      if (kept.length === ovs.length) return { state: st, narrowed: false, infeasible: false };
      if (kept.length === 0) return { state: st, narrowed: true, infeasible: true };
      const nextObj = kept.length === 1 ? kept[0] : D.disjunct(kept, curObj.provenance || loc);
      return { state: D.refineReg(st, instr.object, nextObj), narrowed: true, infeasible: false };
    };
    const recordPureDynRead = (outState, expectedHeap) => {
      const refHeap = expectedHeap || state.heap;
      if (instr.superProp || !outState || outState.heap !== refHeap ||
          D.isDefiniteThrow(outState) || instr.dest == null ||
          instr.object == null || instr.key == null ||
          instr.dest === instr.object || instr.dest === instr.key) {
        return outState;
      }
      if (dynEntry) {
        if (dynKeyHit && dynEntry.specialOnly &&
            (dynEntry.protoStable || dynEntry.ctorStable ||
             (dynEntry.stableProps && dynEntry.stableProps.length > 0))) {
          return D.addDynIdxSameValReg(outState, dynKeyHit, instr.dest);
        }
        return outState;
      }
      const outKey = D.getReg(outState, instr.key) || key;
      if (!outKey || outKey.kind === D.V.BOTTOM ||
          (outKey.kind === D.V.CONCRETE && (!obj || obj.kind !== D.V.DISJUNCT))) return outState;
      const resVal = D.getReg(outState, instr.dest);
      if (!resVal || resVal.kind === D.V.BOTTOM || resVal.kind === D.V.CONCRETE) return outState;
      const ovs = D.disjunctVariants(obj);
      if (ovs.length === 0) return outState;
      const isFnJpPure = (v) => !!(v && v.kind === D.V.OPAQUE && v.jsonOrProto &&
        v.typeName === 'Function' && !v.domCell && !(v.typeNames && v.typeNames.size > 1) &&
        !(ctx && ctx.opaque.metaMutated));
      for (let oi = 0; oi < ovs.length; oi++) {
        const ov = ovs[oi];
        if (!ov || ov.kind === D.V.BOTTOM) continue;
        if (ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
        if (ov.kind === D.V.OBJECT && ov.objId) continue;
        if (ov.kind === D.V.CLOSURE && ov.fnCell) continue;
        if (ov.kind === D.V.BOUND_METHOD) continue;
        if (ov.kind === D.V.OPAQUE && ov.typeName && !ov.typeNames &&
            hasOwn(D.DYN_IDX_STD_CTORS, ov.typeName)) continue;
        if (isFnJpPure(ov)) continue;
        return outState;
      }
      const oRef = resolveDynRef(ctx, outState, instr.object);
      const kRef = resolveDynRef(ctx, outState, instr.key);
      if (!oRef || !kRef) return outState;
      const dk = oRef.key + '\0' + kRef.key;
      if (outState.dynIdx && hasOwn(outState.dynIdx, dk)) return outState;
      const meta = D.dynIdxKeyAndMeta(ctx, outState, obj, outKey, oRef, kRef, false, null);
      if (!meta || meta.partial || (meta.coveredObjIds && (
          meta.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
          meta.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1))) {
        return outState;
      }
      return D.setDynIdx(outState, meta.dynKey, {
        val: resVal,
        objIds: meta.objIds,
        coveredObjIds: meta.coveredObjIds,
        partial: false,
        regs: meta.regs,
        cells: meta.cells,
        aliasReg: null,
        sameValRegs: [instr.dest],
      });
    };
    const recordDenseArrElemRead = (outState) => {
      if (!outState || instr.superProp || D.isDefiniteThrow(outState) ||
          outState.heap !== state.heap || instr.dest == null || instr.key == null ||
          instr.dest === instr.key || instr.dest === instr.object ||
          !obj || obj.kind !== D.V.OBJECT || !obj.objId) {
        return outState;
      }
      if (!D.isNonNegativeIntVal(key)) return outState;
      const resVal = D.getReg(outState, instr.dest);
      if (!resVal || resVal.kind === D.V.BOTTOM) return outState;
      const oc = outState.heap ? D.overlayGetRaw(outState.heap, obj.objId) : null;
      if (!D.isSafeArrayElemCell(outState.heap, oc, obj.objId)) return outState;
      return D.setDenseElem(
        outState,
        obj.objId + '\0' + instr.key,
        resVal,
        instr.dest,
        [obj.objId, 'builtin:Array.prototype', 'builtin:Object.prototype'],
        false
      );
    };
    const maybeSplitSpecialProtoKeyRead = (outState) => {
      const protoFnOnly = noSplit === 'protoFnOnly';
      if ((noSplit && !protoFnOnly) || !ctx || ctx.step.callSplitStates != null ||
          instr.superProp || !outState || outState.heap !== state.heap ||
          D.isDefiniteThrow(outState) || instr.dest == null ||
          instr.object == null || instr.key == null ||
          instr.dest === instr.key || instr.dest === instr.object) {
        return null;
      }
      if (!protoFnOnly && key && key.kind === D.V.CONCRETE && typeof key.value === 'string' &&
          (key.value === '__proto__' || key.value === 'constructor' || key.value === 'prototype')) {
        const nr = narrowObjByEnumerableSpecialKey(state, key, key.value);
        const baseSt = (nr.narrowed && !nr.infeasible) ? nr.state : state;
        const recvSplits = splitDisjunctSpecialReceiver(baseSt, key.value);
        if (recvSplits && typeof recvSplits.then === 'function') {
          return recvSplits.then((rs) => {
            if (rs) {
              ctx.step.callSplitStates = rs;
              return rs[0];
            }
            if (nr.narrowed && !nr.infeasible) {
              return applyGetIndex(ctx, baseSt, instr, true);
            }
            return null;
          });
        }
        if (recvSplits) {
          ctx.step.callSplitStates = recvSplits;
          return recvSplits[0];
        }
        if (nr.narrowed && !nr.infeasible) {
          return applyGetIndex(ctx, baseSt, instr, true);
        }
        return null;
      }
      const curFn = (ctx && ctx.module && ctx.step.currentFnId != null)
        ? getFunctionById(ctx.module, ctx.step.currentFnId)
        : null;
      const multiSet = getMultiUseRegSet(curFn);
      if (!multiSet || !multiSet.has(instr.key)) return null;
      if (!key || key.kind === D.V.BOTTOM || key.kind === D.V.CONCRETE || key.freshExpando) return null;
      const keyVars = D.disjunctVariants(key);
      if (keyVars.length === 0) return null;
      const keyExplicitSp = [];
      for (let ki = 0; ki < keyVars.length; ki++) {
        const kv = keyVars[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.CONCRETE && (kv.value === null || typeof kv.value !== 'object')) {
          if (typeof kv.value === 'string' &&
              (kv.value === '__proto__' || kv.value === 'constructor' || kv.value === 'prototype')) {
            if (keyExplicitSp.indexOf(kv.value) === -1) keyExplicitSp.push(kv.value);
          }
          continue;
        }
        if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0 &&
            kv.values.every(x => x === null || typeof x !== 'object')) {
          for (let oi = 0; oi < kv.values.length; oi++) {
            const ov = kv.values[oi];
            if (ov === '__proto__' || ov === 'constructor' || ov === 'prototype') {
              if (keyExplicitSp.indexOf(ov) === -1) keyExplicitSp.push(ov);
            }
          }
          continue;
        }
        const okPrim = kv.kind === D.V.STR_PATTERN || kv.kind === D.V.INTERVAL ||
          (kv.kind === D.V.OPAQUE &&
            (kv.typeName === 'String' || kv.typeName === 'string' ||
             kv.typeName === 'Number' || kv.typeName === 'Boolean' ||
             kv.typeName === 'BigInt' || kv.typeName === 'Symbol') &&
            !(kv.typeNames && kv.typeNames.size > 1));
        if (!okPrim) return null;
      }
      const resVal = D.getReg(outState, instr.dest);
      if (!resVal || resVal.kind !== D.V.DISJUNCT ||
          !Array.isArray(resVal.variants) || resVal.variants.length < 2) {
        return null;
      }
      const presentSp = keyExplicitSp.slice();
      let hasOther = false;
      for (let vi = 0; vi < resVal.variants.length; vi++) {
        const vv = resVal.variants[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        const ipk = vv.implicitProtoKey;
        if (ipk === '__proto__' || ipk === 'constructor' || ipk === 'prototype') {
          if (presentSp.indexOf(ipk) === -1 && cwKeyCouldMatchProp(key, ipk)) presentSp.push(ipk);
        } else {
          hasOther = true;
        }
      }
      if (presentSp.length === 0 || protoFnOnly) {
        if (key.kind === D.V.OPAQUE && (key.typeName === 'String' || key.typeName === 'string') &&
            !(key.typeNames && key.typeNames.size > 1) &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) &&
            (!ctx.opaque.jsonPropCallableWritten ||
              (ctx.opaque.jsonPropCallableKeys && !ctx.opaque.jsonPropCallableKeys.all))) {
          let hasFnJp = false;
          let otherCallable = false;
          const nonFnVars = [];
          const boundMethodNames = [];
          for (let vi = 0; vi < resVal.variants.length; vi++) {
            const vv = resVal.variants[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            if (vv.kind === D.V.OPAQUE && vv.jsonOrProto && vv.typeName === 'Function' &&
                !(vv.typeNames && vv.typeNames.size > 1)) {
              hasFnJp = true;
            } else if (vv.kind === D.V.BOUND_METHOD && typeof vv.methodName === 'string' &&
                (vv.ownerType === 'Object' || vv.ownerType === 'Array')) {
              hasFnJp = true;
              boundMethodNames.push(vv.methodName);
            } else if (vv.kind === D.V.OPAQUE && vv.jsonOrProto && vv.typeNames && vv.typeNames.size > 1 &&
                vv.typeNames.has('Function')) {
              const remTns = [];
              let allRemNonCall = true;
              for (const tn of vv.typeNames) {
                if (tn === 'Function') continue;
                if (!NON_CALLABLE_JSON_OR_PROTO_TYPES.has(tn) && tn !== 'Null' && tn !== 'Undefined') {
                  allRemNonCall = false;
                  break;
                }
                remTns.push(tn);
              }
              if (allRemNonCall && remTns.length > 0) {
                hasFnJp = true;
                const nextPrimary = (vv.typeName && vv.typeName !== 'Function' && remTns.indexOf(vv.typeName) !== -1)
                  ? vv.typeName
                  : (remTns.length === 1 ? remTns[0] : null);
                const stripped = Object.assign({}, vv, { typeName: nextPrimary });
                delete stripped.typeNames;
                nonFnVars.push(remTns.length === 1
                  ? Object.freeze(stripped)
                  : D.withTypeNames(Object.freeze(stripped), remTns));
              } else {
                otherCallable = true;
                break;
              }
            } else if (valueMayBeCallable(state, vv)) {
              otherCallable = true;
              break;
            } else {
              nonFnVars.push(vv);
            }
          }
          if (hasFnJp && !otherCallable && nonFnVars.length > 0 &&
              protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true)) {
            const objVars = D.disjunctVariants(obj);
            let canSplitProtoFn = objVars.length > 0;
            let mayBeArr = false;
            let includeNumericKey = !!(ctx.opaque.jsonPropCallableKeys && ctx.opaque.jsonPropCallableKeys.numeric);
            const methodKeySet = new Set(OBJECT_PROTO_METHOD_KEYS);
            for (let bi = 0; bi < boundMethodNames.length; bi++) methodKeySet.add(boundMethodNames[bi]);
            if (ctx.opaque.jsonPropCallableKeys && ctx.opaque.jsonPropCallableKeys.exact) {
              for (const ek of ctx.opaque.jsonPropCallableKeys.exact) methodKeySet.add(ek);
            }
            const collectCellCallableKeys = (c) => {
              if (!c) return true;
              if (D.cellMeta(c, 'widened') || D.cellMeta(c, 'hasAccessor')) return false;
              if (c.fields) {
                for (const fk in c.fields) {
                  if (valueMayBeCallable(state, c.fields[fk])) methodKeySet.add(fk);
                }
              }
              const cAny = D.cellMeta(c, 'any');
              const cCw = D.cellMeta(c, 'computedWrite');
              if (cAny && valueMayBeCallable(state, cAny)) {
                if (c.kind === 'Array') {
                  includeNumericKey = true;
                } else {
                  return false;
                }
              }
              if (cCw && valueMayBeCallable(state, cCw)) {
                const cwTracked = !!D.cellMeta(c, 'cwCallableTracked');
                const cwKey = cwTracked ? D.cellMeta(c, 'cwCallableKey') : D.cellMeta(c, 'computedWriteKey');
                if (!cwTracked || (cwKey && cwKey.kind !== D.V.BOTTOM)) {
                  const cwVars = cwKey ? D.disjunctVariants(cwKey) : [];
                  if (cwVars.length === 0) return false;
                  for (let cwi = 0; cwi < cwVars.length; cwi++) {
                    const cwv = cwVars[cwi];
                    if (!cwv || cwv.kind === D.V.BOTTOM) continue;
                    if (cwv.kind === D.V.CONCRETE && typeof cwv.value === 'string') {
                      methodKeySet.add(cwv.value);
                    } else if (cwv.kind === D.V.ONE_OF && Array.isArray(cwv.values) &&
                        cwv.values.length > 0 && cwv.values.every(x => typeof x === 'string')) {
                      for (let wi = 0; wi < cwv.values.length; wi++) methodKeySet.add(cwv.values[wi]);
                    } else if (cwv.kind === D.V.INTERVAL ||
                        (cwv.kind === D.V.OPAQUE && cwv.typeName === 'Number') ||
                        (cwv.kind === D.V.OPAQUE && (cwv.typeName === 'String' || cwv.typeName === 'string') &&
                          cwv.notMatchRe && cwv.notMatchRe.source === '^$|[^0-9]')) {
                      includeNumericKey = true;
                    } else {
                      return false;
                    }
                  }
                }
              }
              return true;
            };
            const opCellSplit = state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
            if (opCellSplit && !collectCellCallableKeys(opCellSplit)) {
              canSplitProtoFn = false;
            }
            for (let oi = 0; oi < objVars.length && canSplitProtoFn; oi++) {
              const ov = objVars[oi];
              if (!ov || ov.kind === D.V.BOTTOM) continue;
              if (ov.kind === D.V.OPAQUE &&
                  (ov.jsonDecoded || (ov.jsonOrProto && !ov.domCell &&
                    (ov.typeName === 'Object' || ov.typeName === 'Array' || ov.objectOrNull))) &&
                  (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Array')) {
                if (!ov.notArray) mayBeArr = true;
                continue;
              }
              if (ov.kind === D.V.OPAQUE && !ov.domCell && ov.typeName && !(ov.typeNames && ov.typeNames.size > 1) &&
                  hasOwn(KNOWN_BUILTIN_CTOR_PROPS, ov.typeName)) {
                const tdCtorS = dbType(ctx.typeDB, ov.typeName);
                const gcCellS = (tdCtorS && typeof tdCtorS.builtinName === 'string' && state.heap)
                  ? D.overlayGet(state.heap, 'dom:global:' + tdCtorS.builtinName) : null;
                const fpCellS = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
                if (!protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) ||
                    !collectCellCallableKeys(gcCellS) || !collectCellCallableKeys(fpCellS)) {
                  canSplitProtoFn = false;
                  break;
                }
                for (const ck of KNOWN_BUILTIN_CTOR_PROPS[ov.typeName]) {
                  if (ck !== 'name' && ck !== 'length' && ck !== 'prototype') methodKeySet.add(ck);
                }
                continue;
              }
              if (ov.kind === D.V.OBJECT && ov.objId && state.heap) {
                const oc = D.overlayGet(state.heap, ov.objId);
                if (!oc) {
                  if (ov.objId === 'builtin:Object.prototype') {
                    methodKeySet.add('constructor');
                    continue;
                  }
                  canSplitProtoFn = false;
                  break;
                }
                if ((oc.kind !== 'Object' && oc.kind !== 'object' && oc.kind !== 'Array') ||
                    oc.callable || oc.builtinBase || !collectCellCallableKeys(oc)) {
                  canSplitProtoFn = false;
                  break;
                }
                if (ov.objId === 'builtin:Object.prototype') methodKeySet.add('constructor');
                if (oc.kind === 'Array') mayBeArr = true;
                const cOs = D.cellMeta(oc, 'opaqueSource');
                if (cOs && !(valueStaysInJsonClosure(state, cOs, false) ||
                    (!valueMayBeCallable(state, cOs) && valueStaysInJsonClosure(state, cOs, true)))) {
                  canSplitProtoFn = false;
                  break;
                }
                if (oc.protoUnknown) {
                  const po = D.cellMeta(oc, 'protoOpaque');
                  if (!po || !(valueStaysInJsonClosure(state, po, false) ||
                      (!valueMayBeCallable(state, po) && valueStaysInJsonClosure(state, po, true)))) {
                    canSplitProtoFn = false;
                    break;
                  }
                  if (D.disjunctVariants(po).some(v => v && v.kind !== D.V.BOTTOM && !v.notArray)) mayBeArr = true;
                } else {
                  const pIds = D.cellProtos(oc);
                  for (let pi = 0; pi < pIds.length; pi++) {
                    const pid = pIds[pi];
                    if (pid === null) continue;
                    if (pid === 'builtin:Array.prototype') { mayBeArr = true; continue; }
                    if (pid !== 'builtin:Object.prototype') { canSplitProtoFn = false; break; }
                  }
                }
                continue;
              }
              canSplitProtoFn = false;
            }
            if (canSplitProtoFn && mayBeArr) {
              const apCellSplit = state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
              if (!protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) ||
                  !collectCellCallableKeys(apCellSplit)) {
                canSplitProtoFn = false;
              } else {
                for (let ai = 0; ai < ARRAY_PROTO_METHOD_KEYS.length; ai++) {
                  methodKeySet.add(ARRAY_PROTO_METHOD_KEYS[ai]);
                }
              }
            }
            if (canSplitProtoFn) {
              const filteredKeys = [];
              for (const mk of methodKeySet) {
                if (key.sanitizedFor && key.sanitizedFor.has('!' + mk)) continue;
                if (!cwKeyCouldMatchProp(key, mk)) continue;
                filteredKeys.push(mk);
              }
              const copyKeyMeta = (kVal) => {
                let outK = kVal;
                if (key.assumptionIds && key.assumptionIds.length > 0) outK = D.withAssumptionIds(outK, key.assumptionIds);
                if (key._via && key._via.length > 0) outK = D.withVia(outK, key._via);
                const pEx = {};
                let hasPEx = false;
                if (key.ownKeyOf) { pEx.ownKeyOf = key.ownKeyOf; hasPEx = true; }
                if (key.forInOf) { pEx.forInOf = key.forInOf; hasPEx = true; }
                if (key.keyFresh) { pEx.keyFresh = true; hasPEx = true; }
                if (key._keySourceSym) { pEx._keySourceSym = key._keySourceSym; hasPEx = true; }
                return hasPEx ? Object.freeze(Object.assign({}, outK, pEx)) : outK;
              };
              const splitKeyParts = [];
              if (filteredKeys.length > 0 && filteredKeys.length <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
                const exactK = filteredKeys.length === 1
                  ? D.concrete(filteredKeys[0], 'string', loc, key.labels)
                  : D.oneOf(filteredKeys, 'string', loc, key.labels);
                splitKeyParts.push(copyKeyMeta(exactK));
              }
              if (includeNumericKey && filteredKeys.length <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
                const numPatch = { notMatchRe: Object.freeze({ source: '^$|[^0-9]', flags: '' }) };
                if (key.sanitizedFor && key.sanitizedFor.size > 0) numPatch.sanitizedFor = key.sanitizedFor;
                const numBase = Object.freeze(Object.assign({}, D.opaque([], 'String', loc, key.labels), numPatch));
                splitKeyParts.push(copyKeyMeta(numBase));
              }
              if (splitKeyParts.length > 0) {
                const protoKey = splitKeyParts.length === 1
                  ? splitKeyParts[0]
                  : D.disjunct(splitKeyParts, loc, ctx.typeDB);
                const frozenOut = D.freezeState(outState);
                const protoSt = recordPureDynRead(D.refineReg(frozenOut, instr.key, protoKey), frozenOut.heap);
                const nonFnVal = nonFnVars.length === 1
                  ? nonFnVars[0]
                  : D.disjunct(nonFnVars, resVal.provenance || loc, ctx.typeDB);
                const nonProtoSt = recordPureDynRead(D.setReg(frozenOut, instr.dest, nonFnVal), frozenOut.heap);
                ctx.step.callSplitStates = [protoSt, nonProtoSt];
                return protoSt;
              }
            }
          }
        }
        return null;
      }
      if (!hasOther && presentSp.length < 2) return null;
      // ECMA-262 §10.1.8: partition primitive key into exact special
      // names (`'__proto__'`, `'constructor'`, `'prototype'`) and their
      // complement (`!__proto__`, `!constructor`, `!prototype`) so downstream
      // correlated reads/writes on the same key never mix prototype-escape
      // objects (`Object.prototype`, `Object`) with ordinary property values.
      return (async () => {
        const baseFrozen = D.freezeState(state);
        const splits = [];
        const mergedLabels = key.labels;
        const mergedIds = key.assumptionIds;
        const mergedVia = key._via;
        const singleFormula = (key.formula && !key.formula.incompatible) ? key.formula : null;
        for (let si = 0; si < presentSp.length; si++) {
          const sk = presentSp[si];
          let concKey = D.concrete(sk, 'string', loc, mergedLabels);
          if (mergedIds && mergedIds.length > 0) concKey = D.withAssumptionIds(concKey, mergedIds);
          if (mergedVia && mergedVia.length > 0) concKey = D.withVia(concKey, mergedVia);
          const ex = {};
          let hasEx = false;
          if (key.ownKeyOf) { ex.ownKeyOf = key.ownKeyOf; hasEx = true; }
          if (key.forInOf) { ex.forInOf = key.forInOf; hasEx = true; }
          if (key.keyFresh) { ex.keyFresh = true; hasEx = true; }
          if (key._keySourceSym) { ex._keySourceSym = key._keySourceSym; hasEx = true; }
          if (hasEx) concKey = Object.freeze(Object.assign({}, concKey, ex));
          let spState = D.refineReg(baseFrozen, instr.key, concKey);
          const nr = narrowObjByEnumerableSpecialKey(spState, concKey, sk);
          if (nr.infeasible) continue;
          if (nr.narrowed) spState = nr.state;
          if (singleFormula) {
            const eqF = SMT.mkCmp('===', singleFormula, SMT.mkConst(sk));
            if (eqF && !eqF.incompatible) {
              const nextP = spState.path ? SMT.mkAnd(spState.path, eqF) : eqF;
              if (nextP && nextP.value && nextP.value.kind === 'bool' && nextP.value.val === false) {
                continue;
              }
              spState = D.withPath(spState, nextP);
            }
          }
          const recvSplits = await splitDisjunctSpecialReceiver(spState, sk);
          if (recvSplits) {
            for (let ri = 0; ri < recvSplits.length; ri++) splits.push(recvSplits[ri]);
          } else {
            spState = await applyGetIndex(ctx, spState, instr, true);
            splits.push(spState);
          }
        }
        const exclFacts = D.freezeSet(presentSp.map(sk => '!' + sk));
        const otherKey = D.disjunctMap(key, (kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return kv;
          if (kv.kind === D.V.CONCRETE && typeof kv.value === 'string') {
            return presentSp.indexOf(kv.value) !== -1 ? D.bottom() : kv;
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
            const rem = kv.values.filter(x => presentSp.indexOf(x) === -1);
            if (rem.length === 0) return D.bottom();
            if (rem.length === kv.values.length) return kv;
            let nv = rem.length === 1
              ? D.concrete(rem[0], typeof rem[0], kv.provenance || loc, kv.labels)
              : D.oneOf(rem, kv.typeName, kv.provenance || loc, kv.labels);
            if (kv.assumptionIds && kv.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, kv.assumptionIds);
            if (kv._via && kv._via.length > 0) nv = D.withVia(nv, kv._via);
            return nv;
          }
          if (kv.kind === D.V.OPAQUE || kv.kind === D.V.STR_PATTERN || kv.kind === D.V.TOP) {
            return D.withSanitizedFor(kv, TF.unionFacts(exclFacts, kv.sanitizedFor));
          }
          return kv;
        });
        if (otherKey && otherKey.kind !== D.V.BOTTOM) {
          let otherState = D.refineReg(baseFrozen, instr.key, otherKey);
          // Propagate complement key exclusions back through pure `String(x)` /
          // `Phi(x, String(x))` coercions so later `obj[x]` writes see `!__proto__`
          // / `!constructor` / `!prototype` even when downstream `p === '__proto__'`
          // folds to `false` on this pre-split complement branch.
          if (curFn && curFn._defs) {
            const defs = curFn._defs;
            const isPureStrCall = (d) => {
              if (!d || d.op !== OP.CALL || d.calleeName !== 'String' || d.thisArg != null ||
                  !Array.isArray(d.args) || d.args.length !== 1 ||
                  (d.spreadIndices && d.spreadIndices.length > 0)) {
                return false;
              }
              const cv = d.callee != null ? D.getReg(otherState, d.callee) : null;
              if (cv) return !!(cv.kind === D.V.OPAQUE && cv.typeName === 'GlobalStringCtor');
              if (d.callee != null) {
                const cDef = defs.get(d.callee);
                if (cDef && cDef.op === OP.GET_GLOBAL && cDef.name === 'String') {
                  const h = otherState.heap;
                  if (h && D.overlayGet(h, 'dom:global:String')) return false;
                  const winCell = h && D.overlayGet(h, 'dom:global:window');
                  if (winCell && ((winCell.fields && hasOwn(winCell.fields, 'String')) ||
                      D.cellMeta(winCell, 'any') || D.cellMeta(winCell, 'computedWrite'))) {
                    return false;
                  }
                  return true;
                }
              }
              return false;
            };
            const unwrapCoerced = (r0) => {
              let r = r0;
              let coerced = false;
              const seen = new Set();
              while (r != null && !seen.has(r)) {
                seen.add(r);
                const d = defs.get(r);
                if (!d) break;
                if (d.op === OP.COPY && d.src != null) { r = d.src; continue; }
                if (isPureStrCall(d)) { r = d.args[0]; coerced = true; continue; }
                break;
              }
              return { baseReg: r, coerced };
            };
            let peelReg = instr.key;
            const peelSeen = new Set([peelReg]);
            while (peelReg != null) {
              const pd = defs.get(peelReg);
              let nextBase = null;
              if (pd && isPureStrCall(pd)) {
                const a0 = pd.args[0];
                if (a0 != null && !peelSeen.has(a0) && D.isCoercionPureKey(ctx, otherState, D.getReg(otherState, a0))) {
                  nextBase = a0;
                }
              } else if (pd && pd.op === OP.PHI && Array.isArray(pd.incoming) && pd.incoming.length > 0) {
                let shared = null;
                let anyC = false;
                for (let ii = 0; ii < pd.incoming.length; ii++) {
                  const inc = pd.incoming[ii];
                  if (!inc || inc.value == null) { shared = null; break; }
                  const u = unwrapCoerced(inc.value);
                  if (u.baseReg == null) { shared = null; break; }
                  if (u.coerced) anyC = true;
                  if (shared === null) shared = u.baseReg;
                  else if (shared !== u.baseReg) { shared = null; break; }
                }
                if (shared !== null && !peelSeen.has(shared) &&
                    (!anyC || D.isCoercionPureKey(ctx, otherState, D.getReg(otherState, shared)))) {
                  nextBase = shared;
                }
              }
              if (nextBase == null) break;
              peelSeen.add(nextBase);
              const bv = D.getReg(otherState, nextBase);
              if (bv && bv.kind !== D.V.BOTTOM) {
                const nbv = D.disjunctMap(bv, (vv) => {
                  if (!vv || vv.kind === D.V.BOTTOM) return vv;
                  if ((vv.labels && vv.labels.size > 0) ||
                      vv.kind === D.V.OPAQUE || vv.kind === D.V.TOP || vv.kind === D.V.STR_PATTERN) {
                    return D.withSanitizedFor(vv, TF.unionFacts(exclFacts, vv.sanitizedFor));
                  }
                  return vv;
                });
                if (nbv !== bv) otherState = D.refineReg(otherState, nextBase, nbv);
              }
              peelReg = nextBase;
            }
          }
          let otherInfeasible = false;
          if (singleFormula) {
            for (let si = 0; si < presentSp.length; si++) {
              const neqF = SMT.mkCmp('!==', singleFormula, SMT.mkConst(presentSp[si]));
              if (neqF && !neqF.incompatible) {
                const nextP = otherState.path ? SMT.mkAnd(otherState.path, neqF) : neqF;
                if (nextP && nextP.value && nextP.value.kind === 'bool' && nextP.value.val === false) {
                  otherInfeasible = true;
                  break;
                }
                otherState = D.withPath(otherState, nextP);
              }
            }
          }
          if (!otherInfeasible) {
            const prevSplitStates = ctx.step.callSplitStates;
            ctx.step.callSplitStates = null;
            otherState = await applyGetIndex(ctx, otherState, instr, 'protoFnOnly');
            const subSplits = ctx.step.callSplitStates;
            ctx.step.callSplitStates = prevSplitStates;
            if (subSplits && subSplits.length > 0) {
              for (let sbi = 0; sbi < subSplits.length; sbi++) splits.push(subSplits[sbi]);
            } else {
              splits.push(otherState);
            }
          }
        }
        if (splits.length >= 2) {
          ctx.step.callSplitStates = splits;
          return splits[0];
        }
        if (splits.length === 1) return splits[0];
        return null;
      })();
    };
    if (pendingDynHit) {
      const splitDyn = maybeSplitSpecialProtoKeyRead(pendingDynHit);
      if (splitDyn && typeof splitDyn.then === 'function') {
        return splitDyn.then((sp) => sp || pendingDynHit);
      }
      return splitDyn || pendingDynHit;
    }
    if (obj && obj.kind === D.V.DISJUNCT) {
      // Disjunct of compiler-internal `KEY_LIST`s from `for (k in objOrNull)`:
      // the IR loop only indexes `%keys[%idx]` after guarding `%idx < %keys.length`,
      // so any `KEY_LIST` variant with `kl.keys.length <= idx` cannot reach this read.
      if (obj.variants.length > 0 && obj.variants.every(v => v && v.kind === D.V.KEY_LIST)) {
        if (key && key.kind === D.V.CONCRETE) {
          const idx = Number(key.value);
          if (Number.isInteger(idx) && idx >= 0) {
            const ks = [];
            const dynParts = [];
            for (let vi = 0; vi < obj.variants.length; vi++) {
              const kv = obj.variants[vi];
              const kl = kv.keys;
              if (idx < kl.length) {
                if (ks.indexOf(kl[idx]) < 0) ks.push(kl[idx]);
              } else if (kv.dynTailKeys && idx < kl.length + kv.dynTailKeys.length) {
                dynParts.push(kv.dynTailKeys[idx - kl.length]);
              }
            }
            const parts = [];
            if (ks.length === 1) parts.push(D.concrete(ks[0], 'string', loc));
            else if (ks.length > 1) parts.push(D.oneOf(ks, 'string', loc));
            for (let di = 0; di < dynParts.length; di++) parts.push(dynParts[di]);
            if (parts.length === 0) return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
            return D.setReg(state, instr.dest, parts.length === 1 ? parts[0] : D.joinMany(parts, ctx.typeDB));
          }
        }
        const allKs = [];
        const allDyn = [];
        for (let vi = 0; vi < obj.variants.length; vi++) {
          const kv = obj.variants[vi];
          const kl = kv.keys;
          for (let ki = 0; ki < kl.length; ki++) {
            if (allKs.indexOf(kl[ki]) < 0) allKs.push(kl[ki]);
          }
          if (kv.dynTailKeys) {
            for (let di = 0; di < kv.dynTailKeys.length; di++) allDyn.push(kv.dynTailKeys[di]);
          }
        }
        const parts = [];
        if (allKs.length === 1) parts.push(D.concrete(allKs[0], 'string', loc));
        else if (allKs.length > 1) parts.push(D.oneOf(allKs, 'string', loc));
        for (let di = 0; di < allDyn.length; di++) parts.push(allDyn[di]);
        if (parts.length === 0) return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        return D.setReg(state, instr.dest, parts.length === 1 ? parts[0] : D.joinMany(parts, ctx.typeDB));
      }
      const nonNullish = obj.variants.filter(v => !isDefinitelyNullishVariant(v));
      const iterVariants = nonNullish.length > 0 ? nonNullish : obj.variants;
      const collected = [];
      let usedDynCovered = false;
      let allDynCovered = !!(dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds && iterVariants.length > 0);
      let newState = state;
      const dynCovId = (v) => {
        if (!v) return null;
        if (v.kind === D.V.OBJECT && v.objId) return v.objId;
        if (v.kind === D.V.CLOSURE && v.fnCell) return v.fnCell;
        if (v.kind === D.V.OPAQUE && v.typeName && hasOwn(D.DYN_IDX_STD_CTORS, v.typeName)) {
          return 'ctor:' + v.typeName;
        }
        if (v.kind === D.V.BOUND_METHOD) return 'bm:' + boundMethodCellKey(v);
        if (v.kind === D.V.OPAQUE && v.jsonOrProto && v.typeName === 'Function' &&
            !v.domCell && !(v.typeNames && v.typeNames.size > 1) && !(ctx && ctx.opaque.metaMutated)) {
          return 'fn:jp';
        }
        if (isJsonOpaqueCovered(ctx, v)) return D.OPAQUE_JSON_COV_ID;
        if (isJsonOrProtoOpaqueCovered(ctx, v)) return D.OPAQUE_JSON_OR_PROTO_COV_ID;
        if (v.kind === D.V.STR_PATTERN) return 'prim:String';
        if (v.kind === D.V.INTERVAL) return 'prim:Number';
        if (v.kind === D.V.OPAQUE && !v.domCell && v.typeName && PRIMITIVE_OPAQUE_TYPES.has(v.typeName)) {
          return 'prim:' + v.typeName;
        }
        if (v.kind === D.V.CONCRETE) {
          const wt = primitiveWrapperType(v.value);
          if (wt) return 'prim:' + wt;
        }
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          const wt = primitiveWrapperType(v.values[0]);
          if (wt && v.values.every(x => primitiveWrapperType(x) === wt)) return 'prim:' + wt;
        }
        return null;
      };
      const curFnForSymSplit = (!noSplit &&
        key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol' &&
        typeof key.symbolName === 'string' && key.symbolName.length > 0 && key.symbolName !== 'any' &&
        instr.object != null && instr.dest != null && instr.dest !== instr.object &&
        iterVariants.length >= 2 &&
        ctx && ctx.module && ctx.step.currentFnId != null)
        ? getFunctionById(ctx.module, ctx.step.currentFnId)
        : null;
      const canSymBrandSplit = !!(curFnForSymSplit && (
        (Array.isArray(curFnForSymSplit.params) && curFnForSymSplit.params.indexOf(instr.object) !== -1) ||
        (getMultiUseRegSet(curFnForSymSplit) && getMultiUseRegSet(curFnForSymSplit).has(instr.object))
      ));
      const symBrandRows = canSymBrandSplit ? [] : null;
      const finishDisjPostSplit = (outSt) => {
        if (allDynCovered && dynKeyHit && !dynEntry.partial && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
          return D.addDynIdxSameValReg(outSt, dynKeyHit, instr.dest);
        }
        if (dynEntry && dynEntry.specialOnly && dynKeyHit && !D.isDefiniteThrow(outSt) &&
            outSt.heap === state.heap && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
          return D.addDynIdxSameValReg(outSt, dynKeyHit, instr.dest);
        }
        return recordPureDynRead(outSt);
      };
      const giDynKey = (dynEntry && !dynEntry.specialOnly) ? dynEntry : null;
      const canUseGetIdxCache = !!(ctx && ctx.caches && !instr.superProp &&
        !canSymBrandSplit && !activeTailEntry && iterVariants.length >= 2 && state.heap);
      let giFrozenHeap = null;
      let giHeapTrie = null;
      let giTamperSig = null;
      let giHeapMap = null;
      let giSubLog = null;
      let giEntryState = null;
      const giOrigReadLog = state.heap && state.heap._readLog;
      const giAsmBefore = canUseGetIdxCache && ctx.assumptions && ctx.assumptions.list ? ctx.assumptions.list.length : -1;
      const giFlowBefore = (ctx && ctx.epochs && ctx.epochs.flowEmit) || 0;
      const giUserInvBefore = (ctx && ctx.epochs && ctx.epochs.userInvoke) || 0;
      const giMutBefore = (ctx && ctx.epochs && ctx.epochs.mutSeq) || 0;
      const isL2CacheableVal = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return true;
        const vs = D.disjunctVariants(v);
        for (let i = 0; i < vs.length; i++) {
          const u = vs[i];
          if (!u) continue;
          if ((u._via && u._via.length > 0) || (u._protoPath && u._protoPath.length > 0) ||
              (u.ownKeyOf && u.ownKeyOf.size > 0) || (u.forInOf && u.forInOf.size > 0) ||
              (u.inBoundsOf && u.inBoundsOf.size > 0) || u.keyFresh || u.refinedProps ||
              u._keySourceSym || u.freshExpando || u.boundCall) {
            return false;
          }
          if (u.kind === D.V.CONCRETE && u.formula) return false;
          if (u.kind !== D.V.OPAQUE && u.assumptionIds && u.assumptionIds.length > 0) return false;
        }
        return true;
      };
      let giL2Key = null;
      if (canUseGetIdxCache) {
        giFrozenHeap = D.overlayFreeze(state.heap);
        giHeapTrie = giFrozenHeap._trie || null;
        if (giHeapTrie) {
          giTamperSig = computePropTamperSig(ctx);
          if (!ctx.caches.getIndex) ctx.caches.getIndex = new WeakMap();
          giHeapMap = ctx.caches.getIndex.get(giHeapTrie);
          let hit = null;
          if (giHeapMap) {
            const byObj = giHeapMap.get(giTamperSig);
            if (byObj) {
              const byKey = byObj.get(obj);
              const byDyn = byKey && byKey.get(key);
              hit = (byDyn && byDyn.get(giDynKey)) || null;
              if (!hit && giDynKey === null && byObj._l2 && isL2CacheableVal(obj) && isL2CacheableVal(key)) {
                giL2Key = D.valueFingerprint(obj, false) + '\0' + D.valueFingerprint(key, false);
                hit = byObj._l2.get(giL2Key) || null;
                if (hit) {
                  let bk = byObj.get(obj);
                  if (!bk) { bk = new Map(); byObj.set(obj, bk); }
                  let bd = bk.get(key);
                  if (!bd) { bd = new Map(); bk.set(key, bd); }
                  bd.set(null, hit);
                }
              }
            }
          }
          if (hit) {
            if (giOrigReadLog !== undefined && hit.readLog) {
              replayHeapReadLog(giOrigReadLog, hit.readLog);
            }
            allDynCovered = !!hit.allDynCovered;
            let hitSt = hit.addedMayThrow ? markMayThrow(state) : state;
            let hitVal;
            if (hit.impVal) {
              const a = ctx.assumptions.raise(
                REASONS.UNIMPLEMENTED,
                'imprecise-index: computed index read with opaque key, joining every field as a sound over-approximation',
                loc
              );
              if (hit._lastAsmId === a.id) {
                hitVal = hit._lastJoinedVal;
              } else {
                const taggedImp = D.withAssumptionIds(hit.impVal, [a.id]);
                hitVal = hit.directVal ? D.join(hit.directVal, taggedImp, ctx.typeDB) : taggedImp;
                hit._lastAsmId = a.id;
                hit._lastJoinedVal = hitVal;
              }
            } else {
              hitVal = hit.directVal || D.bottom();
            }
            const disjOut = D.setReg(hitSt, instr.dest, hitVal);
            const splitDisj = maybeSplitSpecialProtoKeyRead(disjOut);
            if (splitDisj && typeof splitDisj.then === 'function') {
              return splitDisj.then((sp) => sp || finishDisjPostSplit(disjOut));
            }
            if (splitDisj) return splitDisj;
            return finishDisjPostSplit(disjOut);
          }
          giSubLog = D.createReadLog();
          giEntryState = D.deriveState(state, {
            heap: D.overlayWithReadLog(giFrozenHeap, giSubLog),
            dynIdx: state.dynIdx,
            denseRel: state.denseRel,
          });
          newState = giEntryState;
        }
      }
      const prevDedup = ctx.step.idxProtoDedup;
      const dedup = iterVariants.length > 1
        ? { heap: newState.heap, key, seen: new Set(), objSeen: new Map(),
            impreciseBuf: [], impreciseSeen: new Set(),
            directBuf: [], directSeen: new Set(), undefVal: null }
        : null;
      ctx.step.idxProtoDedup = dedup;
      let bufRecvVia = null;
      const finishDisjunctGetIndex = (curState) => {
        if (symBrandRows && symBrandRows.length >= 2 && !usedDynCovered &&
            curState.heap === state.heap && !D.isDefiniteThrow(curState) &&
            (!dedup || (dedup.impreciseBuf.length === 0 && dedup.directBuf.length === 0))) {
          const symBrandBucketKey = (val) => {
            const tr = D.truthiness(val);
            if (tr === false) return 'falsy';
            if (val.kind === D.V.CONCRETE) return 'c:' + typeof val.value + ':' + String(val.value);
            const normOid = (oid) => {
              const tIdx = oid.indexOf('~');
              return tIdx > 0 ? oid.slice(0, tIdx) : oid;
            };
            if (val.kind === D.V.OBJECT && val.objId) return 'obj:' + normOid(val.objId);
            if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants) && val.variants.length > 0 &&
                val.variants.every(u => u && u.kind === D.V.OBJECT && u.objId)) {
              const first = normOid(val.variants[0].objId);
              if (val.variants.every(u => normOid(u.objId) === first)) return 'obj:' + first;
            }
            return 'other:' + String(tr);
          };
          const symBuckets = new Map();
          for (let ri = 0; ri < symBrandRows.length; ri++) {
            const row = symBrandRows[ri];
            const bk = symBrandBucketKey(row.val);
            let b = symBuckets.get(bk);
            if (!b) { b = { variants: [], vals: [] }; symBuckets.set(bk, b); }
            b.variants.push(row.variant);
            b.vals.push(row.val);
          }
          if (symBuckets.size >= 2 && symBuckets.size <= 4) {
            const frozenPost = D.freezeState(curState);
            const symSplits = [];
            for (const b of symBuckets.values()) {
              const bObj = b.variants.length === 1 ? b.variants[0] : D.disjunct(b.variants, obj.provenance || loc);
              const bVal = b.vals.length === 1 ? b.vals[0] : D.joinMany(b.vals, ctx.typeDB);
              symSplits.push(D.setReg(D.refineReg(frozenPost, instr.object, bObj), instr.dest, bVal));
            }
            ctx.step.callSplitStates = symSplits;
            return symSplits[0];
          }
        }
        let joinedImpVal = null;
        if (dedup && dedup.impreciseBuf.length > 0) {
          joinedImpVal = D.joinMany(dedup.impreciseBuf, ctx.typeDB);
          if (bufRecvVia) joinedImpVal = attachViaIfFlowCarrier(joinedImpVal, bufRecvVia);
        }
        if (dedup && dedup.directBuf.length > 0) {
          for (let di = 0; di < dedup.directBuf.length; di++) {
            const dv = dedup.directBuf[di];
            collected.push(bufRecvVia ? attachViaIfFlowCarrier(dv, bufRecvVia) : dv);
          }
        }
        const directJoined = collected.length > 0 ? D.joinMany(collected, ctx.typeDB) : null;
        let storedEntry = null;
        if (giSubLog) {
          if (giOrigReadLog !== undefined) replayHeapReadLog(giOrigReadLog, giSubLog);
          const asmNow = ctx.assumptions && ctx.assumptions.list ? ctx.assumptions.list.length : -1;
          const pureMeta =
            asmNow === giAsmBefore &&
            ((ctx.epochs && ctx.epochs.flowEmit) || 0) === giFlowBefore &&
            ((ctx.epochs && ctx.epochs.userInvoke) || 0) === giUserInvBefore &&
            ((ctx.epochs && ctx.epochs.mutSeq) || 0) === giMutBefore;
          const pureState = pureMeta &&
            curState.heap === giEntryState.heap &&
            curState.path === giEntryState.path &&
            curState.effects === giEntryState.effects &&
            curState.assumptionIds === giEntryState.assumptionIds &&
            !D.isDefiniteThrow(curState);
          const addedMayThrow = pureState && !D.mayThrow(giEntryState) && D.mayThrow(curState) &&
            D.pendingThrown(curState) === D.pendingThrown(giEntryState);
          if (pureState && (curState.throws === giEntryState.throws || addedMayThrow)) {
            if (!giHeapMap) {
              giHeapMap = new Map();
              ctx.caches.getIndex.set(giHeapTrie, giHeapMap);
            }
            let byObj = giHeapMap.get(giTamperSig);
            if (!byObj) { byObj = new Map(); giHeapMap.set(giTamperSig, byObj); }
            let byKey = byObj.get(obj);
            if (!byKey) { byKey = new Map(); byObj.set(obj, byKey); }
            let byDyn = byKey.get(key);
            if (!byDyn) { byDyn = new Map(); byKey.set(key, byDyn); }
            storedEntry = {
              directVal: directJoined,
              impVal: joinedImpVal,
              readLog: giSubLog,
              addedMayThrow,
              allDynCovered,
              _lastAsmId: null,
              _lastJoinedVal: null,
            };
            byDyn.set(giDynKey, storedEntry);
            if (giDynKey === null && isL2CacheableVal(obj) && isL2CacheableVal(key)) {
              const l2k = giL2Key || (D.valueFingerprint(obj, false) + '\0' + D.valueFingerprint(key, false));
              if (!byObj._l2) byObj._l2 = new Map();
              byObj._l2.set(l2k, storedEntry);
            }
            curState = addedMayThrow ? markMayThrow(state) : state;
          } else if (curState.heap && curState.heap._readLog === giSubLog) {
            curState = D.withHeap(curState, giOrigReadLog !== undefined
              ? D.overlayWithReadLog(curState.heap, giOrigReadLog)
              : D.overlayWithoutReadLog(curState.heap));
          }
        }
        let finalVal;
        if (joinedImpVal) {
          const a = ctx.assumptions.raise(
            REASONS.UNIMPLEMENTED,
            'imprecise-index: computed index read with opaque key, joining every field as a sound over-approximation',
            loc
          );
          const taggedImp = D.withAssumptionIds(joinedImpVal, [a.id]);
          finalVal = directJoined ? D.join(directJoined, taggedImp, ctx.typeDB) : taggedImp;
          if (storedEntry) {
            storedEntry._lastAsmId = a.id;
            storedEntry._lastJoinedVal = finalVal;
          }
        } else {
          finalVal = directJoined || D.bottom();
        }
        const disjOut = D.setReg(curState, instr.dest, finalVal);
        const splitDisj = maybeSplitSpecialProtoKeyRead(disjOut);
        if (splitDisj && typeof splitDisj.then === 'function') {
          return splitDisj.then((sp) => sp || finishDisjPostSplit(disjOut));
        }
        if (splitDisj) return splitDisj;
        return finishDisjPostSplit(disjOut);
      };
      const recordVariantOutcome = (variant, vVia, impBefore, dirBefore, stOut) => {
        if (vVia && dedup && (dedup.impreciseBuf.length > impBefore || dedup.directBuf.length > dirBefore)) {
          bufRecvVia = D.mergeVia(bufRecvVia, vVia);
        }
        const v = D.getReg(stOut, instr.dest);
        if (v && v.kind !== D.V.BOTTOM) {
          const taggedV = vVia ? attachViaIfFlowCarrier(v, vVia) : v;
          collected.push(taggedV);
          if (symBrandRows) symBrandRows.push({ variant, val: taggedV });
        }
      };
      const tryVariantDenseTail = (st, variant, vVia) => {
        if (!activeTailEntry || !variant || variant.kind !== D.V.OBJECT || !variant.objId || !st.heap) return false;
        if (activeTailEntry.watchIds.indexOf(variant.objId) === -1) return false;
        D.overlayGet(st.heap, 'builtin:Array.prototype');
        D.overlayGet(st.heap, 'builtin:Object.prototype');
        const vc = D.overlayGet(st.heap, variant.objId);
        if (!D.isSafeArrayTailCell(st.heap, vc, variant.objId)) return false;
        const tv = vVia ? attachViaIfFlowCarrier(activeTailEntry.val, vVia) : activeTailEntry.val;
        collected.push(tv);
        if (symBrandRows) symBrandRows.push({ variant, val: tv });
        return true;
      };
      // Isolate per-variant definite throws: in a disjunctive receiver, only
      // when every active variant definitely throws is the instruction a
      // definite throw; a throwing variant alongside a succeeding one yields a
      // may-throw state while keeping the surviving variants' normal paths.
      const savedInstrThrew = ctx.step.instrThrew;
      const preDefinite = D.isDefiniteThrow(newState);
      let anyVariantNormal = false;
      let anyVariantThrew = false;
      let variantThrownErr = null;
      const consumeVariantStep = (variant, vVia, impBefore, dirBefore, stepSt) => {
        const vDefThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(stepSt)));
        ctx.step.instrThrew = false;
        if (vDefThrew) {
          anyVariantThrew = true;
          const pt = D.pendingThrown(stepSt);
          if (pt) variantThrownErr = variantThrownErr ? D.join(variantThrownErr, pt, ctx.typeDB) : pt;
          newState = D.setMayThrow(D.setDefiniteThrow(stepSt, preDefinite), true);
        } else {
          anyVariantNormal = true;
          newState = stepSt;
          recordVariantOutcome(variant, vVia, impBefore, dirBefore, newState);
        }
      };
      const finalizeDisjunctVariants = () => {
        ctx.step.idxProtoDedup = prevDedup;
        if (anyVariantThrew && !anyVariantNormal && iterVariants.length > 0) {
          ctx.step.instrThrew = savedInstrThrew;
          if (giSubLog && newState.heap && newState.heap._readLog === giSubLog) {
            if (giOrigReadLog !== undefined) replayHeapReadLog(giOrigReadLog, giSubLog);
            newState = D.withHeap(newState, giOrigReadLog !== undefined
              ? D.overlayWithReadLog(newState.heap, giOrigReadLog)
              : D.overlayWithoutReadLog(newState.heap));
          }
          newState = markDefiniteThrow(
            ctx,
            newState,
            variantThrownErr || D.pendingThrown(newState) || D.opaque([], 'TypeError', loc),
            loc
          );
          return D.setReg(newState, instr.dest, D.bottom());
        }
        ctx.step.instrThrew = savedInstrThrew;
        if (anyVariantThrew) {
          newState = D.setMayThrow(D.setDefiniteThrow(newState, preDefinite), true);
        }
        return finishDisjunctGetIndex(newState);
      };
      let handedToAsync = false;
      let finalized = false;
      try {
        for (let vi = 0; vi < iterVariants.length; vi++) {
          const variant = iterVariants[vi];
          const vVia = (variant && variant._via && variant._via.length > 0) ? variant._via : null;
          const covId = (dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds) ? dynCovId(variant) : null;
          if (covId && dynEntry.coveredObjIds.indexOf(covId) !== -1) {
            anyVariantNormal = true;
            if (!usedDynCovered || vVia) {
              usedDynCovered = true;
              if (dynEntry.val && dynEntry.val.kind !== D.V.BOTTOM) {
                collected.push(vVia ? attachViaIfFlowCarrier(dynEntry.val, vVia) : dynEntry.val);
              }
            }
            continue;
          }
          allDynCovered = false;
          if (tryVariantDenseTail(newState, variant, vVia)) {
            anyVariantNormal = true;
            continue;
          }
          if (dedup && newState.heap !== dedup.heap) {
            dedup.heap = newState.heap;
            dedup.seen.clear();
            dedup.objSeen.clear();
          }
          const impBefore = dedup ? dedup.impreciseBuf.length : 0;
          const dirBefore = dedup ? dedup.directBuf.length : 0;
          ctx.step.instrThrew = false;
          const stepRes = indexLookupForVariant(ctx, newState, variant, instr, loc, key);
          if (stepRes && typeof stepRes.then === 'function') {
            handedToAsync = true;
            return (async () => {
              let asyncFinalized = false;
              try {
                consumeVariantStep(variant, vVia, impBefore, dirBefore, await stepRes);
                for (let vj = vi + 1; vj < iterVariants.length; vj++) {
                  const v2 = iterVariants[vj];
                  const v2Via = (v2 && v2._via && v2._via.length > 0) ? v2._via : null;
                  const c2Id = (dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds) ? dynCovId(v2) : null;
                  if (c2Id && dynEntry.coveredObjIds.indexOf(c2Id) !== -1) {
                    anyVariantNormal = true;
                    if (!usedDynCovered || v2Via) {
                      usedDynCovered = true;
                      if (dynEntry.val && dynEntry.val.kind !== D.V.BOTTOM) {
                        collected.push(v2Via ? attachViaIfFlowCarrier(dynEntry.val, v2Via) : dynEntry.val);
                      }
                    }
                    continue;
                  }
                  allDynCovered = false;
                  if (tryVariantDenseTail(newState, v2, v2Via)) {
                    anyVariantNormal = true;
                    continue;
                  }
                  if (dedup && newState.heap !== dedup.heap) {
                    dedup.heap = newState.heap;
                    dedup.seen.clear();
                    dedup.objSeen.clear();
                  }
                  const iB2 = dedup ? dedup.impreciseBuf.length : 0;
                  const dB2 = dedup ? dedup.directBuf.length : 0;
                  ctx.step.instrThrew = false;
                  consumeVariantStep(v2, v2Via, iB2, dB2, await indexLookupForVariant(ctx, newState, v2, instr, loc, key));
                }
                asyncFinalized = true;
                return finalizeDisjunctVariants();
              } finally {
                if (!asyncFinalized) {
                  ctx.step.idxProtoDedup = prevDedup;
                  ctx.step.instrThrew = savedInstrThrew;
                }
              }
            })();
          }
          consumeVariantStep(variant, vVia, impBefore, dirBefore, stepRes);
        }
        finalized = true;
        return finalizeDisjunctVariants();
      } finally {
        if (!handedToAsync && !finalized) {
          ctx.step.idxProtoDedup = prevDedup;
          ctx.step.instrThrew = savedInstrThrew;
        }
      }
    }
    const singleObjVia = (obj && obj._via && obj._via.length > 0) ? obj._via : null;
    const singleCovId = (dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds)
      ? ((obj && obj.kind === D.V.OBJECT && obj.objId) ? obj.objId
        : ((obj && obj.kind === D.V.CLOSURE && obj.fnCell) ? obj.fnCell
          : (obj && obj.kind === D.V.OPAQUE && obj.typeName && hasOwn(D.DYN_IDX_STD_CTORS, obj.typeName) ? ('ctor:' + obj.typeName)
            : (obj && obj.kind === D.V.BOUND_METHOD ? ('bm:' + boundMethodCellKey(obj))
              : ((obj && obj.kind === D.V.OPAQUE && obj.jsonOrProto && obj.typeName === 'Function' &&
                  !obj.domCell && !(obj.typeNames && obj.typeNames.size > 1) && !(ctx && ctx.opaque.metaMutated)) ? 'fn:jp'
                : (isJsonOpaqueCovered(ctx, obj) ? D.OPAQUE_JSON_COV_ID
                  : (isJsonOrProtoOpaqueCovered(ctx, obj) ? D.OPAQUE_JSON_OR_PROTO_COV_ID : null)))))))
      : null;
    if (singleCovId && dynEntry.coveredObjIds.indexOf(singleCovId) !== -1) {
      const hitVal = singleObjVia ? attachViaIfFlowCarrier(dynEntry.val, singleObjVia) : dynEntry.val;
      let hitSt = D.setReg(state, instr.dest, hitVal);
      if (dynKeyHit && !dynEntry.partial && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
        hitSt = D.addDynIdxSameValReg(hitSt, dynKeyHit, instr.dest);
      }
      return recordDenseArrElemRead(hitSt);
    }
    const finishSingleGetIndex = (singleOut) => {
      if (singleObjVia) {
        const sv = D.getReg(singleOut, instr.dest);
        const taggedSv = attachViaIfFlowCarrier(sv, singleObjVia);
        if (taggedSv !== sv) singleOut = D.setReg(singleOut, instr.dest, taggedSv);
      }
      const finishSinglePostSplit = (outSt) => {
        if (dynEntry && dynEntry.specialOnly && dynKeyHit && !D.isDefiniteThrow(outSt) &&
            outSt.heap === state.heap && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
          return recordDenseArrElemRead(D.addDynIdxSameValReg(outSt, dynKeyHit, instr.dest));
        }
        return recordDenseArrElemRead(recordPureDynRead(outSt));
      };
      const splitSingle = maybeSplitSpecialProtoKeyRead(singleOut);
      if (splitSingle && typeof splitSingle.then === 'function') {
        return splitSingle.then((sp) => sp || finishSinglePostSplit(singleOut));
      }
      if (splitSingle) return splitSingle;
      return finishSinglePostSplit(singleOut);
    };
    const singleRes = indexLookupForVariant(ctx, state, obj, instr, loc, key);
    if (singleRes && typeof singleRes.then === 'function') {
      return singleRes.then(finishSingleGetIndex);
    }
    return finishSingleGetIndex(singleRes);
  }

  // A JSON-decoded opaque Object/Array receiver whose pure reads a `dynIdx`
  // entry may cover (mirrors `dynIdxKeyAndMeta`'s `OPAQUE_JSON_COV_ID` case).
  function isJsonOpaqueCovered(ctx, v) {
    if (!(v && v.kind === D.V.OPAQUE && v.jsonDecoded && !v.domCell &&
        !(ctx && ctx.opaque.metaMutated))) return false;
    if (v.typeNames && v.typeNames.size > 1) {
      for (const tn of v.typeNames) {
        if (tn !== 'Object' && tn !== 'Array') return false;
      }
      return true;
    }
    return !v.typeName || v.typeName === 'Object' || v.typeName === 'Array';
  }

  // A `jsonOrProto` opaque receiver whose pure reads a `dynIdx` entry may cover
  // under its dedicated `OPAQUE_JSON_OR_PROTO_COV_ID` (never aliasing writes).
  function isJsonOrProtoOpaqueCovered(ctx, v) {
    if (!(v && v.kind === D.V.OPAQUE && v.jsonOrProto && !v.jsonDecoded && !v.domCell &&
        !(ctx && ctx.opaque.metaMutated))) return false;
    if (v.typeNames && v.typeNames.size > 1) {
      for (const tn of v.typeNames) {
        if (tn !== 'Object' && tn !== 'Array' && tn !== 'Function') return false;
      }
      return true;
    }
    return !v.typeName || v.typeName === 'Object' || v.typeName === 'Array' || v.typeName === 'Function';
  }

  // Resolve a computed index read against a single (non-disjunct)
  // receiver. Writes the result into `instr.dest` and returns the
  // new state, so the caller can join across variants.
  function keyCouldBeSpecial(kv, propName, guardFact) {
    if (!kv || kv.kind === D.V.BOTTOM) return false;
    if (kv.kind === D.V.DISJUNCT && Array.isArray(kv.variants)) {
      return kv.variants.some((v) => keyCouldBeSpecial(v, propName, guardFact));
    }
    if (!(kv.labels && kv.labels.size > 0)) return false;
    if (kv.kind === D.V.CONCRETE || kv.kind === D.V.ONE_OF || kv.kind === D.V.INTERVAL) return false;
    if (kv.kind === D.V.OPAQUE && kv.typeName &&
        kv.typeName !== 'String' && kv.typeName !== 'Object') {
      return false;
    }
    if (kv.sanitizedFor && (kv.sanitizedFor.has(guardFact) || kv.sanitizedFor.has('num'))) return false;
    if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
        !(kv.typeNames && kv.typeNames.size > 1) && kv.notMatchRe &&
        D.notMatchReExcludesLiteral(kv.notMatchRe, propName)) {
      return false;
    }
    const kp = strPatternOfKey(kv);
    if (kp && !strPatternMatches(kp, propName)) return false;
    return true;
  }

  function keyMatchesSpecialOnlyCoerced(keyVal, propName, guardFact, recvObj) {
    if (recvObj && Array.isArray(recvObj._protoPath) && recvObj._protoPath.length > 0 &&
        recvObj._protoPath.every(p => typeof p === 'string' && p.endsWith(':coerced'))) {
      return true;
    }
    const strExcl = '!str:' + propName;
    const kvs = D.disjunctVariants(keyVal);
    let matched = false;
    for (let ki = 0; ki < kvs.length; ki++) {
      const kv = kvs[ki];
      if (!keyCouldBeSpecial(kv, propName, guardFact)) continue;
      matched = true;
      const exclDirect = !!(
        (kv.sanitizedFor && kv.sanitizedFor.has(strExcl)) ||
        kv.kind === D.V.OBJECT ||
        (kv.kind === D.V.OPAQUE && kv.typeName && kv.typeName !== 'String' && kv.typeName !== 'string')
      );
      if (!exclDirect) return false;
    }
    return matched;
  }

  function resolveSelfLengthDelta(ctx, state, instr) {
    if (!ctx || !ctx.module || !ctx.step.currentFnId || !ctx.frame || !ctx.frame.blockId ||
        !instr || typeof instr.object !== 'string' || typeof instr.key !== 'string') {
      return null;
    }
    const curFn = getFunctionById(ctx.module, ctx.step.currentFnId);
    const defs = curFn && curFn._defs;
    if (!defs) return null;
    const keyDef = defs.get(instr.key);
    if (!keyDef || keyDef.op !== OP.BIN_OP) return null;
    let lenReg = null;
    let delta = 0;
    if (keyDef.operator === '-') {
      const rv = D.getReg(state, keyDef.right);
      if (!rv || rv.kind !== D.V.CONCRETE || typeof rv.value !== 'number' ||
          !Number.isInteger(rv.value) || rv.value < 1) {
        return null;
      }
      lenReg = keyDef.left;
      delta = -rv.value;
    } else if (keyDef.operator === '+') {
      const rv = D.getReg(state, keyDef.right);
      const lv = D.getReg(state, keyDef.left);
      if (rv && rv.kind === D.V.CONCRETE && typeof rv.value === 'number' &&
          Number.isInteger(rv.value) && rv.value <= -1) {
        lenReg = keyDef.left;
        delta = rv.value;
      } else if (lv && lv.kind === D.V.CONCRETE && typeof lv.value === 'number' &&
          Number.isInteger(lv.value) && lv.value <= -1) {
        lenReg = keyDef.right;
        delta = lv.value;
      } else {
        return null;
      }
    } else {
      return null;
    }
    const lenDef = defs.get(lenReg);
    if (!lenDef || lenDef.op !== OP.GET_PROP || lenDef.propName !== 'length' ||
        typeof lenDef.object !== 'string') {
      return null;
    }
    if (instr.object !== lenDef.object && !D.areSameValueRegs(ctx, state, instr.object, lenDef.object)) {
      return null;
    }
    const curBlk = curFn.cfg && curFn.cfg.blocks && curFn.cfg.blocks.get(ctx.frame.blockId);
    if (!curBlk || !Array.isArray(curBlk.instructions)) return null;
    const insList = curBlk.instructions;
    let lenIdx = -1;
    let curIdx = -1;
    for (let i = 0; i < insList.length; i++) {
      if (insList[i] === lenDef) lenIdx = i;
      if (insList[i] === instr) { curIdx = i; break; }
    }
    if (lenIdx === -1 || curIdx === -1 || lenIdx >= curIdx) return null;
    for (let i = lenIdx + 1; i < curIdx; i++) {
      const mid = insList[i];
      if (!mid) continue;
      if (mid === keyDef || mid.op === OP.CONST || mid.op === OP.PHI) continue;
      return null;
    }
    return delta;
  }

  function narrowKeyByArraySelfLength(cell, key, delta, loc) {
    const fl = cell && cell.fields && cell.fields.length;
    if (!fl || fl.kind === D.V.BOTTOM) return null;
    const lVars = D.disjunctVariants(fl);
    let minL = Infinity;
    let maxL = -1;
    for (let vi = 0; vi < lVars.length; vi++) {
      const lv = lVars[vi];
      if (!lv || lv.kind === D.V.BOTTOM) continue;
      if (lv.kind === D.V.CONCRETE && typeof lv.value === 'number' && Number.isFinite(lv.value) && lv.value >= 0) {
        if (lv.value < minL) minL = lv.value;
        if (lv.value > maxL) maxL = lv.value;
      } else if (lv.kind === D.V.INTERVAL && typeof lv.lo === 'number' && Number.isFinite(lv.lo) && lv.lo >= 0) {
        if (lv.lo < minL) minL = lv.lo;
        const vHi = (typeof lv.hi === 'number' && lv.hi >= lv.lo) ? lv.hi : Infinity;
        if (vHi > maxL) maxL = vHi;
      } else if (lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0) {
        for (let oi = 0; oi < lv.values.length; oi++) {
          const ov = lv.values[oi];
          if (typeof ov !== 'number' || !Number.isFinite(ov) || ov < 0) return null;
          if (ov < minL) minL = ov;
          if (ov > maxL) maxL = ov;
        }
      } else {
        return null;
      }
    }
    if (minL === Infinity || maxL < minL) return null;
    let lo = minL + delta;
    let hi = maxL + delta;
    if (key.kind === D.V.INTERVAL) {
      if (typeof key.lo === 'number' && key.lo > lo) lo = key.lo;
      if (typeof key.hi === 'number' && key.hi < hi) hi = key.hi;
    }
    if (lo > hi) return D.bottom();
    if (key.kind === D.V.INTERVAL && key.isInt && key.lo === lo && key.hi === hi) return null;
    let out = lo === hi
      ? D.concrete(lo, 'number', loc, key.labels)
      : D.interval(lo, hi, loc, key.labels, true);
    if (key.assumptionIds && key.assumptionIds.length > 0) out = D.withAssumptionIds(out, key.assumptionIds);
    if (key._via && key._via.length > 0) out = D.withVia(out, key._via);
    if (key.inBoundsOf && key.inBoundsOf.size > 0) {
      out = Object.freeze(Object.assign({}, out, { inBoundsOf: key.inBoundsOf }));
    }
    return out;
  }

  function indexLookupForVariant(ctx, state, obj, instr, loc, resolvedKey) {
    let key = resolvedKey !== undefined ? resolvedKey : D.getReg(state, instr.key);
    if (!obj || obj.kind === D.V.BOTTOM || !key || key.kind === D.V.BOTTOM) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (obj.kind === D.V.CONCRETE && (obj.value === null || obj.value === undefined)) {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return D.setReg(state, instr.dest, D.bottom());
    }
    // ECMA-262 §10.4.2.4: for `arr[arr.length - k]` (including correlated
    // `o[m][o[m].length - k]` via `areSameValueRegs`), each Array variant's
    // own `length` determines its index independently instead of taking the
    // cross-product of one array's length with another array's elements.
    if (obj && obj.kind === D.V.OBJECT && obj.objId && key.kind !== D.V.CONCRETE &&
        instr && typeof instr.object === 'string' && typeof instr.key === 'string') {
      const selfCell = state.heap ? D.overlayGetRaw(state.heap, obj.objId) : null;
      if (selfCell && selfCell.kind === 'Array' && selfCell.fields && selfCell.fields.length) {
        const selfDelta = resolveSelfLengthDelta(ctx, state, instr);
        if (selfDelta !== null) {
          D.overlayGetField(state.heap, obj.objId, 'length');
          const narrowedKey = narrowKeyByArraySelfLength(selfCell, key, selfDelta, loc);
          if (narrowedKey && narrowedKey.kind === D.V.BOTTOM) {
            return D.setReg(state, instr.dest, D.bottom());
          }
          if (narrowedKey) key = narrowedKey;
        }
      }
    }

    // First-class immutable for-in key list (`CAST('forInKeys', obj)`).
    if (obj && obj.kind === D.V.KEY_LIST) {
      const kl = obj.keys;
      const dt = obj.dynTailKeys;
      const dtLen = dt ? dt.length : 0;
      if (key && key.kind === D.V.CONCRETE) {
        const idx = Number(key.value);
        if (Number.isInteger(idx) && idx >= 0) {
          if (idx < kl.length) return D.setReg(state, instr.dest, D.concrete(kl[idx], 'string', loc));
          if (idx < kl.length + dtLen) return D.setReg(state, instr.dest, dt[idx - kl.length]);
        }
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      const parts = [];
      if (kl.length === 1) parts.push(D.concrete(kl[0], 'string', loc));
      else if (kl.length > 1) parts.push(D.oneOf(kl, 'string', loc));
      if (dtLen > 0) {
        for (let di = 0; di < dtLen; di++) parts.push(dt[di]);
      }
      if (parts.length === 0) return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      return D.setReg(state, instr.dest, parts.length === 1 ? parts[0] : D.joinMany(parts, ctx.typeDB));
    }

    // Proxy computed index access (`proxy[k]`): invoke `handler.get` trap if
    // present, otherwise forward to non-Proxy targets without revisiting cycles.
    if (obj && obj.kind === D.V.OBJECT && obj.objId) {
      const pCell = D.overlayGetRaw(state.heap, obj.objId);
      if (pCell && pCell.kind === 'Proxy') {
        return (async () => {
          const chain = resolveProxyChain(state, obj, 'get');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return D.setReg(state, instr.dest, D.bottom());
          }
          if (chain.revoked) state = markMayThrow(state);
          let outState = null;
          let outVal = null;
          const trapKey = toProxyTrapKey(ctx, state, key, loc);
          const savedProxyThrew = ctx.step.instrThrew;
          const preProxyDef = D.isDefiniteThrow(state);
          let anyProxyNormal = false;
          let anyProxyThrew = false;
          let proxyFinalized = false;
          try {
            for (const tr of chain.traps) {
              ctx.step.instrThrew = false;
              const r = await invokeCalleeValue(
                ctx, state, instr, tr.trap, tr.handler,
                [tr.target, trapKey, tr.proxy], loc
              );
              let tDefThrew = !!(ctx.step.instrThrew || (!preProxyDef && D.isDefiniteThrow(r.state)));
              ctx.step.instrThrew = false;
              if (!tDefThrew && trapKey && trapKey.kind === D.V.CONCRETE && typeof trapKey.value === 'string' &&
                  tr.target && tr.target.kind === D.V.OBJECT && tr.target.objId &&
                  r && r.value && r.value.kind !== D.V.BOTTOM) {
                const tCell = D.overlayGet(r.state.heap, tr.target.objId);
                const kName = trapKey.value;
                if (tCell && tCell.nonConfig && tCell.nonConfig.has(kName)) {
                  const hasGetter = !!(tCell.getters && hasOwn(tCell.getters, kName));
                  const isNonWData = !!(tCell.nonWritable && tCell.nonWritable.has(kName) &&
                    tCell.fields && hasOwn(tCell.fields, kName));
                  const isSetterOnly = !hasGetter && !!(tCell.setters && hasOwn(tCell.setters, kName));
                  let invBad = false;
                  if (isSetterOnly) {
                    const rvVars = D.disjunctVariants(r.value);
                    if (rvVars.length > 0 && rvVars.every(v => v && v.kind !== D.V.BOTTOM && !(v.kind === D.V.CONCRETE && v.value === undefined) && v.kind !== D.V.OPAQUE && v.kind !== D.V.TOP)) {
                      invBad = true;
                    }
                  } else if (isNonWData) {
                    const tv0 = tCell.fields[kName];
                    if (tv0 && tv0.kind === D.V.CONCRETE) {
                      const rvVars = D.disjunctVariants(r.value);
                      if (rvVars.length > 0 && rvVars.every(v => v && v.kind === D.V.CONCRETE && !Object.is(v.value, tv0.value))) {
                        invBad = true;
                      }
                    }
                  }
                  if (invBad) {
                    tDefThrew = true;
                    r.state = markDefiniteThrow(ctx, r.state, D.opaque([], 'TypeError', loc), loc);
                    r.value = D.bottom();
                  }
                }
              }
              if (tDefThrew) anyProxyThrew = true;
              else anyProxyNormal = true;
              outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
              outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
            }
            for (const tgt of chain.targets) {
              ctx.step.instrThrew = false;
              const st2 = await indexLookupForVariant(ctx, state, tgt, instr, loc, key);
              const tDefThrew = !!(ctx.step.instrThrew || (!preProxyDef && D.isDefiniteThrow(st2)));
              ctx.step.instrThrew = false;
              if (tDefThrew) anyProxyThrew = true;
              else anyProxyNormal = true;
              const v2 = D.getReg(st2, instr.dest);
              outState = outState ? D.joinStates(outState, st2, ctx.typeDB) : st2;
              outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
            }
            proxyFinalized = true;
            ctx.step.instrThrew = (anyProxyThrew && !anyProxyNormal) ? true : savedProxyThrew;
          } finally {
            if (!proxyFinalized) ctx.step.instrThrew = savedProxyThrew;
          }
          if (outState) {
            return D.setReg(outState, instr.dest, outVal || D.concrete(undefined, undefined, loc));
          }
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        })();
      }
    }

    if (key && key.kind === D.V.DISJUNCT && Array.isArray(key.variants) && key.variants.length > 0) {
      let allFiniteKeyVars = true;
      let hasActiveKeyVar = false;
      for (let ki = 0; ki < key.variants.length; ki++) {
        const kv = key.variants[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        hasActiveKeyVar = true;
        const isSym = kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' && kv.symbolName;
        const isOneOf = kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0;
        const isExact = !(kv.kind === D.V.CONCRETE && kv.value !== null &&
          (typeof kv.value === 'object' || typeof kv.value === 'function' || typeof kv.value === 'symbol')) &&
          exactStrKey(kv) !== null;
        if (!isSym && !isOneOf && !isExact) {
          allFiniteKeyVars = false;
          break;
        }
      }
      if (hasActiveKeyVar && allFiniteKeyVars) {
        const baseSt = D.freezeState(state);
        const savedKeyThrew = ctx.step.instrThrew;
        const preKeyDef = D.isDefiniteThrow(baseSt);
        let anyKeyNormal = false;
        let anyKeyThrew = false;
        const isPureStep = (st) => !!(st &&
          st.heap === baseSt.heap &&
          st.throws === baseSt.throws &&
          st.effects === baseSt.effects &&
          st.path === baseSt.path &&
          st.assumptionIds === baseSt.assumptionIds &&
          st.dynIdx === baseSt.dynIdx &&
          st.mutationEpoch === baseSt.mutationEpoch &&
          st.callStack === baseSt.callStack);
        let accState = null;
        let allPure = true;
        let sawAny = false;
        const vals = [];
        const mergeKeyStep = (st) => {
          const kDefThrew = !!(ctx.step.instrThrew || (!preKeyDef && D.isDefiniteThrow(st)));
          ctx.step.instrThrew = false;
          if (kDefThrew) anyKeyThrew = true;
          else anyKeyNormal = true;
          if (!isPureStep(st)) {
            if (allPure) {
              allPure = false;
              accState = sawAny ? D.joinStates(baseSt, st, ctx.typeDB) : st;
            } else {
              accState = accState ? D.joinStates(accState, st, ctx.typeDB) : st;
            }
          } else if (!allPure) {
            accState = D.joinStates(accState, st, ctx.typeDB);
          }
          sawAny = true;
          const v = D.getReg(st, instr.dest);
          if (v && v.kind !== D.V.BOTTOM) vals.push(v);
        };
        const finishDisjKey = () => {
          ctx.step.instrThrew = (anyKeyThrew && !anyKeyNormal) ? true : savedKeyThrew;
          const targetSt = allPure ? state : (accState || baseSt);
          return D.setReg(targetSt, instr.dest, vals.length > 0 ? D.joinMany(vals, ctx.typeDB) : D.bottom());
        };
        let handedKeyAsync = false;
        let keyFinalized = false;
        try {
          for (let ki = 0; ki < key.variants.length; ki++) {
            const kv = key.variants[ki];
            if (!kv || kv.kind === D.V.BOTTOM) continue;
            ctx.step.instrThrew = false;
            const stepRes = indexLookupForVariant(ctx, baseSt, obj, instr, loc, kv);
            if (stepRes && typeof stepRes.then === 'function') {
              handedKeyAsync = true;
              return (async () => {
                let asyncKeyFinalized = false;
                try {
                  mergeKeyStep(await stepRes);
                  for (let kj = ki + 1; kj < key.variants.length; kj++) {
                    const kv2 = key.variants[kj];
                    if (!kv2 || kv2.kind === D.V.BOTTOM) continue;
                    ctx.step.instrThrew = false;
                    mergeKeyStep(await indexLookupForVariant(ctx, baseSt, obj, instr, loc, kv2));
                  }
                  asyncKeyFinalized = true;
                  return finishDisjKey();
                } finally {
                  if (!asyncKeyFinalized) ctx.step.instrThrew = savedKeyThrew;
                }
              })();
            }
            mergeKeyStep(stepRes);
          }
          keyFinalized = true;
          return finishDisjKey();
        } finally {
          if (!handedKeyAsync && !keyFinalized) ctx.step.instrThrew = savedKeyThrew;
        }
      }
    }

    const exactKStr = exactStrKey(key);
    // Case 1: concrete heap object, concrete scalar key (or well-known Symbol key
    // or exact-length strPattern Opaque key).
    // Honour getters before falling back to direct field/symbol lookup.
    if (obj && obj.kind === D.V.OBJECT && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      const keyStr = isSymKey ? (key.symbolName || 'any') : exactKStr;
      const isNumIdx1 = !isSymKey && /^\d+$/.test(keyStr);
      const cell1 = (isNumIdx1 && state.heap) ? D.overlayGetField(state.heap, obj.objId, 'length') : null;
      const keyInBounds1 = isNumIdx1 &&
        isKeyInBoundsForDenseArray(ctx, cell1, obj.objId, instr.object, key, state.heap);
      const accNs1 = isSymKey ? 'symbol' : 'field';
      const mayAcc1 = !!(ctx && ctx.tamper && ctx.tamper.hasAccessor &&
        (ctx.tamper.accessorPropWildcard ||
          (typeof keyStr === 'string' && ctx.tamper.accessorPropNames.has(accNs1 + '\0' + keyStr))));
      const getters = mayAcc1 ? accessorClosures(state, obj, 'get', keyStr, accNs1) : [];
      if (getters.length > 0) {
        return (async () => {
          let joined = null;
          let newState = state;
          for (const getter of getters) {
            const r = await invokeAccessor(ctx, newState, getter, obj, [], loc);
            newState = r.state;
            const v = r.value || D.concrete(undefined, undefined, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              joined = joined ? D.join(joined, v) : v;
            }
          }
          if (getters.mayMiss) {
            const fv = propLookupForVariant(ctx, newState, obj, {
              object: instr.object,
              propName: keyStr,
              propKind: isSymKey ? 'symbol' : undefined,
              dest: instr.dest,
              keyInBounds: keyInBounds1,
            }, loc);
            if (fv && fv.kind !== D.V.BOTTOM) {
              joined = joined ? D.join(joined, fv) : fv;
            }
          }
          return D.setReg(newState, instr.dest, joined || D.concrete(undefined, undefined, loc));
        })();
      }
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object,
        propName: keyStr,
        propKind: isSymKey ? 'symbol' : undefined,
        dest: instr.dest,
        keyInBounds: keyInBounds1,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }

    // Case 1b: Closure or bound-function own-property computed lookup (`fn[k]`).
    if (obj && (obj.kind === D.V.CLOSURE || obj.boundCall) && obj.fnCell && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      const keyStr = isSymKey ? (key.symbolName || 'any') : exactKStr;
      if (isSymKey) {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: keyStr, propKind: 'symbol', dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      const cell = D.overlayGetField(state.heap, obj.fnCell, keyStr);
      if (cell && cell.fields && cell.fields[keyStr] !== undefined) {
        return D.setReg(state, instr.dest, cell.fields[keyStr]);
      }
      if (keyStr === 'prototype') {
        return D.setReg(state, instr.dest, D.objectRef(obj.fnCell + ':proto', 'Object', loc));
      }
      // `fn["call"]`, `fn["length"]`, … resolve exactly like the dotted form.
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object, propName: keyStr, dest: instr.dest,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }

    // Concrete string indexed by concrete integer (`"abc"[0]`) or property / Symbol.
    if (obj && obj.kind === D.V.CONCRETE && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      if (!isSymKey && typeof obj.value === 'string') {
        const idx = Number(exactKStr);
        if (Number.isInteger(idx) && idx >= 0 && idx < obj.value.length && String(idx) === exactKStr) {
          return D.setReg(state, instr.dest, D.concrete(obj.value[idx], 'string', loc, obj.labels));
        }
      }
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object,
        propName: isSymKey ? (key.symbolName || 'any') : exactKStr,
        propKind: isSymKey ? 'symbol' : undefined,
        dest: instr.dest,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }
    if (obj && obj.kind === D.V.ONE_OF && Array.isArray(obj.values) && obj.values.length > 0 && key &&
        (exactKStr !== null || (key.kind === D.V.OPAQUE && key.typeName === 'Symbol'))) {
      const isSymKey = key.kind === D.V.OPAQUE && key.typeName === 'Symbol';
      const parts = [];
      let sawNullish = false;
      for (let i = 0; i < obj.values.length; i++) {
        const val = obj.values[i];
        if (val === null || val === undefined) { sawNullish = true; continue; }
        if (!isSymKey && typeof val === 'string') {
          const idx = Number(exactKStr);
          if (Number.isInteger(idx) && idx >= 0 && idx < val.length && String(idx) === exactKStr) {
            let ch = D.concrete(val[idx], 'string', loc, obj.labels);
            if (obj.assumptionIds && obj.assumptionIds.length > 0) ch = D.withAssumptionIds(ch, obj.assumptionIds);
            parts.push(ch);
            continue;
          }
        }
        let cv = D.concrete(val, typeof val, loc, obj.labels);
        if (obj.assumptionIds && obj.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, obj.assumptionIds);
        const r = propLookupForVariant(ctx, state, cv, {
          object: instr.object,
          propName: isSymKey ? (key.symbolName || 'any') : exactKStr,
          propKind: isSymKey ? 'symbol' : undefined,
          dest: instr.dest,
        }, loc);
        if (r && r.kind !== D.V.BOTTOM) parts.push(r);
      }
      if (sawNullish) {
        if (parts.length === 0) {
          return D.setReg(markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc), instr.dest, D.bottom());
        }
        state = markMayThrow(state);
      }
      return D.setReg(state, instr.dest, parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom());
    }
    if (obj && obj.kind === D.V.CONCRETE && typeof obj.value === 'string' && key) {
      const kPat = strPatternOfKey(key);
      if (kPat && !builtinProtoHasUnknown(state, 'String')) {
        let canMatch = false;
        const knownProps = KNOWN_PRIM_PROTO_PROPS.String;
        for (const p of knownProps) {
          if (strPatternMatches(kPat, p)) { canMatch = true; break; }
        }
        if (!canMatch) {
          for (let si = 0; si < obj.value.length && si < 128; si++) {
            if (strPatternMatches(kPat, String(si))) { canMatch = true; break; }
          }
          if (!canMatch && obj.value.length >= 128 &&
              (kPat.prefix.length === 0 || /^\d+$/.test(kPat.prefix)) &&
              (kPat.suffix.length === 0 || /^\d+$/.test(kPat.suffix))) {
            canMatch = true;
          }
        }
        if (!canMatch && state.heap) {
          const strChain = dynamicProtoChainIds(ctx, state, ['builtin:String.prototype']);
          if (strChain.unknown) canMatch = true;
          const protoIds = strChain.ids;
          for (let pi = 0; pi < protoIds.length && !canMatch; pi++) {
            const pc = D.overlayGet(state.heap, protoIds[pi]);
            if (!pc) continue;
            if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'computedWrite')) { canMatch = true; break; }
            if (pc.fields) {
              for (const pk in pc.fields) {
                if (strPatternMatches(kPat, pk)) { canMatch = true; break; }
              }
            }
            if (!canMatch && pc.getters) {
              for (const pk in pc.getters) {
                if (strPatternMatches(kPat, pk)) { canMatch = true; break; }
              }
            }
          }
        }
        if (!canMatch) {
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
      }
    }

    // Cases 2-4: concrete heap object, NARROWABLE non-concrete
    // key. We use the key's may-be lattice to enumerate only
    // the fields the read can actually pick. When the
    // enumeration covers a finite set of keys, the result is
    // the join of ONLY those fields — no assumption needed,
    // the read is precise with respect to the lattice. We
    // only fall back to "join every field + raise
    // imprecise-index" when the key is truly opaque.
    //
    // Supported narrowing:
    //
    //   * Case 2  key: OneOf [v1, v2, …] (primitive values) →
    //             look up each value as a string key.
    //   * Case 3  key: Interval(lo, hi) → look up each integer
    //             in [lo, hi] clipped to field existence.
    //   * Case 4  key: StrPattern (future) — currently falls
    //             through to the opaque fallback.
    //
    // Cases 2 and 3 DO NOT raise any assumption. They are as
    // precise as the lattice allows and produce the exact set
    // of values the read can return.
    if (obj && obj.kind === D.V.OBJECT) {
      // ECMA-262 §§20.1.3, 20.2.3, 23.1.3, 22.1.3, 21.1.3, 20.3.3:
      // Closed standard built-in prototypes (`Object.prototype`, `Function.prototype`,
      // `Array.prototype`, `String.prototype`, `Number.prototype`, `Boolean.prototype`)
      // have well-defined built-in members even before any user write allocates a
      // heap cell for them. Handle dynamic non-Symbol indexing directly so
      // `Object.prototype[k]` / `Function.prototype[k]` never fall through to an
      // untyped `Opaque(null)` with `REASONS.UNIMPLEMENTED`.
      if (typeof obj.objId === 'string' && obj.objId.startsWith('builtin:') &&
          obj.objId.endsWith('.prototype')) {
        const bpType = obj.objId.slice('builtin:'.length, -'.prototype'.length);
        const STD_CLOSED_PROTOS = {
          Object: true, Function: true, Array: true, String: true, Number: true, Boolean: true,
        };
        if (hasOwn(STD_CLOSED_PROTOS, bpType) && key && key.kind !== D.V.BOTTOM) {
          if (key.kind === D.V.ONE_OF && Array.isArray(key.values)) {
            let hasBpGetter = false;
            if (ctx && ctx.tamper && ctx.tamper.hasAccessor) {
              for (let ki = 0; ki < key.values.length; ki++) {
                const ks = String(key.values[ki]);
                if (!ctx.tamper.accessorPropWildcard && !ctx.tamper.accessorPropNames.has('field\0' + ks)) continue;
                if (accessorClosures(state, obj, 'get', ks, 'field').length > 0) {
                  hasBpGetter = true;
                  break;
                }
              }
            }
            if (hasBpGetter) {
              return (async () => {
                const collected = [];
                let newState = state;
                for (const kv of key.values) {
                  const ks = String(kv);
                  const getters = accessorClosures(newState, obj, 'get', ks, 'field');
                  if (getters.length > 0) {
                    for (const getter of getters) {
                      const r = await invokeAccessor(ctx, newState, getter, obj, [], loc);
                      newState = r.state;
                      collected.push(r.value || D.concrete(undefined, undefined, loc));
                    }
                    if (getters.mayMiss) {
                      collected.push(propLookupForVariant(ctx, newState, obj, {
                        object: instr.object, propName: ks, dest: instr.dest,
                      }, loc));
                    }
                  } else {
                    collected.push(propLookupForVariant(ctx, newState, obj, {
                      object: instr.object, propName: ks, dest: instr.dest,
                    }, loc));
                  }
                }
                if (collected.length > 0) {
                  const joined = D.joinMany(collected, ctx.typeDB);
                  if (joined && joined.kind !== D.V.BOTTOM) return D.setReg(newState, instr.dest, joined);
                }
                return D.setReg(newState, instr.dest, D.bottom());
              })();
            }
            const collected = [];
            for (const kv of key.values) {
              collected.push(propLookupForVariant(ctx, state, obj, {
                object: instr.object, propName: String(kv), dest: instr.dest,
              }, loc));
            }
            if (collected.length > 0) {
              const joined = D.joinMany(collected, ctx.typeDB);
              if (joined && joined.kind !== D.V.BOTTOM) return D.setReg(state, instr.dest, joined);
            }
          }
          const keyCouldBeSymBp = indexKeyCouldBeSymbol(ctx, state, key);
          {
            const readPatBp = strPatternOfKey(key);
            const bpCell0 = state.heap ? D.overlayGet(state.heap, obj.objId) : null;
            const bpHasDeleted = !!(bpCell0 && D.cellMeta(bpCell0, 'hasDeletedProp'));
            const bpRecvRefTok = (instr && instr.object != null)
              ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
              : null;
            const bpKeyVars = D.disjunctVariants(key);
            const bpIsOwnKey = !bpHasDeleted && bpKeyVars.length > 0 &&
              bpKeyVars.every((kv) => !!(kv && kv.ownKeyOf && (
                kv.ownKeyOf.has(obj.objId) || (bpRecvRefTok && kv.ownKeyOf.has(bpRecvRefTok))
              )));
            const opCell0 = (!bpIsOwnKey && bpType !== 'Object' && state.heap)
              ? D.overlayGet(state.heap, 'builtin:Object.prototype')
              : null;
            const bpChainHasDeleted = bpHasDeleted || !!(opCell0 && D.cellMeta(opCell0, 'hasDeletedProp'));
            // ECMA-262 §17 & §14.7.5.9: every built-in property on standard
            // intrinsic prototypes (`constructor`, `__proto__`, methods,
            // `length`, `name`) is non-enumerable. When `key` is proven to come
            // from `for..in` or `Object.keys` on this receiver (with no
            // intervening `delete` or opaque metadata mutation), only user-added
            // enumerable properties on the prototype (or its chain if not
            // `ownKeyOf`) can be read.
            const bpIsEnumKey = !bpChainHasDeleted && !(ctx && ctx.opaque.metaMutated) &&
              bpKeyVars.length > 0 &&
              bpKeyVars.every((kv) => !!(kv && kv.forInOf && (
                kv.forInOf.has(obj.objId) || (bpRecvRefTok && kv.forInOf.has(bpRecvRefTok))
              )));
            const bpQueue = [obj.objId];
            if (!bpIsOwnKey && bpType !== 'Object') bpQueue.push('builtin:Object.prototype');
            const bpVisited = new Set(bpQueue);
            let bpChainDynEnum = false;
            let bpHasUndefEnumField = false;
            const bpEnumPropSet = bpIsEnumKey ? new Set() : null;
            if (bpIsEnumKey) {
              // Pre-walk the materialized cells in `bpQueue` (including any
              // user prototypes installed via `setPrototypeOf`) so we know
              // whether any intrinsic was redefined enumerable or dynamically written.
              for (let qi = 0; qi < bpQueue.length; qi++) {
                const pid = bpQueue[qi];
                const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                if (!pc) continue;
                if (D.cellMeta(pc, 'hasDeletedProp') || D.cellMeta(pc, 'hasAccessor') ||
                    D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'any') ||
                    D.cellMeta(pc, 'opaqueSource') || pc.protoUnknown) {
                  bpChainDynEnum = true;
                }
                if (pc.fields) {
                  for (const pk in pc.fields) {
                    if (pc.nonEnum && pc.nonEnum.has(pk)) continue;
                    bpEnumPropSet.add(pk);
                    const fv = pc.fields[pk];
                    if (fv && fv.kind === D.V.CONCRETE && fv.value === undefined) {
                      bpHasUndefEnumField = true;
                    }
                  }
                }
                if (pc.getters) {
                  for (const pk in pc.getters) {
                    if (pc.nonEnum && pc.nonEnum.has(pk)) continue;
                    bpEnumPropSet.add(pk);
                  }
                }
                if (!bpIsOwnKey) {
                  const nextProtos = D.cellProtos(pc);
                  for (let npi = 0; npi < nextProtos.length; npi++) {
                    const np = nextProtos[npi];
                    if (np && !bpVisited.has(np)) { bpVisited.add(np); bpQueue.push(np); }
                  }
                }
              }
            }
            const out = [];
            if (!bpIsEnumKey || bpChainDynEnum) {
              out.push(D.concrete(undefined, undefined, loc));
            }
            if (!isDefinitelyNumberVal(key) && (!bpIsEnumKey || bpChainDynEnum || bpHasUndefEnumField)) {
              const canEmitExactObjProtoMethods = bpType === 'Object' && !keyCouldBeSymBp &&
                (!bpCell0 || (!bpCell0.protoUnknown && D.cellProtoIds(bpCell0).every(p => p === null)));
              if (canEmitExactObjProtoMethods) {
                for (let mi = 0; mi < OBJECT_PROTO_METHOD_KEYS.length; mi++) {
                  const mk = OBJECT_PROTO_METHOD_KEYS[mi];
                  if (bpIsEnumKey && !bpChainDynEnum && !(bpEnumPropSet && bpEnumPropSet.has(mk))) continue;
                  if (readPatBp && !strPatternMatches(readPatBp, mk)) continue;
                  if (!numericKeyCouldMatchProp(key, mk)) continue;
                  if (!cwKeyCouldMatchProp(key, mk)) continue;
                  if (bpCell0 && bpCell0.deleted && bpCell0.deleted.has(mk)) continue;
                  if (bpCell0 && bpCell0.fields && hasOwn(bpCell0.fields, mk) &&
                      !(bpCell0.maybeAbsentFields && bpCell0.maybeAbsentFields.has(mk))) continue;
                  out.push(D.boundMethod('Object', mk, loc, obj.labels, obj.assumptionIds));
                }
              } else {
                out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
              }
            }
            if (keyCouldBeSymBp && bpType === 'Array' && !bpIsEnumKey) {
              // ECMA-262 §23.1.3.37: %Array.prototype%[@@unscopables] is an
              // OrdinaryObjectCreate(null) with only boolean `true` own data
              // properties (no Symbol keys, no custom @@toStringTag). When
              // opaque metadata/closure flags are unmutated, it remains strictly
              // inside the `jsonOrProto` closure.
              const arrProtoCell = state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
              const arrUnscopOverridden = !!(arrProtoCell && (
                (arrProtoCell.symbols && hasOwn(arrProtoCell.symbols, 'unscopables')) ||
                (arrProtoCell.symbolGetters && hasOwn(arrProtoCell.symbolGetters, 'unscopables')) ||
                D.cellMeta(arrProtoCell, 'anySymbol')
              ));
              const unscopExtra = (!(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) && !arrUnscopOverridden)
                ? { notArray: true, jsonOrProto: true }
                : { notArray: true };
              out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Object', loc), unscopExtra)));
            }
            const keyIsPrimBp = !!(key && key.kind !== D.V.BOTTOM &&
              D.disjunctVariants(key).every((kv) => {
                if (!kv || kv.kind === D.V.BOTTOM) return true;
                if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
                if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
                if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
                if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                    kv.typeName === 'Number' || kv.typeName === 'number' ||
                    kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                    kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                    kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
                return false;
              }));
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('constructor')) &&
                keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                (!readPatBp || strPatternMatches(readPatBp, 'constructor')) &&
                numericKeyCouldMatchProp(key, 'constructor')) {
              const ctorV = builtinCtorValue(ctx, bpType, loc);
              if (ctorV) {
                const taggedCtor = keyIsPrimBp
                  ? Object.freeze(Object.assign({}, ctorV, { implicitProtoKey: 'constructor' }))
                  : ctorV;
                out.push(taggedCtor);
              }
            }
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('__proto__')) &&
                keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
                (!readPatBp || strPatternMatches(readPatBp, '__proto__')) &&
                numericKeyCouldMatchProp(key, '__proto__')) {
              const bpProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
              const tagBpProto = (v) => (keyIsPrimBp &&
                v && (v.kind === D.V.OBJECT || v.kind === D.V.OPAQUE))
                ? Object.freeze(Object.assign({}, v, { implicitProtoKey: '__proto__' }))
                : v;
              // §10.1.1 [[GetPrototypeOf]] of the intrinsic reflects any
              // setPrototypeOf / Annex B `__proto__` mutation recorded on its cell.
              const bpCell = bpCell0;
              const bpProtos = bpCell ? D.cellProtos(bpCell) : [];
              if (bpCell && (bpProtos.length > 0 || bpCell.protoUnknown || bpCell.nullProto)) {
                for (let bpi = 0; bpi < bpProtos.length; bpi++) {
                  out.push(bpProtos[bpi] === null
                    ? D.concrete(null, 'null', loc)
                    : tagBpProto(D.withProtoPath(D.objectRef(bpProtos[bpi], protoRefTypeName(state, bpProtos[bpi]), loc), bpProtoTag)));
                }
                if (bpCell.nullProto) out.push(D.concrete(null, 'null', loc));
                if (bpCell.protoUnknown) {
                  const bpPo = D.cellMeta(bpCell, 'protoOpaque');
                  out.push(tagBpProto((bpPo && bpPo.kind !== D.V.BOTTOM) ? D.withProtoPath(bpPo, bpProtoTag) : D.opaque([], null, loc)));
                }
              } else if (bpType === 'Object') {
                out.push(D.concrete(null, 'null', loc));
              } else {
                out.push(tagBpProto(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), bpProtoTag)));
              }
            }
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('length')) &&
                (bpType === 'Function' || bpType === 'Array' || bpType === 'String') &&
                (!readPatBp || strPatternMatches(readPatBp, 'length')) &&
                numericKeyCouldMatchProp(key, 'length')) {
              out.push(D.concrete(0, 'number', loc));
            }
            if ((!bpIsEnumKey || bpChainDynEnum || bpEnumPropSet.has('name')) &&
                bpType === 'Function' &&
                (!readPatBp || strPatternMatches(readPatBp, 'name')) &&
                numericKeyCouldMatchProp(key, 'name')) {
              out.push(D.concrete('', 'string', loc));
            }
            const bpDedup = (!bpIsEnumKey && !bpIsOwnKey && ctx && ctx.step.idxProtoDedup &&
              ctx.step.idxProtoDedup.heap === state.heap && ctx.step.idxProtoDedup.key === key)
              ? ctx.step.idxProtoDedup : null;
            for (let bqi = 0; bqi < bpQueue.length; bqi++) {
              const pid = bpQueue[bqi];
              const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
              if (!pc) continue;
              if (bpDedup) {
                const dkS = 'B:S:' + pid;
                const dk = keyCouldBeSymBp ? dkS : ('B:N:' + pid);
                if (bpDedup.seen.has(dkS) || (!keyCouldBeSymBp && bpDedup.seen.has(dk))) {
                  const nextProtos = D.cellProtos(pc);
                  for (let npi = 0; npi < nextProtos.length; npi++) {
                    const np = nextProtos[npi];
                    if (np && !bpVisited.has(np)) { bpVisited.add(np); bpQueue.push(np); }
                  }
                  continue;
                }
                bpDedup.seen.add(dk);
              }
              const isBuiltinPid = typeof pid === 'string' && pid.startsWith('builtin:');
              if (D.cellMeta(pc, 'hasAccessor')) {
                out.push(D.opaque([], null, loc));
              } else if (pc.protoUnknown) {
                const pcPo = D.cellMeta(pc, 'protoOpaque');
                if (pcPo && pcPo.kind !== D.V.BOTTOM) {
                  out.push(protoOpaqueReadValue(ctx, state, pcPo, loc, keyCouldBeSymBp));
                } else {
                  out.push(D.opaque([], null, loc));
                }
              }
              if (pc.fields) {
                for (const pk in pc.fields) {
                  if (bpIsEnumKey && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readPatBp && !strPatternMatches(readPatBp, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  let fv = pc.fields[pk];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    if (isBuiltinPid) fv = tagProtoPollutionRead(ctx, fv, pid, pk, loc);
                    if (keyIsPrimBp) fv = tagSpecialFieldImplicitKey(fv, pk, loc, ctx.typeDB);
                    out.push(fv);
                  }
                }
              }
              if (pc.getters) {
                for (const pk in pc.getters) {
                  if (bpIsEnumKey && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readPatBp && !strPatternMatches(readPatBp, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  out.push(D.opaque([], null, loc));
                }
              }
              const pOpaqueSrc = D.cellMeta(pc, 'opaqueSource');
              if (pOpaqueSrc && pOpaqueSrc.kind !== D.V.BOTTOM) {
                out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pOpaqueSrc, pid, null, loc) : pOpaqueSrc);
              }
              const pAny = D.cellMeta(pc, 'any');
              if (pAny && pAny.kind !== D.V.BOTTOM) {
                out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pAny, pid, null, loc) : pAny);
              }
              const pCw = D.cellMeta(pc, 'computedWrite');
              if (pCw && pCw.kind !== D.V.BOTTOM) {
                const pCwKey = D.cellMeta(pc, 'computedWriteKey');
                const pCwPat = pCwKey ? strPatternOfKey(pCwKey) : null;
                if (!keyDisjointFromPattern(key, readPatBp, pCwPat)) {
                  const effPCw = narrowComputedWriteForKey(pc, pCw, key, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
                  if (effPCw) out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, effPCw, pid, null, loc) : effPCw);
                }
              }
              if (keyCouldBeSymBp && !bpIsEnumKey) {
                if (pc.symbols) {
                  for (const sk in pc.symbols) {
                    const sv = pc.symbols[sk];
                    if (sv && sv.kind !== D.V.BOTTOM) out.push(sv);
                  }
                }
                if (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0) {
                  out.push(D.opaque([], null, loc));
                }
                const pAnySym = D.cellMeta(pc, 'anySymbol');
                if (pAnySym && pAnySym.kind !== D.V.BOTTOM) out.push(pAnySym);
              }
              if (!bpIsOwnKey) {
                const nextProtos = D.cellProtos(pc);
                for (let npi = 0; npi < nextProtos.length; npi++) {
                  const np = nextProtos[npi];
                  if (np && !bpVisited.has(np)) { bpVisited.add(np); bpQueue.push(np); }
                }
              }
            }
            if (out.length === 0) return D.setReg(state, instr.dest, D.bottom());
            return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, out));
          }
        }
      }
      const cell = D.overlayGet(state.heap, obj.objId);
      if (cell && cell.fields) {
        const keyInBoundsDense = isKeyInBoundsForDenseArray(ctx, cell, obj.objId, instr.object, key, state.heap);
        const lookup = (keyStr) => propLookupForVariant(ctx, state, obj, {
          object: instr.object,
          propName: keyStr,
          dest: instr.dest,
          keyInBounds: keyInBoundsDense && /^\d+$/.test(keyStr),
        }, loc);

        // Case 2: OneOf key.
        if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values)) {
          let hasOneOfGetter = false;
          if (ctx && ctx.tamper && ctx.tamper.hasAccessor) {
            for (let ki = 0; ki < key.values.length; ki++) {
              const ks = String(key.values[ki]);
              if (!ctx.tamper.accessorPropWildcard && !ctx.tamper.accessorPropNames.has('field\0' + ks)) continue;
              if (accessorClosures(state, obj, 'get', ks, 'field').length > 0) {
                hasOneOfGetter = true;
                break;
              }
            }
          }
          if (hasOneOfGetter) {
            return (async () => {
              const collected = [];
              let newState = state;
              for (const kv of key.values) {
                const ks = String(kv);
                const getters = accessorClosures(newState, obj, 'get', ks, 'field');
                if (getters.length > 0) {
                  for (const getter of getters) {
                    const r = await invokeAccessor(ctx, newState, getter, obj, [], loc);
                    newState = r.state;
                    collected.push(r.value || D.concrete(undefined, undefined, loc));
                  }
                  if (getters.mayMiss) collected.push(lookup(ks));
                } else {
                  collected.push(lookup(ks));
                }
              }
              if (collected.length > 0) {
                const joined = D.joinMany(collected, ctx.typeDB);
                if (joined && joined.kind !== D.V.BOTTOM) return D.setReg(newState, instr.dest, joined);
              }
              return D.setReg(newState, instr.dest, D.bottom());
            })();
          }
          const collected = [];
          for (const kv of key.values) {
            collected.push(lookup(String(kv)));
          }
          if (collected.length > 0) {
            const joined = D.joinMany(collected, ctx.typeDB);
            if (joined && joined.kind !== D.V.BOTTOM) return D.setReg(state, instr.dest, joined);
          }
        }

        // Case 3: Interval key. We iterate the CELL's existing
        // numeric-named fields, not the interval indices —
        // that way the cost is bounded by heap structure (the
        // number of fields the cell actually holds) rather
        // than by a magic cap on interval width, and an
        // Interval(0, +Infinity) on a 3-element array does
        // the right thing: it picks up fields 0/1/2 and unions
        // `undefined` when bounds extend outside the populated range.
        if (key && key.kind === D.V.INTERVAL &&
            typeof key.lo === 'number' && typeof key.hi === 'number') {
          const collected = [];
          let inRangeCount = 0;
          for (const k in cell.fields) {
            const n = Number(k);
            if (!Number.isFinite(n) || !Number.isInteger(n) || String(n) !== k) continue;
            if (n < key.lo || n > key.hi) continue;
            const fv = cell.fields[k];
            if (!fv) continue;
            collected.push(fv);
            inRangeCount++;
          }
          const cellAny = (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray')
            ? D.cellMeta(cell, 'any') : null;
          if (cellAny) collected.push(cellAny);
          const maxFieldKey = highestNumericKey(cell.fields);
          const coveredInBounds = keyInBoundsDense && collected.length > 0 &&
            (!!cellAny || !!cell.denseBounded || (maxFieldKey !== null && key.lo >= 0 && key.hi <= maxFieldKey));
          const rangeSpansMissing = !coveredInBounds && (
            maxFieldKey === null ||
            key.lo < 0 ||
            key.hi > maxFieldKey ||
            (Number.isFinite(key.lo) && Number.isFinite(key.hi) &&
              (Math.floor(key.hi) - Math.ceil(key.lo) + 1) > inRangeCount)
          );
          if (rangeSpansMissing) {
            collected.push(D.concrete(undefined, undefined, loc));
          }
          if (collected.length > 0) return D.setReg(state, instr.dest, D.joinMany(collected, ctx.typeDB));
        }

        // Case 5 (fallback): key is Opaque / Top / StrPattern /
        // an unbounded Interval. Handle Set and Map iteration
        // cleanly, and otherwise join every data field as a sound
        // over-approximation.
        if (cell.kind === 'Set' || cell.kind === 'Generator' || cell.kind === 'Iterator') {
          const elems = collectSetElements(cell);
          if (elems.joined) {
            return D.setReg(state, instr.dest, elems.joined);
          }
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
        if (cell.kind === 'Map' || cell.kind === 'WeakMap') {
          const info = collectMapEntries(cell, loc);
          if (info.joinedVals) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'me',
              [info.joinedKeys || D.opaque([], null, loc), info.joinedVals], 2, loc
            );
            return D.setReg(pair.state, instr.dest, pair.ref);
          }
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
        if (cell.kind === 'URLSearchParams' || cell.kind === 'FormData' || cell.kind === 'Headers') {
          const fallbackLabel = cell.kind === 'URLSearchParams' ? 'url'
            : (cell.kind === 'FormData' ? 'postMessage' : 'network');
          let joinedK = null;
          let joinedV = null;
          if (cell.entries) {
            for (const k in cell.entries) {
              const kv = D.concrete(k, 'string', loc);
              const fv = cell.entries[k];
              joinedK = joinedK ? D.join(joinedK, kv) : kv;
              joinedV = joinedV ? D.join(joinedV, fv) : fv;
            }
          }
          const anyEntry = D.cellMeta(cell, 'any');
          const keysEntry = D.cellMeta(cell, 'keys');
          if (keysEntry) {
            joinedK = joinedK ? D.join(joinedK, keysEntry) : keysEntry;
          }
          if (anyEntry) {
            if (!keysEntry) joinedK = joinedK ? D.join(joinedK, D.opaque([], 'String', loc)) : D.opaque([], 'String', loc);
            joinedV = joinedV ? D.join(joinedV, anyEntry) : anyEntry;
          }
          if (D.cellMeta(cell, 'tainted')) {
            const taintedVal = D.opaque(obj.assumptionIds || [], 'String', loc,
              mergeLabelSets(obj.labels, D.freezeSet([fallbackLabel])));
            joinedK = joinedK ? D.join(joinedK, taintedVal) : taintedVal;
            joinedV = joinedV ? D.join(joinedV, taintedVal) : taintedVal;
          }
          if (joinedV || joinedK) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'pe',
              [joinedK || D.opaque([], 'String', loc), joinedV || D.opaque([], 'String', loc)], 2, loc
            );
            return D.setReg(pair.state, instr.dest, pair.ref);
          }
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
        // ECMA-262 §10.4.5.4 (`TypedArray.[[Get]]`): canonical numeric index
        // reads on a TypedArray NEVER delegate to `[[Prototype]]`; valid
        // integer indices return the element (Number/BigInt) and out-of-bounds
        // or non-integer numeric indices return `undefined`.
        if (cell.kind === 'TypedArray' && key && key.kind !== D.V.BOTTOM) {
          const isNumVariant = (kv) => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.INTERVAL) return true;
            if (kv.kind === D.V.CONCRETE) return typeof kv.value === 'number';
            if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
              return kv.values.every(x => typeof x === 'number');
            }
            if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
            return false;
          };
          if (D.disjunctVariants(key).every(isNumVariant)) {
            const taCollected = [];
            for (const k in cell.fields) {
              if (!/^\d+$/.test(k)) continue;
              const fv = cell.fields[k];
              if (fv && fv.kind !== D.V.BOTTOM) taCollected.push(fv);
            }
            const taAny = D.cellMeta(cell, 'any');
            if (taAny && taAny.kind !== D.V.BOTTOM) taCollected.push(taAny);
            if (cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
              const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
              if (bc && bc.kind === 'ArrayBuffer') {
                const bAny = D.cellMeta(bc, 'any');
                const bWriter = D.cellMeta(bc, 'writer');
                const exclusiveSelf = !!(bWriter && bWriter.kind === D.V.CONCRETE && bWriter.value === obj.objId);
                if (!exclusiveSelf && bAny && bAny.kind !== D.V.BOTTOM) taCollected.push(bAny);
              }
            }
            if (taCollected.length === 0) {
              const elemType = (obj.typeName === 'BigInt64Array' || obj.typeName === 'BigUint64Array')
                ? 'BigInt' : 'Number';
              taCollected.push(D.opaque(obj.assumptionIds || [], elemType, loc, obj.labels));
            }
            taCollected.push(D.concrete(undefined, undefined, loc));
            return D.setReg(state, instr.dest, D.joinMany(taCollected, ctx.typeDB));
          }
        }
        if (key && key.singletonKeyId && ctx && ctx.alloc &&
            !ctx.alloc.multiSingletonKeyIds.has(key.singletonKeyId) &&
            (cell.kind === 'Object' || cell.kind === 'object') &&
            !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'widened') &&
            !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'hasAccessor') &&
            !(cell.getters && Object.keys(cell.getters).length > 0)) {
          const skVal = D.cellMeta(cell, 'sk:' + key.singletonKeyId);
          if (skVal && skVal.kind !== D.V.BOTTOM) {
            return D.setReg(state, instr.dest, skVal);
          }
        }
        const isArrayCell = cell.kind === 'Array' || cell.kind === 'Arguments' || obj.typeName === 'Array';
        const readKeyPat = strPatternOfKey(key);
        const collected = [];
        let protoDedupHit = false;
        const keyExcludesOwnName = (propName) => {
          if (propName === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) return true;
          if (propName === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) return true;
          if (propName === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) return true;
          if (key && key.kind !== D.V.BOTTOM) {
            const excl = '!str:' + propName;
            const kvs = D.disjunctVariants(key);
            if (kvs.length > 0 && kvs.every(kv => kv && kv.sanitizedFor && kv.sanitizedFor.has(excl))) return true;
          }
          return false;
        };
        const keyIsPrimObj = !!(key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every((kv) => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.CONCRETE) {
              return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
            }
            if (kv.kind === D.V.ONE_OF) {
              return Array.isArray(kv.values) &&
                kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
            }
            if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
            if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                kv.typeName === 'Number' || kv.typeName === 'number' ||
                kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
            return false;
          }));
        for (const k in cell.fields) {
          if (isArrayCell && k === 'length') continue;
          if (readKeyPat && !strPatternMatches(readKeyPat, k)) continue;
          if (!numericKeyCouldMatchProp(key, k)) continue;
          if (keyExcludesOwnName(k)) continue;
          let fv = cell.fields[k];
          if (!fv) continue;
          if (keyIsPrimObj) fv = tagSpecialFieldImplicitKey(fv, k, loc, ctx.typeDB);
          collected.push(fv);
        }
        let pendingGetters = null;
        if (cell.getters) {
          for (const gk in cell.getters) {
            if (isArrayCell && gk === 'length') continue;
            if (readKeyPat && !strPatternMatches(readKeyPat, gk)) continue;
            if (!numericKeyCouldMatchProp(key, gk)) continue;
            if (keyExcludesOwnName(gk)) continue;
            const gVal = cell.getters[gk];
            const gVars = gVal ? D.disjunctVariants(gVal) : [];
            let invokedAny = false;
            let hasNonClosure = false;
            for (let gi = 0; gi < gVars.length; gi++) {
              const gv = gVars[gi];
              if (!gv || gv.kind === D.V.BOTTOM) continue;
              if (gv.kind === D.V.CLOSURE || gv.kind === D.V.BOUND_METHOD || gv.boundCall) {
                invokedAny = true;
                if (!pendingGetters) pendingGetters = [];
                pendingGetters.push({ gv, isBuiltinPid: false, pid: null, pk: null });
              } else if (!(gv.kind === D.V.CONCRETE && gv.value === undefined)) {
                hasNonClosure = true;
              }
            }
            if (!invokedAny || hasNonClosure) {
              collected.push(D.opaque([], null, loc));
            }
          }
        }
        // ECMA-262 §B.2.2.1 (`Object.prototype.__proto__`) and §20.1.3.1
        // (`Object.prototype.constructor`): reading `obj[key]` on a plain object
        // inheriting from `Object.prototype` with an unguarded attacker-controlled
        // string key can resolve the object's [[Prototype]] or `%Object%`.
        // When `key` is guaranteed to be an own key of this exact non-summary
        // object (e.g. from `Object.keys(obj)` with no intervening `delete`),
        // ECMA-262 §10.1.8 resolves strictly to an own property of `obj`.
        const recvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const isOwnKeyVariant = (kv) => {
          if (!obj || !obj.objId || D.cellMeta(cell, 'hasDeletedProp') || !kv || !kv.ownKeyOf) return false;
          if (recvRefTok && kv.ownKeyOf.has(recvRefTok)) return true;
          if (kv.ownKeyOf.has(obj.objId)) {
            D.noteAuxMetaRead(state.heap, obj.objId, D.AUX_META_IS_SUMMARY);
            return !cell.isSummary;
          }
          return false;
        };
        const isForInKeyVariant = (kv) => {
          if (!obj || !obj.objId || D.cellMeta(cell, 'hasDeletedProp') || !kv || !kv.forInOf) return false;
          if (recvRefTok && kv.forInOf.has(recvRefTok)) return true;
          if (kv.forInOf.has(obj.objId)) {
            D.noteAuxMetaRead(state.heap, obj.objId, D.AUX_META_IS_SUMMARY);
            return !cell.isSummary;
          }
          return false;
        };
        const keyVariantsForProto = (key && key.kind !== D.V.BOTTOM)
          ? D.disjunctVariants(key).filter((kv) => !isOwnKeyVariant(kv))
          : [];
        const keyIsOwnOfObj = !!(key && key.kind !== D.V.BOTTOM && keyVariantsForProto.length === 0);
        const keyIsForInOfObj = !keyIsOwnOfObj && keyVariantsForProto.length > 0 &&
          keyVariantsForProto.every(isForInKeyVariant);
        const nonOwnKeyCouldBeSpecial = (propName, guardFact, skipForIn) =>
          keyVariantsForProto.some((kv) => !(skipForIn && isForInKeyVariant(kv)) && keyCouldBeSpecial(kv, propName, guardFact));
        if (!keyIsOwnOfObj) {
          const protos = D.cellProtos(cell);
          if ((isArrayCell || cell.kind === 'Object' || cell.kind === 'object') && !cell.nullProto) {
            const defProto = isArrayCell ? 'builtin:Array.prototype' : 'builtin:Object.prototype';
            const defProtoType = isArrayCell ? 'Array' : 'Object';
            const defCtorType = isArrayCell ? 'GlobalArrayCtor' : 'GlobalObjectCtor';
            const defProtoCell = state.heap ? D.overlayGet(state.heap, defProto) : null;
            const protoEnumHas = (pName) => !!(defProtoCell && defProtoCell.fields &&
              hasOwn(defProtoCell.fields, pName) && !(defProtoCell.nonEnum && defProtoCell.nonEnum.has(pName)));
            const keyMatchesOnlyCoerced = (propName, guardFact, skipForIn) => {
              const strExcl = '!str:' + propName;
              let matched = false;
              for (let ki = 0; ki < keyVariantsForProto.length; ki++) {
                const kv = keyVariantsForProto[ki];
                if ((skipForIn && isForInKeyVariant(kv)) || !keyCouldBeSpecial(kv, propName, guardFact)) continue;
                matched = true;
                const exclDirect = !!(
                  (kv.sanitizedFor && kv.sanitizedFor.has(strExcl)) ||
                  kv.kind === D.V.OBJECT ||
                  (kv.kind === D.V.OPAQUE && kv.typeName && kv.typeName !== 'String' && kv.typeName !== 'string')
                );
                if (!exclDirect) return false;
              }
              return matched;
            };
            const tagImplicit = (v, ipk, coercedOnly) => {
              const withPath = D.withProtoPath(v, [coercedOnly ? ipk + ':coerced' : ipk]);
              return keyIsPrimObj ? Object.freeze(Object.assign({}, withPath, { implicitProtoKey: ipk })) : withPath;
            };
            if (!(cell.fields && hasOwn(cell.fields, '__proto__')) &&
                nonOwnKeyCouldBeSpecial('__proto__', '!__proto__', !protoEnumHas('__proto__'))) {
              const protoCoerced = keyMatchesOnlyCoerced('__proto__', '!__proto__', !protoEnumHas('__proto__'));
              if (protos.length > 0) {
                for (let pi = 0; pi < protos.length; pi++) {
                  if (protos[pi] !== null) {
                    collected.push(tagImplicit(D.objectRef(protos[pi], protoRefTypeName(state, protos[pi]), loc), '__proto__', protoCoerced));
                  }
                }
                if (cell.protoUnknown) collected.push(tagImplicit(D.objectRef(defProto, defProtoType, loc), '__proto__', protoCoerced));
              } else {
                collected.push(tagImplicit(D.objectRef(defProto, defProtoType, loc), '__proto__', protoCoerced));
              }
              if (cell.protoUnknown) {
                // §10.1.1: an opaque [[Prototype]] (closure / `Object` / opaque
                // value from setPrototypeOf) is returned by the `__proto__` getter.
                const cpoP = D.cellMeta(cell, 'protoOpaque');
                collected.push(tagImplicit((cpoP && cpoP.kind !== D.V.BOTTOM) ? cpoP : D.opaque([], null, loc), '__proto__', protoCoerced));
              }
            }
            if (!(cell.fields && hasOwn(cell.fields, 'constructor')) &&
                nonOwnKeyCouldBeSpecial('constructor', '!constructor', !protoEnumHas('constructor')) &&
                (protos.length === 0 || cell.protoUnknown || protos.indexOf(defProto) !== -1)) {
              const ctorCoerced = keyMatchesOnlyCoerced('constructor', '!constructor', !protoEnumHas('constructor'));
              collected.push(tagImplicit(D.opaque([], defCtorType, loc), 'constructor', ctorCoerced));
            }
          }
          // ECMA-262 §10.1.8 (OrdinaryGet): dynamic `obj[key]` walks the full
          // [[Prototype]] chain (custom prototypes from `Object.create(p)` /
          // class inheritance as well as polluted `Object.prototype` /
          // `Array.prototype` cells).
          if (state.heap && (protos.length > 0 || !cell.nullProto || cell.protoUnknown)) {
            const pQueue = [];
            const pVisited = new Set([obj.objId]);
            const enqueueProto = (pid) => {
              if (pid && !pVisited.has(pid)) {
                pVisited.add(pid);
                pQueue.push(pid);
              }
            };
            for (let pi = 0; pi < protos.length; pi++) enqueueProto(protos[pi]);
            if (isArrayCell && !cell.nullProto) enqueueProto('builtin:Array.prototype');
            if (!cell.nullProto && (protos.length === 0 || cell.protoUnknown)) {
              enqueueProto('builtin:Object.prototype');
            }
            const keyDelFreshObj = !!(keyIsForInOfObj &&
              keyVariantsForProto.every(kv => !!(kv && kv.keyFresh)));
            let anyProtoUnknownUnbounded = false;
            let protoOpaqueAcc = null;
            const noteProtoUnknownCell = (uc) => {
              if (!uc || !uc.protoUnknown) return;
              const po = D.cellMeta(uc, 'protoOpaque');
              if (po && po.kind !== D.V.BOTTOM) {
                protoOpaqueAcc = protoOpaqueAcc ? D.join(protoOpaqueAcc, po, ctx.typeDB) : po;
                if (D.disjunctVariants(po).some(v => v && v.kind !== D.V.BOTTOM && !v.notArray)) {
                  enqueueProto('builtin:Array.prototype');
                }
              } else {
                anyProtoUnknownUnbounded = true;
              }
            };
            noteProtoUnknownCell(cell);
            const objDedup = ctx && ctx.step.idxProtoDedup && ctx.step.idxProtoDedup.heap === state.heap &&
              ctx.step.idxProtoDedup.key === key ? ctx.step.idxProtoDedup.objSeen : null;
            for (let qi = 0; qi < pQueue.length; qi++) {
              const pid = pQueue[qi];
              const pc = D.overlayGet(state.heap, pid);
              if (!pc) {
                if (typeof pid === 'string' && pid.startsWith('builtin:') && pid !== 'builtin:Object.prototype') {
                  enqueueProto('builtin:Object.prototype');
                }
                continue;
              }
              const isBuiltinPid = typeof pid === 'string' && pid.startsWith('builtin:');
              const pcIsArrLike = pc.kind === 'Array' || pc.kind === 'Arguments';
              if (pc.protoUnknown) noteProtoUnknownCell(pc);
              const hasPcGetters = !!(pc.getters && Object.keys(pc.getters).length > 0);
              const dk = (objDedup && !hasPcGetters) ? ((keyIsForInOfObj ? 'E:' : 'A:') + pid) : null;
              if (objDedup && dk && objDedup.has(dk)) {
                if (objDedup.get(dk)) protoDedupHit = true;
                const nextProtos = D.cellProtos(pc);
                for (let npi = 0; npi < nextProtos.length; npi++) enqueueProto(nextProtos[npi]);
                if (!pc.nullProto && nextProtos.length === 0 && pid !== 'builtin:Object.prototype') {
                  enqueueProto('builtin:Object.prototype');
                }
                continue;
              }
              const beforeLen = collected.length;
              if (pc.fields) {
                for (const pk in pc.fields) {
                  if (keyIsForInOfObj && ((pc.nonEnum && pc.nonEnum.has(pk)) || (pcIsArrLike && pk === 'length'))) continue;
                  if (readKeyPat && !strPatternMatches(readKeyPat, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  if (keyExcludesOwnName(pk)) continue;
                  let fv = pc.fields[pk];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    if (isBuiltinPid) fv = tagProtoPollutionRead(ctx, fv, pid, pk, loc);
                    if (keyIsPrimObj) fv = tagSpecialFieldImplicitKey(fv, pk, loc, ctx.typeDB);
                    collected.push(fv);
                  }
                }
              }
              if (hasPcGetters) {
                for (const pk in pc.getters) {
                  if (keyIsForInOfObj && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readKeyPat && !strPatternMatches(readKeyPat, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (!cwKeyCouldMatchProp(key, pk)) continue;
                  if (keyExcludesOwnName(pk)) continue;
                  if (cell.fields && hasOwn(cell.fields, pk) &&
                      !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(pk))) {
                    continue;
                  }
                  const gVal = pc.getters[pk];
                  const gVars = gVal ? D.disjunctVariants(gVal) : [];
                  let invokedAny = false;
                  let hasNonClosure = false;
                  for (let gi = 0; gi < gVars.length; gi++) {
                    const gv = gVars[gi];
                    if (!gv || gv.kind === D.V.BOTTOM) continue;
                    if (gv.kind === D.V.CLOSURE || gv.kind === D.V.BOUND_METHOD || gv.boundCall) {
                      invokedAny = true;
                      if (!pendingGetters) pendingGetters = [];
                      pendingGetters.push({ gv, isBuiltinPid, pid, pk });
                    } else if (!(gv.kind === D.V.CONCRETE && gv.value === undefined)) {
                      hasNonClosure = true;
                    }
                  }
                  if (!invokedAny || hasNonClosure) {
                    collected.push(D.opaque([], null, loc));
                  }
                }
              }
              const pOpaqueSrc = D.cellMeta(pc, 'opaqueSource');
              if (pOpaqueSrc && pOpaqueSrc.kind !== D.V.BOTTOM) {
                collected.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pOpaqueSrc, pid, null, loc) : pOpaqueSrc);
              }
              const pAny = D.cellMeta(pc, 'any');
              if (pAny && pAny.kind !== D.V.BOTTOM) {
                collected.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pAny, pid, null, loc) : pAny);
              }
              const pCw = D.cellMeta(pc, 'computedWrite');
              if (pCw && pCw.kind !== D.V.BOTTOM) {
                const effPCw2 = narrowComputedWriteForKey(pc, pCw, key, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
                if (effPCw2) collected.push(isBuiltinPid ? tagProtoPollutionRead(ctx, effPCw2, pid, null, loc) : effPCw2);
              }
              if (objDedup && dk) objDedup.set(dk, collected.length > beforeLen);
              const nextProtos = D.cellProtos(pc);
              for (let npi = 0; npi < nextProtos.length; npi++) enqueueProto(nextProtos[npi]);
              if (!pc.nullProto && nextProtos.length === 0 && pid !== 'builtin:Object.prototype') {
                enqueueProto('builtin:Object.prototype');
              }
            }
            if (anyProtoUnknownUnbounded) {
              collected.push(D.opaque([], null, loc));
            } else if (protoOpaqueAcc) {
              const keyMayBeSym = indexKeyCouldBeSymbol(ctx, state, key);
              const poCanBeArr = D.disjunctVariants(protoOpaqueAcc).some(v => v && v.kind !== D.V.BOTTOM && !v.notArray);
              const bpStaysPureJson = (enumOnly) =>
                protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', enumOnly, false) &&
                (!poCanBeArr || protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', enumOnly, false));
              if (!keyMayBeSym && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
                  valueStaysInJsonClosure(state, protoOpaqueAcc, false) &&
                  bpStaysPureJson(keyIsForInOfObj && keyDelFreshObj)) {
                // ECMA-262 §10.1.8.1 + §14.7.5.6 + §25.5.1 + Annex B §B.2.2.1.2:
                // a prototype assigned from pure JSON values can only be a plain
                // JSON Object or JSON Array (primitives are ignored by `__proto__`
                // setter). Under a fresh `for..in` key snapshot, only own enumerable
                // JSON properties or enumerable built-in prototype properties (already
                // collected above with prototype-pollution provenance) can be read.
                // Under an arbitrary string key, keep own JSON values (`jsonDecoded`)
                // separate from inherited `Function` methods, `length`, `constructor`,
                // and `__proto__` so downstream `Object.prototype.toString`/`typeof`
                // checks remain precise.
                collected.push(Object.freeze(Object.assign({}, D.opaque([], null, loc, protoOpaqueAcc.labels), { jsonDecoded: true })));
                if (!(keyIsForInOfObj && keyDelFreshObj)) {
                  if (!isDefinitelyNumberVal(key)) {
                    collected.push(Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true })));
                  }
                  if (poCanBeArr && (!readKeyPat || strPatternMatches(readKeyPat, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
                    collected.push(D.interval(0, 0xFFFFFFFF, loc, undefined, true));
                  }
                  if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                      (!readKeyPat || strPatternMatches(readKeyPat, 'constructor')) &&
                      numericKeyCouldMatchProp(key, 'constructor')) {
                    const cObj = builtinCtorValue(ctx, 'Object', loc);
                    const cArr = poCanBeArr ? builtinCtorValue(ctx, 'Array', loc) : null;
                    const cTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj) ? 'constructor:coerced' : 'constructor'];
                    if (cObj) collected.push(D.withProtoPath(cObj, cTag));
                    if (cArr) collected.push(D.withProtoPath(cArr, cTag));
                  }
                  if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
                      (!readKeyPat || strPatternMatches(readKeyPat, '__proto__')) &&
                      numericKeyCouldMatchProp(key, '__proto__')) {
                    const pTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
                    collected.push(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), pTag));
                    if (poCanBeArr) collected.push(D.withProtoPath(D.objectRef('builtin:Array.prototype', 'Array', loc), pTag));
                  }
                }
              } else if (keyIsForInOfObj && keyDelFreshObj && !keyMayBeSym &&
                  !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) &&
                  bpStaysPureJson(true) &&
                  D.disjunctVariants(protoOpaqueAcc).every((pv) => {
                    if (!pv || pv.kind === D.V.BOTTOM) return true;
                    if (pv.kind === D.V.CONCRETE) return pv.value === null || (typeof pv.value !== 'object' && typeof pv.value !== 'function');
                    if (pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) return true;
                    if (pv.kind === D.V.OPAQUE && !pv.domCell) {
                      if (pv.jsonDecoded) return true;
                      if (pv.jsonOrProto) {
                        if (pv.typeNames && pv.typeNames.size > 0) return !pv.typeNames.has('Function');
                        return pv.typeName === 'Object' || pv.typeName === 'Array' || !!pv.objectOrNull ||
                          pv.typeName === 'String' || pv.typeName === 'Number' || pv.typeName === 'Boolean';
                      }
                    }
                    return false;
                  })) {
                const markNspForInPo = !!(
                  !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoExoticWritten)) &&
                  !valueMayBeCallable(state, protoOpaqueAcc) &&
                  !valueMayContainExoticStringProto(state, protoOpaqueAcc) &&
                  protoCellHasNoExoticStringProto(state, 'builtin:Object.prototype') &&
                  protoCellHasNoExoticStringProto(state, 'builtin:Array.prototype') &&
                  protoCellHasNoExoticStringProto(state, 'builtin:Boolean.prototype') &&
                  protoCellHasNoExoticStringProto(state, 'builtin:Number.prototype') &&
                  protoCellHasNoExoticStringProto(state, 'builtin:String.prototype')
                );
                const jpBase = Object.freeze(Object.assign(
                  {}, D.opaque((protoOpaqueAcc && protoOpaqueAcc.assumptionIds) || [], null, loc, protoOpaqueAcc && protoOpaqueAcc.labels),
                  markNspForInPo ? { jsonOrProto: true, noStringProto: true } : { jsonOrProto: true }
                ));
                if (!jsonPropCallableMayMatchKey(ctx, key, cwKeyCouldMatchProp)) {
                  collected.push(D.withTypeNames(jpBase, NON_CALLABLE_JSON_OR_PROTO_TYPES));
                } else if ((jsonPropCallableKindsMask(ctx) & JSON_CALLABLE_KIND.Other) === 0) {
                  collected.push(narrowJsonOrProtoCallableVal(ctx, jpBase, loc, builtinCtorValue, jsonPropCallableKindsMask(ctx), true));
                } else {
                  const noSpPc = !keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                    !keyCouldBeSpecial(key, '__proto__', '!__proto__');
                  collected.push(protoOpaqueReadValue(ctx, state, protoOpaqueAcc, loc, keyMayBeSym, null, noSpPc));
                }
              } else {
                const noSpPc = !keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                  !keyCouldBeSpecial(key, '__proto__', '!__proto__');
                collected.push(protoOpaqueReadValue(ctx, state, protoOpaqueAcc, loc, keyMayBeSym, null, noSpPc));
              }
            }
          }
        }
        const metaOpaqueSrc = D.cellMeta(cell, 'opaqueSource');
        if (metaOpaqueSrc) collected.push(metaOpaqueSrc);
        const metaAny = D.cellMeta(cell, 'any');
        if (metaAny) collected.push(metaAny);
        const metaComputed = D.cellMeta(cell, 'computedWrite');
        if (metaComputed) {
          const effOwnCw = narrowComputedWriteForKey(cell, metaComputed, key, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
          if (effOwnCw) collected.push(effOwnCw);
        }
        if (D.cellMeta(cell, 'urlParamsBacked')) {
          collected.push(D.opaque(obj.assumptionIds || [], 'String', loc, ['url']));
        }
        const finishCase4 = () => {
          const isBoxedPrimCell = cell.kind === 'String' || cell.kind === 'Number' || cell.kind === 'Boolean';
          const boxEnumMode = keyIsOwnOfObj ? 'own' : (keyIsForInOfObj ? 'forIn' : null);
          if (isBoxedPrimCell && collected.length > 0 && !boxEnumMode && !builtinProtoHasOpaqueMeta(state, cell.kind)) {
            const boxPrim = primIndexLookup(ctx, state, obj, cell.kind, key, loc, false, null);
            if (boxPrim && boxPrim.kind !== D.V.BOTTOM) collected.push(boxPrim);
          }
          if (collected.length > 0) {
            const bulk = ctx && ctx.step.idxProtoDedup && ctx.step.idxProtoDedup.key === key &&
              ctx.step.idxProtoDedup.impreciseBuf ? ctx.step.idxProtoDedup : null;
            if (isArrayCell || cell.kind === 'Object' || cell.kind === 'object' || isBoxedPrimCell) {
              if (bulk) {
                if (!bulk.undefVal) bulk.undefVal = D.concrete(undefined, undefined, loc);
                collected.push(bulk.undefVal);
              } else {
                collected.push(D.concrete(undefined, undefined, loc));
              }
            }
            if (bulk) {
              const seenImp = bulk.impreciseSeen;
              const bufImp = bulk.impreciseBuf;
              for (let ci = 0; ci < collected.length; ci++) {
                const cv = collected[ci];
                if (!cv || cv.kind === D.V.BOTTOM || seenImp.has(cv)) continue;
                seenImp.add(cv);
                if (cv.kind === D.V.DISJUNCT && Array.isArray(cv.variants)) {
                  const vs = cv.variants;
                  for (let vi = 0; vi < vs.length; vi++) {
                    const lv = vs[vi];
                    if (lv && lv.kind !== D.V.BOTTOM && !seenImp.has(lv)) {
                      seenImp.add(lv);
                      bufImp.push(lv);
                    }
                  }
                } else {
                  bufImp.push(cv);
                }
              }
              return D.setReg(state, instr.dest, D.bottom());
            }
            const joined = D.joinMany(collected, ctx.typeDB);
            const a = ctx.assumptions.raise(
              REASONS.UNIMPLEMENTED,
              'imprecise-index: computed index read with opaque key, joining every field as a sound over-approximation',
              loc
            );
            const withIds = D.withAssumptionIds(joined, [a.id]);
            return D.setReg(state, instr.dest, withIds);
          }
          if (isBoxedPrimCell && !builtinProtoHasOpaqueMeta(state, cell.kind)) {
            const boxPrim = primIndexLookup(ctx, state, obj, cell.kind, key, loc, false, boxEnumMode);
            if (boxPrim) return D.setReg(state, instr.dest, boxPrim);
          }
          if (protoDedupHit) {
            return D.setReg(state, instr.dest,
              (isArrayCell || cell.kind === 'Object' || cell.kind === 'object')
                ? D.concrete(undefined, undefined, loc) : D.bottom());
          }
          // Empty array / plain object cell with no matching own or inherited
          // properties after walking the prototype chain yields `undefined`.
          if ((isArrayCell || ((cell.kind === 'Object' || cell.kind === 'object') && !cell.protoUnknown)) &&
              !(obj.labels && obj.labels.size > 0)) {
            return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
          }
          return null;
        };
        if (pendingGetters && pendingGetters.length > 0) {
          return (async () => {
            const preGetterState = state;
            for (let pgi = 0; pgi < pendingGetters.length; pgi++) {
              const pg = pendingGetters[pgi];
              const savedGetterThrew = ctx.step.instrThrew;
              ctx.step.instrThrew = false;
              const gr = await invokeAccessor(ctx, preGetterState, pg.gv, obj, [], loc);
              const gDefThrow = !!(ctx.step.instrThrew || (gr.state && D.isDefiniteThrow(gr.state)));
              ctx.step.instrThrew = savedGetterThrew;
              if (gr.state && gr.state !== preGetterState) {
                if (gDefThrow) {
                  const pt = gr.state.throws && gr.state.throws.pending;
                  let nonDef = D.setMayThrow(D.clearThrows(gr.state), true);
                  if (pt && pt.kind !== D.V.BOTTOM) nonDef = D.addPendingThrown(nonDef, pt, ctx.typeDB);
                  state = D.joinStates(state, nonDef, ctx.typeDB);
                } else {
                  state = D.joinStates(state, gr.state, ctx.typeDB);
                }
              }
              if (gr.value && gr.value.kind !== D.V.BOTTOM) {
                const retV = pg.isBuiltinPid ? tagProtoPollutionRead(ctx, gr.value, pg.pid, pg.pk, loc) : gr.value;
                collected.push(retV);
              }
            }
            const out4 = finishCase4();
            if (out4) return out4;
            const a = ctx.assumptions.raise(
              REASONS.UNIMPLEMENTED,
              'computed index access with unresolved target or key — may-be lattice did not narrow the dispatch',
              loc
            );
            const chainIds = [a.id];
            if (obj && obj.assumptionIds) {
              for (const id of obj.assumptionIds) chainIds.push(id);
            }
            return D.setReg(state, instr.dest, D.opaque(chainIds, null, loc, obj && obj.labels));
          })();
        }
        const out4 = finishCase4();
        if (out4) return out4;
      }
    }

    if (obj && obj.kind === D.V.OPAQUE) {
      return lookupOpaqueIndex(ctx, state, obj, instr, loc, key, exactKStr);
    }

    // ECMA-262 §10.2 / §10.1.8: dynamic index lookup on a function object
    // (`fn[k]`) reads matching own properties on `fnCell` (plus `prototype` /
    // `name` / `length`) and walks its `[[Prototype]]` chain (custom or
    // default %Function.prototype% -> %Object.prototype%).
    if (obj && (obj.kind === D.V.CLOSURE || obj.boundCall) && obj.fnCell) {
      const fnCell = D.overlayGet(state.heap, obj.fnCell);
      if (fnCell && key && key.singletonKeyId && ctx && ctx.alloc &&
          !ctx.alloc.multiSingletonKeyIds.has(key.singletonKeyId) &&
          !D.cellMeta(fnCell, 'any') && !D.cellMeta(fnCell, 'widened') &&
          !D.cellMeta(fnCell, 'opaqueSource') && !D.cellMeta(fnCell, 'hasAccessor') &&
          !(fnCell.getters && Object.keys(fnCell.getters).length > 0)) {
        const skVal = D.cellMeta(fnCell, 'sk:' + key.singletonKeyId);
        if (skVal && skVal.kind !== D.V.BOTTOM) {
          return D.setReg(state, instr.dest, skVal);
        }
      }
      const readPatFn = strPatternOfKey(key);
      const keyCouldBeSymFn = !!(key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).some(kv => kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && (!kv.typeName || kv.typeName === 'Symbol')))));
      const outFn = [D.concrete(undefined, undefined, loc)];
      if (fnCell) {
        if (fnCell.fields) {
          for (const fk in fnCell.fields) {
            if (readPatFn && !strPatternMatches(readPatFn, fk)) continue;
            if (!numericKeyCouldMatchProp(key, fk)) continue;
            if (!cwKeyCouldMatchProp(key, fk)) continue;
            const fv = fnCell.fields[fk];
            if (fv && fv.kind !== D.V.BOTTOM) outFn.push(fv);
          }
        }
        if (fnCell.getters) {
          for (const fk in fnCell.getters) {
            if (readPatFn && !strPatternMatches(readPatFn, fk)) continue;
            if (!numericKeyCouldMatchProp(key, fk)) continue;
            outFn.push(D.opaque([], null, loc));
          }
        }
        const fCw = D.cellMeta(fnCell, 'computedWrite');
        if (fCw && fCw.kind !== D.V.BOTTOM) {
          const fCwKey = D.cellMeta(fnCell, 'computedWriteKey');
          if (!opaqueWriteKeysDisjoint(ctx, key, readPatFn, fCwKey)) {
            const effFCw = narrowComputedWriteForKey(fnCell, fCw, key, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
            if (effFCw) outFn.push(effFCw);
          }
        }
        const fAny = D.cellMeta(fnCell, 'any');
        if (fAny && fAny.kind !== D.V.BOTTOM) outFn.push(fAny);
        const fSrc = D.cellMeta(fnCell, 'opaqueSource');
        if (fSrc && fSrc.kind !== D.V.BOTTOM) outFn.push(fSrc);
        if (keyCouldBeSymFn && fnCell.symbols) {
          for (const sk in fnCell.symbols) {
            const sv = fnCell.symbols[sk];
            if (sv && sv.kind !== D.V.BOTTOM) outFn.push(sv);
          }
        }
      }
      if ((!readPatFn || strPatternMatches(readPatFn, 'prototype')) &&
          numericKeyCouldMatchProp(key, 'prototype') && cwKeyCouldMatchProp(key, 'prototype')) {
        outFn.push(D.objectRef(obj.fnCell + ':proto', 'Object', loc));
      }
      if ((!readPatFn || strPatternMatches(readPatFn, 'name')) &&
          numericKeyCouldMatchProp(key, 'name') && cwKeyCouldMatchProp(key, 'name')) {
        outFn.push(D.opaque([], 'String', loc));
      }
      if ((!readPatFn || strPatternMatches(readPatFn, 'length')) &&
          numericKeyCouldMatchProp(key, 'length') && cwKeyCouldMatchProp(key, 'length')) {
        outFn.push(D.opaque([], 'Number', loc));
      }
      const fnProtos = fnCell ? D.cellProtos(fnCell) : [];
      const hasCustomFnProto = !!(fnCell && (fnCell.nullProto || fnCell.protoUnknown || fnProtos.length > 0));
      if (hasCustomFnProto) {
        if (fnProtos.length > 0) {
          pushProtoChainIndexMatches(ctx, state, fnProtos, key, readPatFn, outFn, loc);
        }
        if (fnCell.protoUnknown) {
          const fpo = D.cellMeta(fnCell, 'protoOpaque');
          outFn.push((fpo && fpo.kind !== D.V.BOTTOM)
            ? protoOpaqueReadValue(ctx, state, fpo, loc, keyCouldBeSymFn)
            : D.opaque([], null, loc));
        }
        if (keyCouldBeSpecial(key, '__proto__', '!__proto__') && !fnCell.nullProto) {
          const pv = lookupFnCellCustomProto(ctx, state, fnCell, '__proto__', 'fields', loc);
          if (pv && pv.kind !== D.V.BOTTOM) outFn.push(pv);
        }
      } else {
        const defFnP = closureDefaultProtoId(ctx, obj);
        pushProtoChainIndexMatches(ctx, state, [defFnP], key, readPatFn, outFn, loc);
        let canMatchBuiltinFnProp = keyCouldBeSymFn;
        if (!canMatchBuiltinFnProp && !isDefinitelyNumberVal(key)) {
          for (let fi = 0; fi < FN_PROTO_KEYS.length; fi++) {
            const fp = FN_PROTO_KEYS[fi];
            if (fp === '__proto__' || fp === 'name' || fp === 'length' || fp === 'prototype') continue;
            if (fp === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
            if ((!readPatFn || strPatternMatches(readPatFn, fp)) &&
                numericKeyCouldMatchProp(key, fp) && cwKeyCouldMatchProp(key, fp)) {
              canMatchBuiltinFnProp = true;
              break;
            }
          }
        }
        if (canMatchBuiltinFnProp) {
          outFn.push(defFnP === 'builtin:Function.prototype'
            ? Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true }))
            : D.opaque([], 'Function', loc));
        }
        if (defFnP === 'builtin:Function.prototype' &&
            keyCouldBeSpecial(key, 'constructor', '!constructor') &&
            (!readPatFn || strPatternMatches(readPatFn, 'constructor')) &&
            numericKeyCouldMatchProp(key, 'constructor')) {
          const fnHasOwnCtor = !!(fnCell && fnCell.fields && hasOwn(fnCell.fields, 'constructor'));
          const fnCtorV = builtinCtorValue(ctx, 'Function', loc);
          if (fnCtorV) {
            const fnCtorTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj) ? 'constructor:coerced' : 'constructor'];
            let taggedFnCtor = D.withProtoPath(fnCtorV, fnCtorTag);
            if (!fnHasOwnCtor) {
              taggedFnCtor = Object.freeze(Object.assign({}, taggedFnCtor, { implicitProtoKey: 'constructor' }));
            }
            outFn.push(taggedFnCtor);
          }
        }
        if (keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
          const fnProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
          outFn.push(D.withProtoPath(D.objectRef(defFnP, defFnP === 'builtin:Function.prototype' ? 'Function' : 'Object', loc), fnProtoTag));
        }
      }
      return D.setReg(state, instr.dest, D.joinMany(outFn, ctx.typeDB));
    }

    if (obj && obj.kind === D.V.BOUND_METHOD) {
      const isSymKey = !!(key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
      if (exactKStr !== null || isSymKey) {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object,
          propName: isSymKey ? (key.symbolName || 'any') : exactKStr,
          propKind: isSymKey ? 'symbol' : undefined,
          dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      if (!builtinProtoHasOpaqueMeta(state, 'Function')) {
        const bmRes = boundMethodIndexLookup(ctx, state, key, loc);
        if (bmRes) return D.setReg(state, instr.dest, bmRes);
      }
    }

    // ECMA-262 §6.1: dynamic index access on primitive scalars
    // (`boolean`, `number`, `bigint`, `string`, `Interval`, `StrPattern`) resolves
    // strictly against string character indices + `<Prim>.prototype` -> `Object.prototype`.
    if (obj && (obj.kind === D.V.INTERVAL || obj.kind === D.V.STR_PATTERN ||
        (obj.kind === D.V.CONCRETE && (typeof obj.value === 'boolean' || typeof obj.value === 'number' || typeof obj.value === 'bigint' || typeof obj.value === 'string')))) {
      if (key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol') {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object,
          propName: key.symbolName || 'any',
          propKind: 'symbol',
          dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      const pType = obj.kind === D.V.INTERVAL ? 'Number'
        : (obj.kind === D.V.STR_PATTERN ? 'String'
          : (typeof obj.value === 'boolean' ? 'Boolean'
            : (typeof obj.value === 'number' ? 'Number'
              : (typeof obj.value === 'bigint' ? 'BigInt' : 'String'))));
      if (!builtinProtoHasOpaqueMeta(state, pType)) {
        const primRes = primIndexLookup(ctx, state, obj, pType, key, loc, true);
        if (primRes) return D.setReg(state, instr.dest, primRes);
      }
    }
    if (obj && obj.kind === D.V.ONE_OF && Array.isArray(obj.values) && obj.values.length > 0) {
      const parts = [];
      let sawNullish = false;
      let allHandled = true;
      for (let i = 0; i < obj.values.length; i++) {
        const val = obj.values[i];
        if (val === null || val === undefined) { sawNullish = true; continue; }
        const pType = primitiveWrapperType(val);
        if (!pType || builtinProtoHasOpaqueMeta(state, pType)) { allHandled = false; break; }
        let cv = D.concrete(val, typeof val, loc, obj.labels);
        if (obj.assumptionIds && obj.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, obj.assumptionIds);
        const primRes = primIndexLookup(ctx, state, cv, pType, key, loc);
        if (!primRes) { allHandled = false; break; }
        if (primRes.kind !== D.V.BOTTOM) parts.push(primRes);
      }
      if (allHandled) {
        if (sawNullish) {
          if (parts.length === 0) {
            return D.setReg(markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc), instr.dest, D.bottom());
          }
          state = markMayThrow(state);
        }
        return D.setReg(state, instr.dest, parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom());
      }
    }

    // Computed index whose target object or key couldn't be
    // narrowed to a concrete value. Preserve any labels on the
    // receiver so taint is never silently dropped.
    const a = ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'computed index access with unresolved target or key — may-be lattice did not narrow the dispatch',
      loc
    );
    const chainIds = [a.id];
    if (obj && obj.assumptionIds) {
      for (const id of obj.assumptionIds) chainIds.push(id);
    }
    return D.setReg(state, instr.dest,
      D.opaque(chainIds, null, loc, obj && obj.labels));
  }

  function boundMethodIndexLookup(ctx, state, key, loc) {
    const readPat = strPatternOfKey(key);
    const out = [D.concrete(undefined, undefined, loc)];
    const canMatchProp = (propName, guardFact) => {
      if (!key || key.kind === D.V.BOTTOM) return false;
      if (readPat && !strPatternMatches(readPat, propName)) return false;
      if (!numericKeyCouldMatchProp(key, propName)) return false;
      if (!cwKeyCouldMatchProp(key, propName)) return false;
      if (guardFact && D.disjunctVariants(key).every(kv => kv && kv.sanitizedFor && (kv.sanitizedFor.has(guardFact) || kv.sanitizedFor.has('num')))) {
        return false;
      }
      return true;
    };
    if (canMatchProp('__proto__', '!__proto__')) {
      const bmProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', null) ? '__proto__:coerced' : '__proto__'];
      out.push(D.withProtoPath(D.objectRef('builtin:Function.prototype', 'Function', loc), bmProtoTag));
    }
    if (canMatchProp('constructor', '!constructor')) {
      const ctorVal = builtinCtorValue(ctx, 'Function', loc);
      if (ctorVal) {
        const bmCtorTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', null) ? 'constructor:coerced' : 'constructor'];
        out.push(D.withProtoPath(ctorVal, bmCtorTag));
      }
    }
    if (canMatchProp('name', null)) out.push(D.opaque([], 'String', loc));
    if (canMatchProp('length', null)) out.push(D.interval(0, Infinity, loc, undefined, true));
    if (!isDefinitelyNumberVal(key)) {
      let anyMethod = false;
      for (let i = 0; i < FN_PROTO_KEYS.length; i++) {
        const p = FN_PROTO_KEYS[i];
        if (p === '__proto__' || p === 'constructor' || p === 'name' || p === 'length' ||
            p === 'prototype' || p === 'arguments' || p === 'caller') continue;
        if (!readPat || strPatternMatches(readPat, p)) { anyMethod = true; break; }
      }
      if (anyMethod) out.push(D.boundMethod('Function', null, loc));
    }
    if (state.heap) {
      // ECMA-262 §10.1.8.1: inherited members come from the *current*
      // [[Prototype]] chain of the intrinsic (see dynamicProtoChainIds).
      pushProtoChainIndexMatches(ctx, state, ['builtin:Function.prototype'], key, readPat, out, loc);
    }
    return flushDirectIndexOut(ctx, key, out);
  }

  function primIndexLookup(ctx, state, obj, primType, key, loc, allowBulk, enumMode) {
    const knownProps = KNOWN_PRIM_PROTO_PROPS[primType];
    if (!knownProps) return null;
    const skipNonEnumBuiltins = !!(enumMode === 'own' || (enumMode === 'forIn' && !(ctx && ctx.opaque.metaMutated)));
    const numOnly = isDefinitelyNumberVal(key);
    if (primType === 'String' && numOnly) {
      let ch = D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels);
      if (obj.labels && obj.labels.size > 0) {
        const subF = TF.propagate('substring', TF.factsOfValue(obj));
        if (subF) ch = D.withSanitizedFor(ch, subF);
      }
      ch = Object.freeze(Object.assign({}, ch, {
        strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
      }));
      return ch;
    }
    const readPat = strPatternOfKey(key);
    const out = [D.concrete(undefined, undefined, loc)];
    const canMatchProp = (propName, guardFact) => {
      if (!key || key.kind === D.V.BOTTOM) return false;
      if (readPat && !strPatternMatches(readPat, propName)) return false;
      if (!numericKeyCouldMatchProp(key, propName)) return false;
      if (!cwKeyCouldMatchProp(key, propName)) return false;
      if (guardFact && D.disjunctVariants(key).every(kv => kv && kv.sanitizedFor && (kv.sanitizedFor.has(guardFact) || kv.sanitizedFor.has('num')))) {
        return false;
      }
      return true;
    };
    if (primType === 'String') {
      const patAllowsDigits = !readPat ||
        ((!readPat.prefix || /^\d+$/.test(readPat.prefix)) &&
         (!readPat.suffix || /^\d+$/.test(readPat.suffix)));
      if (patAllowsDigits) {
        let ch = D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels);
        if (obj.labels && obj.labels.size > 0) {
          const subF = TF.propagate('substring', TF.factsOfValue(obj));
          if (subF) ch = D.withSanitizedFor(ch, subF);
        }
        ch = Object.freeze(Object.assign({}, ch, {
          strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
        }));
        out.push(ch);
      }
      if (!skipNonEnumBuiltins && canMatchProp('length', null)) {
        out.push(obj.kind === D.V.CONCRETE && typeof obj.value === 'string'
          ? D.concrete(obj.value.length, 'number', loc)
          : D.interval(0, Infinity, loc, undefined, true));
      }
    }
    if (!skipNonEnumBuiltins && canMatchProp('__proto__', '!__proto__')) {
      const primProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
      out.push(D.withProtoPath(D.objectRef('builtin:' + primType + '.prototype', primType, loc), primProtoTag));
    }
    if (!skipNonEnumBuiltins && canMatchProp('constructor', '!constructor')) {
      const ctorVal = builtinCtorValue(ctx, primType, loc);
      if (ctorVal) {
        const primCtorTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj) ? 'constructor:coerced' : 'constructor'];
        out.push(D.withProtoPath(ctorVal, primCtorTag));
      }
    }
    if (!skipNonEnumBuiltins && primType === 'Symbol' && canMatchProp('description', null)) {
      out.push(D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels));
    }
    if (!numOnly && !skipNonEnumBuiltins) {
      let anyMethod = false;
      for (const p of knownProps) {
        if (p === '__proto__' || p === 'constructor' || p === 'description' || (primType === 'String' && p === 'length')) continue;
        if (!readPat || strPatternMatches(readPat, p)) { anyMethod = true; break; }
      }
      if (anyMethod) out.push(D.boundMethod('Function', null, loc));
    }
    if (state.heap && enumMode !== 'own') {
      // ECMA-262 §10.1.8.1: inherited members come from the *current*
      // [[Prototype]] chain of the intrinsic (see dynamicProtoChainIds).
      pushProtoChainIndexMatches(ctx, state, ['builtin:' + primType + '.prototype'], key, readPat, out, loc, enumMode === 'forIn');
    }
    return allowBulk ? flushDirectIndexOut(ctx, key, out) : D.joinMany(out, ctx.typeDB);
  }

  return {
    applyGetIndex,
    indexLookupForVariant,
    keyCouldBeSpecial,
  };
}

module.exports = Object.freeze({
  createGetIndex,
});
