// transfer/props/get-index.js — computed index lookup (obj[key]), dense
// array / string / Map / Set / TypedArray indexing, and prototype-chain
// dynamic key matching.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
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
  cwKeyCouldMatchProp,
  exactStrKey,
  keyDisjointFromPattern,
  numericKeyCouldMatchProp,
  protoRefTypeName,
  readOpaqueWriteSummary,
  strPatternMatches,
  strPatternOfKey,
} = require('./helpers.js');
const {
  nextJsonDepthForRead,
  protoCellStaysInJsonClosure,
  valueStaysInJsonClosure,
} = require('./json-closure.js');
const { tagProtoPollutionRead } = require('./proto-provenance.js');

function createGetIndex(deps, hooks) {
  const {
    accessorClosures, allocArrayFromValues, coerceObjectToPrimitive, collectMapEntries, collectSetElements, dbType, extractStringCandidates, getFunctionById, hasOwn, instrLoc, invokeAccessor, invokeCalleeValue, iteratedElementType, markDefiniteThrow, markMayThrow, mergeLabelSets, receiverNullishThrowKind, recordSourceDelivery, resolveProxyChain, sourceLabelToReason, staticDomAttrsForId, unwrapPromiseValue
  } = deps;
  const {
    PROMISE_METHODS, applyGetProp, attachViaIfFlowCarrier, builtinCtorValue, builtinProtoId, closureDefaultProtoId, ctorGlobalProtoStart, dynamicProtoChainIds, flushDirectIndexOut, highestNumericKey, inBoundsSetMatchesToken, indexKeyCouldBeSymbol, isDefinitelyNumberVal, isKeyInBoundsForDenseArray, lookupFnCellCustomProto, primitiveWrapperType, propLookupForVariant, protoOpaqueReadValue, pushProtoChainIndexMatches, resolveDynRef, resolveOwnKeyRefToken, resolveSummaryArrRegToken, toProxyTrapKey
  } = hooks;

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

  async function applyGetIndex(ctx, state, instr, noSplit) {
    const _outerIdxDedup = ctx && ctx.step ? ctx.step.idxProtoDedup : null;
    if (_outerIdxDedup) ctx.step.idxProtoDedup = null;
    try {
      return await applyGetIndexInner(ctx, state, instr, noSplit);
    } finally {
      if (_outerIdxDedup) ctx.step.idxProtoDedup = _outerIdxDedup;
    }
  }

  async function applyGetIndexInner(ctx, state, instr, noSplit) {
    const loc = instrLoc(ctx, instr);
    let obj = D.getReg(state, instr.object);
    let key = D.getReg(state, instr.key);
    if (!obj || obj.kind === D.V.BOTTOM || !key || key.kind === D.V.BOTTOM) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (key && ((key.kind === D.V.OBJECT && key.objId) ||
        (key.kind === D.V.DISJUNCT && D.disjunctVariants(key).some(v => v && v.kind === D.V.OBJECT && v.objId)))) {
      const kr = await coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
      state = kr.state;
      if (kr.value && kr.value !== key) key = kr.value;
    }
    if (instr.superProp && key) {
      const isSymKey = !!(key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
      const keyCands = isSymKey
        ? [key.symbolName || 'any']
        : extractStringCandidates(key);
      if (keyCands.length > 0) {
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
    if (!instr.superProp && state.dynIdx) {
      const oRef = resolveDynRef(ctx, state, instr.object);
      const kRef = resolveDynRef(ctx, state, instr.key);
      if (oRef && kRef) {
        const dk = oRef.key + '\0' + kRef.key;
        if (hasOwn(state.dynIdx, dk)) {
          dynEntry = state.dynIdx[dk];
          dynKeyHit = dk;
          if (ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(dk)) {
            ctx.walk.entryDynIdxHit = true;
          }
          // `ctx.opaque.metaMutated` is flow-insensitive and may have been set
          // after the entry was made: JSON-opaque coverage no longer holds.
          if (ctx.opaque.metaMutated && dynEntry.coveredObjIds &&
              (dynEntry.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
               dynEntry.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) {
            dynEntry = null;
            dynKeyHit = null;
          }
        }
        if (dynEntry) {
          if (!dynEntry.partial) {
            let hitSt = D.setReg(state, instr.dest, dynEntry.val);
            if (instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
              hitSt = D.addDynIdxSameValReg(hitSt, dk, instr.dest);
            }
            return hitSt;
          }
        }
      }
    }
    const splitDisjunctSpecialReceiver = async (baseSt, spKeyStr) => {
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
      const buckets = new Map();
      let hasIntact = false;
      for (let vi = 0; vi < curObj.variants.length; vi++) {
        const v = curObj.variants[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        let bKey = 'other';
        if (v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(baseSt.heap, v.objId);
          const hasOwnField = !!(cell && cell.fields && cell.fields[spKeyStr] !== undefined);
          const hasMatchCw = !!(cell && D.cellMeta(cell, 'computedWrite') &&
            cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), spKeyStr));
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
          if (!hasOwnField && !hasMatchCw && !hasOpaqueSrc && !hasNonIdxAny && !hasCustomProto) {
            if (isBuiltinId) {
              bKey = 'intact:' + v.objId;
            } else {
              const bk = (cell && cell.kind === 'Array') || v.typeName === 'Array' ? 'Array'
                : ((cell && cell.kind === 'Function') ? 'Function' : 'Object');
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
      const frozenBase = D.freezeState(baseSt);
      const outSplits = [];
      for (const bVars of buckets.values()) {
        const bVal = bVars.length === 1 ? bVars[0] : D.disjunct(bVars, loc);
        let bSt = D.refineReg(frozenBase, instr.object, bVal);
        bSt = await applyGetIndex(ctx, bSt, instr, true);
        outSplits.push(bSt);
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
    const maybeSplitSpecialProtoKeyRead = async (outState) => {
      if (noSplit || !ctx || ctx.step.callSplitStates != null ||
          instr.superProp || !outState || outState.heap !== state.heap ||
          D.isDefiniteThrow(outState) || instr.dest == null ||
          instr.object == null || instr.key == null ||
          instr.dest === instr.key || instr.dest === instr.object) {
        return null;
      }
      if (key && key.kind === D.V.CONCRETE && typeof key.value === 'string' &&
          (key.value === '__proto__' || key.value === 'constructor' || key.value === 'prototype')) {
        const nr = narrowObjByEnumerableSpecialKey(state, key, key.value);
        const baseSt = (nr.narrowed && !nr.infeasible) ? nr.state : state;
        const recvSplits = await splitDisjunctSpecialReceiver(baseSt, key.value);
        if (recvSplits) {
          ctx.step.callSplitStates = recvSplits;
          return recvSplits[0];
        }
        if (nr.narrowed && !nr.infeasible) {
          return await applyGetIndex(ctx, baseSt, instr, true);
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
        if (kv.kind === D.V.CONCRETE && typeof kv.value === 'string') {
          if (kv.value === '__proto__' || kv.value === 'constructor' || kv.value === 'prototype') {
            if (keyExplicitSp.indexOf(kv.value) === -1) keyExplicitSp.push(kv.value);
          }
          continue;
        }
        if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0 &&
            kv.values.every(x => typeof x === 'string')) {
          for (let oi = 0; oi < kv.values.length; oi++) {
            const ov = kv.values[oi];
            if (ov === '__proto__' || ov === 'constructor' || ov === 'prototype') {
              if (keyExplicitSp.indexOf(ov) === -1) keyExplicitSp.push(ov);
            }
          }
          continue;
        }
        const okStr = kv.kind === D.V.STR_PATTERN ||
          (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
            !(kv.typeNames && kv.typeNames.size > 1));
        if (!okStr) return null;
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
      if (presentSp.length === 0 || (!hasOther && presentSp.length < 2)) return null;
      // ECMA-262 §10.1.8: partition primitive String key into exact special
      // names (`'__proto__'`, `'constructor'`, `'prototype'`) and their
      // complement (`!__proto__`, `!constructor`, `!prototype`) so downstream
      // correlated reads/writes on the same key never mix prototype-escape
      // objects (`Object.prototype`, `Object`) with ordinary property values.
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
            spState = D.withPath(spState, spState.path ? SMT.mkAnd(spState.path, eqF) : eqF);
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
            ? D.concrete(rem[0], 'string', kv.provenance || loc, kv.labels)
            : D.oneOf(rem, 'string', kv.provenance || loc, kv.labels);
          if (kv.assumptionIds && kv.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, kv.assumptionIds);
          if (kv._via && kv._via.length > 0) nv = D.withVia(nv, kv._via);
          return nv;
        }
        return D.withSanitizedFor(kv, TF.unionFacts(exclFacts, kv.sanitizedFor));
      });
      if (otherKey && otherKey.kind !== D.V.BOTTOM) {
        let otherState = D.refineReg(baseFrozen, instr.key, otherKey);
        if (singleFormula) {
          for (let si = 0; si < presentSp.length; si++) {
            const neqF = SMT.mkCmp('!==', singleFormula, SMT.mkConst(presentSp[si]));
            if (neqF && !neqF.incompatible) {
              otherState = D.withPath(otherState, otherState.path ? SMT.mkAnd(otherState.path, neqF) : neqF);
            }
          }
        }
        otherState = await applyGetIndex(ctx, otherState, instr, true);
        splits.push(otherState);
      }
      if (splits.length >= 2) {
        ctx.step.callSplitStates = splits;
        return splits[0];
      }
      if (splits.length === 1) return splits[0];
      return null;
    };
    const recordPureDynRead = (outState) => {
      if (instr.superProp || !outState || outState.heap !== state.heap ||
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
      if (!key || key.kind === D.V.BOTTOM ||
          (key.kind === D.V.CONCRETE && (!obj || obj.kind !== D.V.DISJUNCT))) return outState;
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
      const meta = D.dynIdxKeyAndMeta(ctx, outState, obj, key, oRef, kRef, false, null);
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
    if (obj && obj.kind === D.V.DISJUNCT) {
      // Disjunct of compiler-internal `KEY_LIST`s from `for (k in objOrNull)`:
      // the IR loop only indexes `%keys[%idx]` after guarding `%idx < %keys.length`,
      // so any `KEY_LIST` variant with `kl.keys.length <= idx` cannot reach this read.
      if (obj.variants.length > 0 && obj.variants.every(v => v && v.kind === D.V.KEY_LIST)) {
        if (key && key.kind === D.V.CONCRETE) {
          const idx = Number(key.value);
          if (Number.isInteger(idx) && idx >= 0) {
            const ks = [];
            for (let vi = 0; vi < obj.variants.length; vi++) {
              const kl = obj.variants[vi].keys;
              if (idx < kl.length && ks.indexOf(kl[idx]) < 0) ks.push(kl[idx]);
            }
            if (ks.length === 1) return D.setReg(state, instr.dest, D.concrete(ks[0], 'string', loc));
            if (ks.length > 1) return D.setReg(state, instr.dest, D.oneOf(ks, 'string', loc));
            return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
          }
        }
        const allKs = [];
        for (let vi = 0; vi < obj.variants.length; vi++) {
          const kl = obj.variants[vi].keys;
          for (let ki = 0; ki < kl.length; ki++) {
            if (allKs.indexOf(kl[ki]) < 0) allKs.push(kl[ki]);
          }
        }
        if (allKs.length === 0) return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        if (allKs.length === 1) return D.setReg(state, instr.dest, D.concrete(allKs[0], 'string', loc));
        return D.setReg(state, instr.dest, D.oneOf(allKs, 'string', loc));
      }
      const nonNullish = obj.variants.filter(
        v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
      );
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
      const prevDedup = ctx.step.idxProtoDedup;
      const dedup = iterVariants.length > 1
        ? { heap: newState.heap, key, seen: new Set(), objSeen: new Map(),
            impreciseBuf: [], impreciseSeen: new Set(),
            directBuf: [], directSeen: new Set() }
        : null;
      ctx.step.idxProtoDedup = dedup;
      let bufRecvVia = null;
      try {
        for (const variant of iterVariants) {
          const vVia = (variant && variant._via && variant._via.length > 0) ? variant._via : null;
          const covId = (dynEntry && !dynEntry.specialOnly && dynEntry.coveredObjIds) ? dynCovId(variant) : null;
          if (covId && dynEntry.coveredObjIds.indexOf(covId) !== -1) {
            if (!usedDynCovered || vVia) {
              usedDynCovered = true;
              if (dynEntry.val && dynEntry.val.kind !== D.V.BOTTOM) {
                collected.push(vVia ? attachViaIfFlowCarrier(dynEntry.val, vVia) : dynEntry.val);
              }
            }
            continue;
          }
          allDynCovered = false;
          if (dedup && newState.heap !== dedup.heap) {
            dedup.heap = newState.heap;
            dedup.seen.clear();
            dedup.objSeen.clear();
          }
          const impBefore = dedup ? dedup.impreciseBuf.length : 0;
          const dirBefore = dedup ? dedup.directBuf.length : 0;
          newState = await indexLookupForVariant(ctx, newState, variant, instr, loc, key);
          if (vVia && dedup && (dedup.impreciseBuf.length > impBefore || dedup.directBuf.length > dirBefore)) {
            bufRecvVia = D.mergeVia(bufRecvVia, vVia);
          }
          const v = D.getReg(newState, instr.dest);
          if (v && v.kind !== D.V.BOTTOM) {
            const taggedV = vVia ? attachViaIfFlowCarrier(v, vVia) : v;
            collected.push(taggedV);
            if (symBrandRows) symBrandRows.push({ variant, val: taggedV });
          }
        }
      } finally {
        ctx.step.idxProtoDedup = prevDedup;
      }
      if (symBrandRows && symBrandRows.length >= 2 && !usedDynCovered &&
          newState.heap === state.heap && !D.isDefiniteThrow(newState) &&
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
          const frozenPost = D.freezeState(newState);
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
      if (dedup && dedup.impreciseBuf.length > 0) {
        let joinedImp = D.joinMany(dedup.impreciseBuf, ctx.typeDB);
        if (bufRecvVia) joinedImp = attachViaIfFlowCarrier(joinedImp, bufRecvVia);
        const a = ctx.assumptions.raise(
          REASONS.UNIMPLEMENTED,
          'imprecise-index: computed index read with opaque key, joining every field as a sound over-approximation',
          loc
        );
        collected.push(D.withAssumptionIds(joinedImp, [a.id]));
      }
      if (dedup && dedup.directBuf.length > 0) {
        for (let di = 0; di < dedup.directBuf.length; di++) {
          const dv = dedup.directBuf[di];
          collected.push(bufRecvVia ? attachViaIfFlowCarrier(dv, bufRecvVia) : dv);
        }
      }
      let disjOut = D.setReg(newState, instr.dest, collected.length > 0 ? D.joinMany(collected, ctx.typeDB) : D.bottom());
      const splitDisj = await maybeSplitSpecialProtoKeyRead(disjOut);
      if (splitDisj) return splitDisj;
      if (allDynCovered && dynKeyHit && !dynEntry.partial && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
        disjOut = D.addDynIdxSameValReg(disjOut, dynKeyHit, instr.dest);
        return disjOut;
      }
      if (dynEntry && dynEntry.specialOnly && dynKeyHit && !D.isDefiniteThrow(disjOut) &&
          disjOut.heap === state.heap && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
        disjOut = D.addDynIdxSameValReg(disjOut, dynKeyHit, instr.dest);
        return disjOut;
      }
      return recordPureDynRead(disjOut);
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
      return hitSt;
    }
    let singleOut = await indexLookupForVariant(ctx, state, obj, instr, loc, key);
    if (singleObjVia) {
      const sv = D.getReg(singleOut, instr.dest);
      const taggedSv = attachViaIfFlowCarrier(sv, singleObjVia);
      if (taggedSv !== sv) singleOut = D.setReg(singleOut, instr.dest, taggedSv);
    }
    const splitSingle = await maybeSplitSpecialProtoKeyRead(singleOut);
    if (splitSingle) return splitSingle;
    if (dynEntry && dynEntry.specialOnly && dynKeyHit && !D.isDefiniteThrow(singleOut) &&
        singleOut.heap === state.heap && instr.dest != null && instr.dest !== instr.object && instr.dest !== instr.key) {
      singleOut = D.addDynIdxSameValReg(singleOut, dynKeyHit, instr.dest);
      return singleOut;
    }
    return recordPureDynRead(singleOut);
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

  async function indexLookupForVariant(ctx, state, obj, instr, loc, resolvedKey) {
    const key = resolvedKey !== undefined ? resolvedKey : D.getReg(state, instr.key);
    if (!obj || obj.kind === D.V.BOTTOM || !key || key.kind === D.V.BOTTOM) {
      return D.setReg(state, instr.dest, D.bottom());
    }

    // First-class immutable for-in key list (`CAST('forInKeys', obj)`).
    if (obj && obj.kind === D.V.KEY_LIST) {
      const kl = obj.keys;
      if (key && key.kind === D.V.CONCRETE) {
        const idx = Number(key.value);
        if (Number.isInteger(idx) && idx >= 0 && idx < kl.length) {
          return D.setReg(state, instr.dest, D.concrete(kl[idx], 'string', loc));
        }
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      if (kl.length === 0) {
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      if (kl.length === 1) {
        return D.setReg(state, instr.dest, D.concrete(kl[0], 'string', loc));
      }
      return D.setReg(state, instr.dest, D.oneOf(kl, 'string', loc));
    }

    // Proxy computed index access (`proxy[k]`): invoke `handler.get` trap if
    // present, otherwise forward to non-Proxy targets without revisiting cycles.
    if (obj && obj.kind === D.V.OBJECT && obj.objId) {
      const pCell = D.overlayGetRaw(state.heap, obj.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, obj, 'get');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return D.setReg(state, instr.dest, D.bottom());
        }
        if (chain.revoked) state = markMayThrow(state);
        let outState = null;
        let outVal = null;
        const trapKey = toProxyTrapKey(ctx, state, key, loc);
        for (const tr of chain.traps) {
          const r = await invokeCalleeValue(
            ctx, state, instr, tr.trap, tr.handler,
            [tr.target, trapKey, tr.proxy], loc
          );
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
        for (const tgt of chain.targets) {
          const st2 = await indexLookupForVariant(ctx, state, tgt, instr, loc, key);
          const v2 = D.getReg(st2, instr.dest);
          outState = outState ? D.joinStates(outState, st2, ctx.typeDB) : st2;
          outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
        }
        if (outState) {
          return D.setReg(outState, instr.dest, outVal || D.concrete(undefined, undefined, loc));
        }
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
    }

    if (key && key.kind === D.V.DISJUNCT && Array.isArray(key.variants) && key.variants.length > 0 &&
        key.variants.every(kv => kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' && kv.symbolName)) {
      let accState = state;
      const vals = [];
      for (let ki = 0; ki < key.variants.length; ki++) {
        accState = await indexLookupForVariant(ctx, accState, obj, instr, loc, key.variants[ki]);
        const v = D.getReg(accState, instr.dest);
        if (v && v.kind !== D.V.BOTTOM) vals.push(v);
      }
      return D.setReg(accState, instr.dest, vals.length > 0 ? D.joinMany(vals, ctx.typeDB) : D.bottom());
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
        isKeyInBoundsForDenseArray(ctx, cell1, obj.objId, instr.object, key);
      const getters = accessorClosures(state, obj, 'get', keyStr, isSymKey ? 'symbol' : 'field');
      if (getters.length > 0) {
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
      const cell = D.overlayGet(state.heap, obj.fnCell);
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
              out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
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
                const taggedCtor = (keyIsPrimBp && !(bpCell0 && bpCell0.fields && hasOwn(bpCell0.fields, 'constructor')))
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
              const tagBpProto = (v) => (keyIsPrimBp && !(bpCell0 && bpCell0.fields && hasOwn(bpCell0.fields, '__proto__')) &&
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
                  const fv = pc.fields[pk];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, fv, pid, pk, loc) : fv);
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
                  out.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pCw, pid, null, loc) : pCw);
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
        const keyInBoundsDense = isKeyInBoundsForDenseArray(ctx, cell, obj.objId, instr.object, key);
        const lookup = (keyStr) => propLookupForVariant(ctx, state, obj, {
          object: instr.object,
          propName: keyStr,
          dest: instr.dest,
          keyInBounds: keyInBoundsDense && /^\d+$/.test(keyStr),
        }, loc);

        // Case 2: OneOf key.
        if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values)) {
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
        for (const k in cell.fields) {
          if (isArrayCell && k === 'length') continue;
          if (readKeyPat && !strPatternMatches(readKeyPat, k)) continue;
          if (!numericKeyCouldMatchProp(key, k)) continue;
          if (keyExcludesOwnName(k)) continue;
          const fv = cell.fields[k];
          if (!fv) continue;
          collected.push(fv);
        }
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
                const savedGetterThrew = ctx.step.instrThrew;
                ctx.step.instrThrew = false;
                const gr = await invokeAccessor(ctx, state, gv, obj, [], loc);
                const gDefThrow = !!(ctx.step.instrThrew || (gr.state && D.isDefiniteThrow(gr.state)));
                ctx.step.instrThrew = savedGetterThrew;
                if (gr.state && gr.state !== state) {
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
                  collected.push(gr.value);
                }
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
        const isOwnKeyVariant = (kv) => !!(obj && obj.objId &&
          !D.cellMeta(cell, 'hasDeletedProp') && kv && kv.ownKeyOf && (
            (!cell.isSummary && kv.ownKeyOf.has(obj.objId)) ||
            (recvRefTok && kv.ownKeyOf.has(recvRefTok))
          ));
        const isForInKeyVariant = (kv) => !!(obj && obj.objId &&
          !D.cellMeta(cell, 'hasDeletedProp') && kv && kv.forInOf && (
            (!cell.isSummary && kv.forInOf.has(obj.objId)) ||
            (recvRefTok && kv.forInOf.has(recvRefTok))
          ));
        const keyVariantsForProto = (key && key.kind !== D.V.BOTTOM)
          ? D.disjunctVariants(key).filter((kv) => !isOwnKeyVariant(kv))
          : [];
        const keyIsOwnOfObj = !!(key && key.kind !== D.V.BOTTOM && keyVariantsForProto.length === 0);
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
            const keyIsPrim = !!(key && key.kind !== D.V.BOTTOM &&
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
              return keyIsPrim ? Object.freeze(Object.assign({}, withPath, { implicitProtoKey: ipk })) : withPath;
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
            const keyIsForInOfObj = keyVariantsForProto.length > 0 &&
              keyVariantsForProto.every(isForInKeyVariant);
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
              if (!pc) continue;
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
                      const savedGetterThrew = ctx.step.instrThrew;
                      ctx.step.instrThrew = false;
                      const gr = await invokeAccessor(ctx, state, gv, obj, [], loc);
                      const gDefThrow = !!(ctx.step.instrThrew || (gr.state && D.isDefiniteThrow(gr.state)));
                      ctx.step.instrThrew = savedGetterThrew;
                      if (gr.state && gr.state !== state) {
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
                        const retV = isBuiltinPid ? tagProtoPollutionRead(ctx, gr.value, pid, pk, loc) : gr.value;
                        collected.push(retV);
                      }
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
                collected.push(isBuiltinPid ? tagProtoPollutionRead(ctx, pCw, pid, null, loc) : pCw);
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
              } else {
                collected.push(protoOpaqueReadValue(ctx, state, protoOpaqueAcc, loc, keyMayBeSym));
              }
            }
          }
        }
        const metaOpaqueSrc = D.cellMeta(cell, 'opaqueSource');
        if (metaOpaqueSrc) collected.push(metaOpaqueSrc);
        const metaAny = D.cellMeta(cell, 'any');
        if (metaAny) collected.push(metaAny);
        const metaComputed = D.cellMeta(cell, 'computedWrite');
        if (metaComputed) collected.push(metaComputed);
        if (D.cellMeta(cell, 'urlParamsBacked')) {
          collected.push(D.opaque(obj.assumptionIds || [], 'String', loc, ['url']));
        }
        if (collected.length > 0) {
          if (isArrayCell || cell.kind === 'Object' || cell.kind === 'object') {
            collected.push(D.concrete(undefined, undefined, loc));
          }
          const bulk = ctx && ctx.step.idxProtoDedup && ctx.step.idxProtoDedup.key === key &&
            ctx.step.idxProtoDedup.impreciseBuf ? ctx.step.idxProtoDedup : null;
          if (bulk) {
            for (let ci = 0; ci < collected.length; ci++) {
              const cv = collected[ci];
              if (cv && cv.kind !== D.V.BOTTOM && !bulk.impreciseSeen.has(cv)) {
                bulk.impreciseSeen.add(cv);
                bulk.impreciseBuf.push(cv);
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
        if ((cell.kind === 'String' || cell.kind === 'Number' || cell.kind === 'Boolean') &&
            !builtinProtoHasOpaqueMeta(state, cell.kind)) {
          const boxPrim = primIndexLookup(ctx, state, obj, cell.kind, key, loc);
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
      }
    }

    if (obj && obj.kind === D.V.OPAQUE) {
      if (obj.typeNames && obj.typeNames.size > 1) {
        let accState = state;
        const parts = [];
        for (const tn of obj.typeNames) {
          const copy = Object.assign({}, obj);
          copy.typeName = tn;
          delete copy.typeNames;
          const stTn = await indexLookupForVariant(ctx, state, Object.freeze(copy), instr, loc, key);
          accState = accState === state ? stTn : D.joinStates(accState, stTn, ctx.typeDB);
          const vTn = D.getReg(stTn, instr.dest);
          if (vTn && vTn.kind !== D.V.BOTTOM) parts.push(vTn);
        }
        return D.setReg(accState, instr.dest, parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom());
      }
      const elemType = (obj.innerType && dbType(ctx.typeDB, obj.innerType))
        ? obj.innerType
        : iteratedElementType(ctx, obj.typeName);
      const forInKeySan = (obj.typeName === 'Array' && obj.innerType === 'String' &&
        obj.sanitizedFor && obj.sanitizedFor.size > 0) ? obj.sanitizedFor : null;
      const forInKeyOwners = (obj.typeName === 'Array' && obj.innerType === 'String' &&
        obj.forInOf && obj.forInOf.size > 0) ? obj.forInOf : null;
      const forInKeyFresh = !!(obj.typeName === 'Array' && obj.innerType === 'String' && obj.keyFresh);
      const forInKeySourceSym = (obj.typeName === 'Array' && obj.innerType === 'String' &&
        typeof obj._keySourceSym === 'string' && obj._keySourceSym.length > 0)
        ? obj._keySourceSym : null;
      const attachForInKeySan = (v) => {
        const carryDomHtml = (elemType && obj.domHtml) ? obj.domHtml : null;
        const carryDetachedCell = (elemType && typeof obj.domCell === 'string' && obj.domCell.startsWith('celchild:'))
          ? obj.domCell : null;
        if (!forInKeySan && !forInKeyOwners && !forInKeyFresh && !forInKeySourceSym &&
            !carryDomHtml && !carryDetachedCell) return v;
        const ex = {};
        if (forInKeySan) ex.sanitizedFor = forInKeySan;
        if (forInKeyOwners) ex.forInOf = forInKeyOwners;
        if (forInKeyFresh) ex.keyFresh = true;
        if (forInKeySourceSym) ex._keySourceSym = forInKeySourceSym;
        if (carryDomHtml) ex.domHtml = carryDomHtml;
        if (carryDetachedCell) ex.domCell = carryDetachedCell;
        return Object.freeze(Object.assign({}, v, ex));
      };
      // Symbol-keyed read on an Opaque receiver (`o[Symbol.toStringTag]`,
      // `o[Symbol.iterator]`): route through propLookupForVariant's symbol
      // namespace identically to OBJECT/CLOSURE/CONCRETE receivers.
      if (key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol') {
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object,
          propName: key.symbolName || 'any',
          propKind: 'symbol',
          dest: instr.dest,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      // Concrete key on an Opaque receiver: numeric indexing on a typed
      // iterable (`NodeList[0]`, `HTMLCollection[0]`, `FileList[0]`)
      // yields `iteratesType`; named property access (`document["cookie"]`,
      // `window["eval"]`, `el.dataset["token"]`) routes through
      // propLookupForVariant identically to dotted access.
      const forInKeyProvesOwnOnJson = (keyStr) => {
        if (!obj.jsonDecoded || obj.domCell ||
            (ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated))) return false;
        if (obj.typeName && obj.typeName !== 'Object' && obj.typeName !== 'Array') return false;
        const candProtos = obj.typeName === 'Array'
          ? ['builtin:Array.prototype', 'builtin:Object.prototype']
          : (obj.notArray ? ['builtin:Object.prototype'] : ['builtin:Object.prototype', 'builtin:Array.prototype']);
        if (!obj.typeName && !obj.objectOrNull) {
          candProtos.push('builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
        }
        for (let pi = 0; pi < candProtos.length; pi++) {
          const pid = candProtos[pi];
          const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
          if (!pc) continue;
          if (D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
              D.cellMeta(pc, 'hasAccessor') || D.cellMeta(pc, 'any') ||
              D.cellMeta(pc, 'hasDeletedProp')) {
            return false;
          }
          if (pc.protoUnknown || pc.protos) return false;
          if (pid === 'builtin:Object.prototype') {
            if (pc.proto !== undefined && pc.proto !== null) return false;
          } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
            return false;
          }
          if (pc.fields && hasOwn(pc.fields, keyStr) && !(pc.nonEnum && pc.nonEnum.has(keyStr))) return false;
          if (pc.getters && hasOwn(pc.getters, keyStr) && !(pc.nonEnum && pc.nonEnum.has(keyStr))) return false;
          const cw = D.cellMeta(pc, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const skipProtoCw = keyStr === '__proto__' && !D.cellMeta(pc, 'definedOwnProto');
            if (!skipProtoCw && cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), keyStr)) {
              return false;
            }
          }
        }
        return true;
      };
      if (exactKStr !== null) {
        const keyStr = exactKStr;
        if (obj.domEmpty && /^\d+$/.test(keyStr)) {
          return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
        }
        if (obj.typeName === 'NamedNodeMap' && obj.domCell && /^(?:0|[1-9]\d*)$/.test(keyStr)) {
          const am = /^dom:getElementById\(([^()]+)\)\.attributes$/.exec(obj.domCell);
          if (am) {
            const staticAttrs = staticDomAttrsForId(ctx, state, am[1]);
            if (staticAttrs) {
              const idx = Number(keyStr);
              if (idx < staticAttrs.length) {
                return D.setReg(state, instr.dest, D.withDomCell(
                  D.opaque(obj.assumptionIds || [], 'Attr', loc, obj.labels),
                  obj.domCell + '[' + idx + ']'
                ));
              }
              return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
            }
          }
        }
        if (elemType && /^\d+$/.test(keyStr)) {
          return D.setReg(state, instr.dest,
            attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels)));
        }
        const recvRefTok = (obj.jsonDecoded && instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        let isOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        if (!isOwnKey && recvRefTok && key && key.kind !== D.V.BOTTOM &&
            D.disjunctVariants(key).every(kv => kv && kv.forInOf && kv.forInOf.has(recvRefTok)) &&
            forInKeyProvesOwnOnJson(keyStr)) {
          isOwnKey = true;
        }
        if (!isOwnKey && obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
            /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < 4294967295 &&
            instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
          const sTok = resolveSummaryArrRegToken(ctx, instr.object);
          if (sTok && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTok))) {
            isOwnKey = true;
          }
        }
        const v = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: keyStr, dest: instr.dest, isOwnKey,
        }, loc);
        return D.setReg(state, instr.dest, v);
      }
      if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
        const recvRefTokOneOf = (obj.jsonDecoded && instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const oneOfOwnKey = !!(recvRefTokOneOf && key.ownKeyOf && key.ownKeyOf.has(recvRefTokOneOf));
        const oneOfForIn = !oneOfOwnKey && !!(recvRefTokOneOf && key.forInOf && key.forInOf.has(recvRefTokOneOf));
        const sTokOneOf = (obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
            instr && instr.object != null)
          ? resolveSummaryArrRegToken(ctx, instr.object)
          : null;
        const oneOfInBounds = !!(sTokOneOf && key.inBoundsOf && inBoundsSetMatchesToken(ctx, key.inBoundsOf, sTokOneOf));
        const staticAttrsOneOf = (obj.typeName === 'NamedNodeMap' && obj.domCell)
          ? (() => {
              const am = /^dom:getElementById\(([^()]+)\)\.attributes$/.exec(obj.domCell);
              return am ? staticDomAttrsForId(ctx, state, am[1]) : null;
            })()
          : null;
        const collected = [];
        for (const kv of key.values) {
          const keyStr = String(kv);
          const isOwnOneOf = oneOfOwnKey ||
            (oneOfForIn && forInKeyProvesOwnOnJson(keyStr)) ||
            !!(oneOfInBounds && /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < 4294967295);
          let v;
          if (obj.domEmpty && /^\d+$/.test(keyStr)) {
            v = D.concrete(undefined, undefined, loc);
          } else if (staticAttrsOneOf && /^(?:0|[1-9]\d*)$/.test(keyStr)) {
            const idx = Number(keyStr);
            v = idx < staticAttrsOneOf.length
              ? D.withDomCell(
                  D.opaque(obj.assumptionIds || [], 'Attr', loc, obj.labels),
                  obj.domCell + '[' + idx + ']'
                )
              : D.concrete(undefined, undefined, loc);
          } else if (elemType && /^\d+$/.test(keyStr)) {
            v = attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels));
          } else {
            v = propLookupForVariant(ctx, state, obj, {
              object: instr.object, propName: keyStr, dest: instr.dest, isOwnKey: isOwnOneOf,
            }, loc);
          }
          if (v && v.kind !== D.V.BOTTOM) collected.push(v);
        }
        if (collected.length > 0) return D.setReg(state, instr.dest, D.joinMany(collected, ctx.typeDB));
      }
      if (obj.domEmpty && isDefinitelyNumberVal(key)) {
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      // Pair-iterable Web APIs (`for (const [k, v] of params/fd/headers)`):
      // synthesize a 2-element `[key, val]` array carrying the collection's
      // source labels so array destructuring receives tainted keys & values.
      if (obj.typeName === 'URLSearchParams' || obj.typeName === 'FormData' || obj.typeName === 'Headers') {
        const srcLabel = obj.typeName === 'URLSearchParams' ? 'url'
          : (obj.typeName === 'FormData' ? 'postMessage' : 'network');
        const pairLabels = mergeLabelSets(obj.labels, D.freezeSet([srcLabel]));
        const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
        if (obj.typeName === 'URLSearchParams') {
          const a = ctx.assumptions.raise(
            sourceLabelToReason('url'),
            'iterating URLSearchParams yields attacker-controlled query entries',
            loc,
            { chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(a.id);
          recordSourceDelivery(ctx, 'url', 'location-search', a.id);
        }
        const kVal = D.opaque(chainIds, 'String', loc, pairLabels);
        const vVal = D.opaque(chainIds, 'String', loc, pairLabels);
        const pair = allocArrayFromValues(ctx, state, instr, 'pe', [kVal, vVal], 2, loc);
        return D.setReg(pair.state, instr.dest, pair.ref);
      }
      if (obj.typeName && PRIMITIVE_OPAQUE_TYPES.has(obj.typeName) &&
          !builtinProtoHasUnknown(state, obj.typeName)) {
        const primRes = primIndexLookup(ctx, state, obj, obj.typeName, key, loc, true);
        if (primRes) return D.setReg(state, instr.dest, primRes);
      }
      // ECMA-262 §20.1.2: standard built-in constructors (`Object`, `Array`,
      // `Function`, `String`, `Number`, `Boolean`, `Date`) have no built-in
      // numeric own or inherited properties; numeric indexing (`Object[i]`)
      // yields `undefined` joined with any user-written numeric/computed writes.
      if (obj.typeName && KNOWN_BUILTIN_CTOR_PROPS[obj.typeName] &&
          obj.typeName !== 'GlobalRegExpCtor' &&
          !(obj.labels && obj.labels.size > 0) &&
          isDefinitelyNumberVal(key) &&
          !builtinProtoHasUnknown(state, 'Function')) {
        const tdCtor = dbType(ctx.typeDB, obj.typeName);
        const gc = (state.heap && tdCtor && typeof tdCtor.builtinName === 'string')
          ? D.overlayGet(state.heap, 'dom:global:' + tdCtor.builtinName) : null;
        const gcBad = !!(gc && (D.cellMeta(gc, 'hasAccessor') || D.cellMeta(gc, 'any') ||
          D.cellMeta(gc, 'widened') || D.cellMeta(gc, 'opaqueSource') ||
          (gc.getters && Object.keys(gc.getters).length > 0)));
        if (!gcBad) {
          const out = [D.concrete(undefined, undefined, loc)];
          if (gc && gc.fields) {
            for (const pk in gc.fields) {
              if (!numericKeyCouldMatchProp(key, pk)) continue;
              const fv = gc.fields[pk];
              if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
            }
          }
          if (gc) {
            const gCw = D.cellMeta(gc, 'computedWrite');
            if (gCw && gCw.kind !== D.V.BOTTOM) {
              const gCwKey = D.cellMeta(gc, 'computedWriteKey');
              if (cwKeyCouldMatchProp(gCwKey, '0')) out.push(gCw);
            }
          }
          const untrackedVal = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, null);
          if (untrackedVal && untrackedVal.kind !== D.V.BOTTOM) out.push(untrackedVal);
          if (state.heap) {
            pushProtoChainIndexMatches(ctx, state, ctorGlobalProtoStart(gc, out, loc), key, null, out, loc);
          }
          return D.setReg(state, instr.dest, D.joinMany(out, ctx.typeDB));
        }
      }
      // Opaque receiver with non-concrete key: preserve its label set,
      // mint JSON array element `[0]` when iterating a JSON-decoded array
      // (`for (const x of JSON.parse(h))`), and consult `iteratesType`
      // for typed iterables (NodeList, HTMLCollection, FileList).
      if (obj.jsonDecoded && obj.formula && obj.formula.symName &&
          obj.labels && obj.labels.size > 0) {
        const recvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const keyDelFreshF = !!(key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => !!(kv && kv.keyFresh)));
        const keyHasSnapF = !!(key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).some(kv => kv && ((kv.ownKeyOf && kv.ownKeyOf.size > 0) || (kv.forInOf && kv.forInOf.size > 0))));
        let isOwnKey = !!(recvRefTok && keyDelFreshF && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        if (!isOwnKey && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
            instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
          const sTok = resolveSummaryArrRegToken(ctx, instr.object);
          if (sTok && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTok))) {
            isOwnKey = true;
          }
        }
        const staleKeyAfterDelete = keyHasSnapF && !keyDelFreshF;
        const canUseForInFormulaShortcut = isOwnKey || !keyHasSnapF || (
          keyDelFreshF &&
          protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', true, false) &&
          (obj.notArray || protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', true, false))
        );
        if (!staleKeyAfterDelete && canUseForInFormulaShortcut) {
          let elem = propLookupForVariant(ctx, state, obj, {
            object: instr.object, propName: '0', dest: instr.dest, isOwnKey,
          }, loc);
          if (!isOwnKey && keyHasSnapF && state && state.heap) {
            let extraLabels = null;
            const scanProtoLabels = (pid) => {
              const pc = D.overlayGet(state.heap, pid);
              if (!pc) return;
              if (pc.fields) {
                for (const fk in pc.fields) {
                  if (pc.nonEnum && pc.nonEnum.has(fk)) continue;
                  const fv = pc.fields[fk];
                  if (fv && fv.labels && fv.labels.size > 0) {
                    extraLabels = extraLabels ? D.unionLabels(extraLabels, fv.labels) : fv.labels;
                  }
                }
              }
              const anyV = D.cellMeta(pc, 'any');
              if (anyV && anyV.labels && anyV.labels.size > 0) {
                extraLabels = extraLabels ? D.unionLabels(extraLabels, anyV.labels) : anyV.labels;
              }
              const cwV = D.cellMeta(pc, 'computedWrite');
              if (cwV && cwV.labels && cwV.labels.size > 0) {
                extraLabels = extraLabels ? D.unionLabels(extraLabels, cwV.labels) : cwV.labels;
              }
            };
            scanProtoLabels('builtin:Object.prototype');
            if (!obj.notArray) scanProtoLabels('builtin:Array.prototype');
            if (extraLabels && extraLabels.size > 0) {
              elem = D.withLabels(elem, elem.labels ? D.unionLabels(elem.labels, extraLabels) : extraLabels);
            }
          }
          return D.setReg(state, instr.dest, elem);
        }
      }
      if (obj.elemTypes && obj.typeName === 'Array' && !elemType &&
          !(ctx && ctx.opaque.metaMutated) && key && key.kind !== D.V.BOTTOM &&
          (key.kind === D.V.INTERVAL || (key.kind === D.V.OPAQUE && key.typeName === 'Number'))) {
        const parts = obj.elemTypes.split('|');
        const nextJdE = nextJsonDepthForRead(ctx, state, obj, false);
        const outVars = [];
        for (let pi = 0; pi < parts.length; pi++) {
          let v = D.opaque(obj.assumptionIds, parts[pi], loc, obj.labels);
          if (obj.jsonDecoded && !(ctx && ctx.opaque.jsonPropMutated)) {
            v = Object.freeze(Object.assign({}, v, nextJdE !== null ? { jsonDecoded: true, jsonDepth: nextJdE } : { jsonDecoded: true }));
          } else if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
            v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
          }
          outVars.push(v);
        }
        return D.setReg(state, instr.dest, outVars.length === 1 ? outVars[0] : D.disjunct(outVars, loc));
      }
      let fallbackVal = attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels));
      if (!elemType && !fallbackVal._keySourceSym) {
        const srcSym = (typeof obj._keySourceSym === 'string' && obj._keySourceSym.length > 0)
          ? obj._keySourceSym
          : (obj.formula && obj.formula.symName ? obj.formula.symName : null);
        if (srcSym) fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { _keySourceSym: srcSym }));
      }
      if ((obj.jsonDecoded || obj.jsonOrProto) && !elemType) {
        const recvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        let keyIsStrictOwnJson = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        if (!keyIsStrictOwnJson && obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
            instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
          const sTokIdx = resolveSummaryArrRegToken(ctx, instr.object);
          if (sTokIdx && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTokIdx))) {
            keyIsStrictOwnJson = true;
          }
        }
        const candTypesJ = obj.typeName === 'Array'
          ? ['Array']
          : ((obj.typeName === 'Object' || obj.objectOrNull)
            ? (obj.notArray ? ['Object'] : ['Object', 'Array'])
            : (obj.notArray ? ['String', 'Object', 'Number', 'Boolean'] : ['String', 'Array', 'Object', 'Number', 'Boolean']));
        const protoCellEmpty = (pid) => {
          const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
          if (!pc) return true;
          if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
              D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'opaqueSource') ||
              D.cellMeta(pc, 'hasAccessor')) return false;
          if ((pc.getters && Object.keys(pc.getters).length > 0) ||
              (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
          if (pc.fields && Object.keys(pc.fields).length > 0) return false;
          if (pc.protoUnknown || pc.protos) return false;
          if (pid === 'builtin:Object.prototype') {
            if (pc.proto !== undefined && pc.proto !== null) return false;
          } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
            return false;
          }
          return true;
        };
        let allCandProtosEmpty = protoCellEmpty('builtin:Object.prototype');
        for (let ci = 0; allCandProtosEmpty && ci < candTypesJ.length; ci++) {
          if (candTypesJ[ci] !== 'Object' && !protoCellEmpty(builtinProtoId(candTypesJ[ci]))) {
            allCandProtosEmpty = false;
          }
        }
        let allCandProtosPureJson = allCandProtosEmpty;
        if (!allCandProtosPureJson) {
          allCandProtosPureJson = protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', true, false);
          for (let ci = 0; allCandProtosPureJson && ci < candTypesJ.length; ci++) {
            if (candTypesJ[ci] !== 'Object' &&
                !protoCellStaysInJsonClosure(state, builtinProtoId(candTypesJ[ci]), true, false)) {
              allCandProtosPureJson = false;
            }
          }
        }
        const keyDelFresh = !!(key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => !!(kv && kv.keyFresh)));
        const keyIsStrictOwnInBounds = !!(obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
          instr && instr.object != null && key && key.kind !== D.V.BOTTOM && (() => {
            const sTokIdx = resolveSummaryArrRegToken(ctx, instr.object);
            return !!(sTokIdx && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTokIdx)));
          })());
        const keyIsStrictOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
        const keyIsForInRaw = !!(obj.jsonDecoded && !(ctx && ctx.opaque.metaMutated) && recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.forInOf && kv.forInOf.has(recvRefTok)));
        const keyIsNumRaw = !!(obj.jsonDecoded && !(ctx && ctx.opaque.metaMutated) &&
          key && key.kind !== D.V.BOTTOM && (
          key.kind === D.V.INTERVAL ||
          (key.kind === D.V.OPAQUE && key.typeName === 'Number')
        ));
        const keyIsForInJsonClean = keyIsForInRaw && allCandProtosEmpty;
        const keyIsForInPureJson = keyIsForInRaw && allCandProtosPureJson;
        const keyIsNumJsonClean = keyIsNumRaw && allCandProtosEmpty;
        const keyOwnOrNumShape = !!(obj.jsonDecoded && !(ctx && ctx.opaque.metaMutated) &&
          key && key.kind !== D.V.BOTTOM && (
          keyIsStrictOwnJson ||
          keyIsForInJsonClean ||
          keyIsNumJsonClean
        ));
        const noJsonPropMut = !(ctx && ctx.opaque.jsonPropMutated);
        const keyIsOwnOrNum = noJsonPropMut && !!(obj.jsonDecoded && !(ctx && ctx.opaque.metaMutated) && (
          keyIsStrictOwnInBounds ||
          (keyIsStrictOwnKey && keyDelFresh) ||
          (keyIsForInPureJson && keyDelFresh) ||
          (keyIsNumJsonClean && !(ctx && ctx.opaque.jsonPropDeleted))
        ));
        if (keyIsOwnOrNum) {
          const strictOwnDepth = keyIsStrictOwnInBounds ||
            (keyIsStrictOwnKey && keyDelFresh) ||
            (keyIsForInJsonClean && keyDelFresh) ||
            (keyIsNumJsonClean && !(ctx && ctx.opaque.jsonPropDeleted));
          const nextJdK = nextJsonDepthForRead(ctx, state, obj, strictOwnDepth);
          fallbackVal = Object.freeze(Object.assign({}, fallbackVal, nextJdK !== null ? { jsonDecoded: true, jsonDepth: nextJdK } : { jsonDecoded: true }));
          if (!allCandProtosEmpty && keyIsForInPureJson && !keyIsStrictOwnKey && state && state.heap) {
            let extraLabels = null;
            const scanProtoLabels = (pid) => {
              const pc = D.overlayGet(state.heap, pid);
              if (!pc) return;
              if (pc.fields) {
                for (const fk in pc.fields) {
                  if (pc.nonEnum && pc.nonEnum.has(fk)) continue;
                  const fv = pc.fields[fk];
                  if (fv && fv.labels && fv.labels.size > 0) {
                    extraLabels = extraLabels ? D.unionLabels(extraLabels, fv.labels) : fv.labels;
                  }
                }
              }
              const anyV = D.cellMeta(pc, 'any');
              if (anyV && anyV.labels && anyV.labels.size > 0) {
                extraLabels = extraLabels ? D.unionLabels(extraLabels, anyV.labels) : anyV.labels;
              }
              const cwV = D.cellMeta(pc, 'computedWrite');
              if (cwV && cwV.labels && cwV.labels.size > 0) {
                extraLabels = extraLabels ? D.unionLabels(extraLabels, cwV.labels) : cwV.labels;
              }
            };
            scanProtoLabels('builtin:Object.prototype');
            for (let ci = 0; ci < candTypesJ.length; ci++) {
              if (candTypesJ[ci] !== 'Object') scanProtoLabels(builtinProtoId(candTypesJ[ci]));
            }
            if (extraLabels && extraLabels.size > 0) {
              fallbackVal = D.withLabels(fallbackVal, fallbackVal.labels ? D.unionLabels(fallbackVal.labels, extraLabels) : extraLabels);
            }
          }
        } else if ((keyOwnOrNumShape || keyIsForInPureJson) &&
            !(ctx && ctx.opaque.jsonOrProtoMutated)) {
          fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { jsonOrProto: true }));
        } else {
          // ECMA-262 §25.5.1 + §10.1.8: for a clean JSON-decoded receiver with
          // a non-Symbol key and prototype cells without opaque/accessor/custom
          // chain mutations, every possible read result is either an own JSON
          // value (`jsonDecoded` with strict +1 `jsonDepth`), `undefined`, an
          // inherited prototype method (`Function`), `length` (`Number`), a
          // candidate built-in constructor (`constructor`), a candidate built-in
          // prototype (`__proto__`), OR an ordinary data write inherited from a
          // candidate built-in prototype cell (`fields`/`any`/`computedWrite`,
          // tagged with prototype-pollution provenance). Keeping own JSON values
          // separate from inherited prototype writes preserves `jsonDecoded` and
          // `jsonDepth` even after `Object.prototype` receives ordinary writes.
          const isNonSymPrimTypeName = (tn) =>
            tn === 'String' || tn === 'string' ||
            tn === 'Number' || tn === 'number' ||
            tn === 'Boolean' || tn === 'boolean' ||
            tn === 'BigInt' || tn === 'bigint';
          const keyNoSym = !!(key && key.kind !== D.V.BOTTOM && !key.freshExpando &&
            D.disjunctVariants(key).every((kv) => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.CONCRETE) return typeof kv.value !== 'symbol';
              if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => typeof x !== 'symbol');
              if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
              if (kv.kind === D.V.OPAQUE) {
                if (kv.jsonDecoded || (kv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) return true;
                if (kv.typeNames && kv.typeNames.size > 0) {
                  for (const tn of kv.typeNames) if (!isNonSymPrimTypeName(tn)) return false;
                  return true;
                }
                return isNonSymPrimTypeName(kv.typeName);
              }
              return false;
            }));
          if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
              (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array') &&
              keyNoSym && !obj.domCell) {
            const candTypes = candTypesJ;
            const protoSafeForSeparated = (pid) => {
              const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
              if (!pc) return true;
              if (D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
                  D.cellMeta(pc, 'hasAccessor')) return false;
              if ((pc.getters && Object.keys(pc.getters).length > 0) ||
                  (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
              if (pc.protoUnknown || pc.protos) return false;
              if (pid === 'builtin:Object.prototype') {
                if (pc.proto !== undefined && pc.proto !== null) return false;
              } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
                return false;
              }
              return true;
            };
            let allProtosSafe = protoSafeForSeparated('builtin:Object.prototype');
            for (let ci = 0; allProtosSafe && ci < candTypes.length; ci++) {
              if (candTypes[ci] !== 'Object' && !protoSafeForSeparated(builtinProtoId(candTypes[ci]))) {
                allProtosSafe = false;
              }
            }
            if (allProtosSafe) {
              const readPatJ = strPatternOfKey(key);
              const nextJdClean = nextJsonDepthForRead(ctx, state, obj, true);
              const outJ = [
                Object.freeze(Object.assign({}, fallbackVal, nextJdClean !== null ? { jsonDecoded: true, jsonDepth: nextJdClean } : { jsonDecoded: true })),
              ];
              if (!keyIsForInRaw) {
                outJ.push(D.concrete(undefined, undefined, loc));
                const keyIsNumericOrArrIdx = isDefinitelyNumberVal(key) || (
                  key && key.kind !== D.V.BOTTOM &&
                  D.disjunctVariants(key).every(kv => !kv || kv.kind === D.V.BOTTOM ||
                    kv.kind === D.V.INTERVAL ||
                    (kv.kind === D.V.OPAQUE && (kv.typeName === 'Number' ||
                      (kv.sanitizedFor && (kv.sanitizedFor.has('arr-idx') || kv.sanitizedFor.has('num'))))))
                );
                if (!keyIsNumericOrArrIdx) {
                  outJ.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
                }
                if ((!readPatJ || strPatternMatches(readPatJ, 'length')) &&
                    numericKeyCouldMatchProp(key, 'length') &&
                    (!obj.notArray || !obj.typeName)) {
                  outJ.push(D.interval(0, Infinity, loc, undefined, true));
                }
                const keyIsPrimJ = D.disjunctVariants(key).every((kv) => {
                  if (!kv || kv.kind === D.V.BOTTOM) return true;
                  if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
                  if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
                  if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
                  if (kv.kind === D.V.OPAQUE) {
                    if (kv.typeNames && kv.typeNames.size > 0) {
                      for (const tn of kv.typeNames) if (!isNonSymPrimTypeName(tn)) return false;
                      return true;
                    }
                    return isNonSymPrimTypeName(kv.typeName);
                  }
                  return false;
                });
                if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                    (!readPatJ || strPatternMatches(readPatJ, 'constructor')) &&
                    numericKeyCouldMatchProp(key, 'constructor')) {
                  const cCoerced = keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj);
                  const cTag = [cCoerced ? 'constructor:coerced' : 'constructor'];
                  for (let ci = 0; ci < candTypes.length; ci++) {
                    const cv = builtinCtorValue(ctx, candTypes[ci], loc);
                    if (cv) {
                      const tagged = D.withProtoPath(cv, cTag);
                      outJ.push(keyIsPrimJ ? Object.freeze(Object.assign({}, tagged, { implicitProtoKey: 'constructor' })) : tagged);
                    }
                  }
                }
                if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
                    (!readPatJ || strPatternMatches(readPatJ, '__proto__')) &&
                    numericKeyCouldMatchProp(key, '__proto__')) {
                  const pCoerced = keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj);
                  const pTag = [pCoerced ? '__proto__:coerced' : '__proto__'];
                  for (let ci = 0; ci < candTypes.length; ci++) {
                    const pr = D.withProtoPath(D.objectRef(builtinProtoId(candTypes[ci]), candTypes[ci], loc), pTag);
                    outJ.push(keyIsPrimJ ? Object.freeze(Object.assign({}, pr, { implicitProtoKey: '__proto__' })) : pr);
                  }
                }
              }
              const collectProtoCellJ = (pid, enumOnly) => {
                const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                if (!pc) return;
                if (pc.fields) {
                  for (const pk in pc.fields) {
                    if (enumOnly && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                    if (readPatJ && !strPatternMatches(readPatJ, pk)) continue;
                    if (!numericKeyCouldMatchProp(key, pk)) continue;
                    if (pk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
                    if (pk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
                    if (pk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
                    const fv = pc.fields[pk];
                    if (fv && fv.kind !== D.V.BOTTOM) {
                      outJ.push(tagProtoPollutionRead(ctx, fv, pid, pk, loc));
                    }
                  }
                }
                const anyV = D.cellMeta(pc, 'any');
                if (anyV && anyV.kind !== D.V.BOTTOM) {
                  outJ.push(tagProtoPollutionRead(ctx, anyV, pid, '*', loc));
                }
                const cw = D.cellMeta(pc, 'computedWrite');
                if (cw && cw.kind !== D.V.BOTTOM) {
                  const cwKey = D.cellMeta(pc, 'computedWriteKey');
                  const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
                  if (!keyDisjointFromPattern(key, readPatJ, cwPat)) {
                    outJ.push(tagProtoPollutionRead(ctx, cw, pid, '*', loc));
                  }
                }
              };
              collectProtoCellJ('builtin:Object.prototype', keyIsForInRaw);
              for (let ci = 0; ci < candTypes.length; ci++) {
                if (candTypes[ci] !== 'Object') {
                  collectProtoCellJ(builtinProtoId(candTypes[ci]), keyIsForInRaw);
                }
              }
              const untrackedJ = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPatJ);
              if (untrackedJ && untrackedJ.kind !== D.V.BOTTOM) outJ.push(untrackedJ);
              return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, outJ));
            }
          }
          if (!(ctx && ctx.opaque.jsonOrProtoMutated) &&
              (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function') &&
              key && key.kind !== D.V.BOTTOM &&
              !D.disjunctVariants(key).some(kv => kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') &&
              protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
              (obj.typeName ? true : (
                protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
                protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
                protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)))) {
            fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { jsonOrProto: true }));
          }
        }
      }
      // ECMA-262 §20.1.2 / §23.1.2 / §20.2.2: closed standard built-in
      // constructors (`Object`, `Array`, `Function`, `String`, `Number`,
      // `Boolean`) have own static methods (`Function`), `name` (`string`),
      // `length` (`number`), `prototype` (`builtin:<Inst>.prototype`),
      // `Number` numeric constants, inherited `Function.prototype` /
      // `Object.prototype` members, and any user writes on `dom:global:<Name>`
      // or the prototype chain — never an untyped arbitrary object.
      const CLOSED_CTOR_META = {
        GlobalObjectCtor:   { name: 'Object',   inst: 'Object',   numConsts: false },
        GlobalArrayCtor:    { name: 'Array',    inst: 'Array',    numConsts: false },
        GlobalFunctionCtor: { name: 'Function', inst: 'Function', numConsts: false },
        GlobalStringCtor:   { name: 'String',   inst: 'String',   numConsts: false },
        GlobalNumber:       { name: 'Number',   inst: 'Number',   numConsts: true  },
        GlobalBoolean:      { name: 'Boolean',  inst: 'Boolean',  numConsts: false },
      };
      if (obj.typeName && hasOwn(CLOSED_CTOR_META, obj.typeName) && !elemType) {
        const cm = CLOSED_CTOR_META[obj.typeName];
        const gc = state.heap ? D.overlayGet(state.heap, 'dom:global:' + cm.name) : null;
        const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
        const opc = state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        const cellHasOpaqueAccess = (c) => !!(c && (
          D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
          (c.getters && Object.keys(c.getters).length > 0) ||
          (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
        ));
        if (!cellHasOpaqueAccess(gc) && !cellHasOpaqueAccess(fpc) && !cellHasOpaqueAccess(opc)) {
          const readPatC = strPatternOfKey(key);
          const keyCouldBeSym = indexKeyCouldBeSymbol(ctx, state, key);
          const ctorRecvRefTok = (instr && instr.object != null)
            ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
            : null;
          const ctorKeyVars = (key && key.kind !== D.V.BOTTOM) ? D.disjunctVariants(key) : [];
          const ctorHasDeleted = !!((gc && D.cellMeta(gc, 'hasDeletedProp')) ||
            (fpc && D.cellMeta(fpc, 'hasDeletedProp')) ||
            (opc && D.cellMeta(opc, 'hasDeletedProp')));
          const ctorIsOwnKey = !ctorHasDeleted && !(ctx && ctx.opaque.metaMutated) &&
            !!ctorRecvRefTok && ctorKeyVars.length > 0 &&
            ctorKeyVars.every((kv) => !!(kv && kv.ownKeyOf && kv.ownKeyOf.has(ctorRecvRefTok)));
          const ctorIsEnumKey = !ctorHasDeleted && !(ctx && ctx.opaque.metaMutated) &&
            !!ctorRecvRefTok && ctorKeyVars.length > 0 &&
            ctorKeyVars.every((kv) => !!(kv && kv.forInOf && kv.forInOf.has(ctorRecvRefTok)));
          const ctorCellHasDynOrFields = (c) => !!(c && (
            D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
            c.protoUnknown || (c.fields && Object.keys(c.fields).length > 0)
          ));
          const skipNonEnumBuiltins = ctorIsEnumKey &&
            !ctorCellHasDynOrFields(gc) && !ctorCellHasDynOrFields(fpc) && !ctorCellHasDynOrFields(opc);
          const out = [D.concrete(undefined, undefined, loc)];
          if (!skipNonEnumBuiltins) {
            out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
            if (cm.inst === 'Array' && keyCouldBeSym) {
              out.push(D.opaque(obj.assumptionIds || [], 'GlobalArrayCtor', loc));
            }
            if ((!readPatC || strPatternMatches(readPatC, 'name')) && numericKeyCouldMatchProp(key, 'name')) {
              out.push(D.concrete(cm.name, 'string', loc));
            }
            if (cm.numConsts) {
              out.push(D.opaque(obj.assumptionIds || [], 'Number', loc));
            } else if ((!readPatC || strPatternMatches(readPatC, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
              out.push(D.concrete(1, 'number', loc));
            }
          }
          const keyIsPrimCtor = !!(key && key.kind !== D.V.BOTTOM &&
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
          const keyMatchesOnlyCoercedCtor = (propName, guardFact) => {
            if (!key || key.kind === D.V.BOTTOM) return false;
            const strExcl = '!str:' + propName;
            const kvs = D.disjunctVariants(key);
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
          };
          // ECMA-262 §§20.1.2.15, 20.2.2, 23.1.2.5, 22.1.2, 21.1.2, 20.3.2:
          // `prototype` on standard built-in constructors is non-enumerable
          // and non-configurable, so enumerable key iteration (`Object.keys` /
          // `for..in` on the constructor) can never produce `'prototype'`.
          if (!ctorIsEnumKey && keyCouldBeSpecial(key, 'prototype', '!prototype') &&
              (!readPatC || strPatternMatches(readPatC, 'prototype'))) {
            const objCtorCoerced = !!(obj._protoPath && obj._protoPath.length > 0 &&
              obj._protoPath.every(p => typeof p === 'string' && p.endsWith(':coerced')));
            const propCoerced = objCtorCoerced || keyMatchesOnlyCoercedCtor('prototype', '!prototype');
            const protoPathTag = [propCoerced ? 'constructor.prototype:coerced' : 'constructor.prototype'];
            const protoRef = D.withProtoPath(D.objectRef(builtinProtoId(cm.inst), cm.inst, loc), protoPathTag);
            out.push(keyIsPrimCtor
              ? Object.freeze(Object.assign({}, protoRef, { implicitProtoKey: 'prototype' }))
              : protoRef);
          }
          const cellHasEnumProtoKey = (c) => !!(c && (
            c.protoUnknown || D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') ||
            (c.fields && hasOwn(c.fields, '__proto__') && !(c.nonEnum && c.nonEnum.has('__proto__')))
          ));
          const skipInheritedProtoCtor = ctorIsOwnKey ||
            (ctorIsEnumKey && !cellHasEnumProtoKey(gc) && !cellHasEnumProtoKey(fpc) && !cellHasEnumProtoKey(opc));
          if (!skipInheritedProtoCtor && keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
              (!readPatC || strPatternMatches(readPatC, '__proto__'))) {
            const protoCoerced = keyMatchesOnlyCoercedCtor('__proto__', '!__proto__');
            // Annex B `__proto__` getter = [[GetPrototypeOf]] of the constructor.
            const gcProtos = ctorGlobalProtoStart(gc, out, loc);
            for (let gpi = 0; gpi < gcProtos.length; gpi++) {
              const gp = gcProtos[gpi];
              if (gp === null) { out.push(D.concrete(null, 'null', loc)); continue; }
              if (typeof gp !== 'string') continue;
              const fnProtoRef = D.withProtoPath(D.objectRef(gp, protoRefTypeName(state, gp), loc), [protoCoerced ? '__proto__:coerced' : '__proto__']);
              out.push(keyIsPrimCtor
                ? Object.freeze(Object.assign({}, fnProtoRef, { implicitProtoKey: '__proto__' }))
                : fnProtoRef);
            }
          }
          const collectCellMatches = (c, protoIdForTag) => {
            if (!c) return;
            if (c.fields) {
              for (const pk in c.fields) {
                if (readPatC && !strPatternMatches(readPatC, pk)) continue;
                if (!numericKeyCouldMatchProp(key, pk)) continue;
                const fv = c.fields[pk];
                if (fv && fv.kind !== D.V.BOTTOM) {
                  out.push(protoIdForTag ? tagProtoPollutionRead(ctx, fv, protoIdForTag, pk, loc) : fv);
                }
              }
            }
            const anyV = D.cellMeta(c, 'any');
            if (anyV && anyV.kind !== D.V.BOTTOM) {
              out.push(protoIdForTag ? tagProtoPollutionRead(ctx, anyV, protoIdForTag, '*', loc) : anyV);
            }
            const cw = D.cellMeta(c, 'computedWrite');
            if (cw && cw.kind !== D.V.BOTTOM) {
              const cwKey = D.cellMeta(c, 'computedWriteKey');
              const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
              if (!keyDisjointFromPattern(key, readPatC, cwPat)) {
                out.push(protoIdForTag ? tagProtoPollutionRead(ctx, cw, protoIdForTag, '*', loc) : cw);
              }
            }
            if (keyCouldBeSym) {
              if (c.symbols) {
                for (const sk in c.symbols) {
                  const sv = c.symbols[sk];
                  if (sv && sv.kind !== D.V.BOTTOM) out.push(sv);
                }
              }
              const anySym = D.cellMeta(c, 'anySymbol');
              if (anySym && anySym.kind !== D.V.BOTTOM) out.push(anySym);
            }
          };
          collectCellMatches(gc, null);
          const ctorChain = ctorIsOwnKey
            ? { ids: [], unknown: false, unbounded: false, opaques: [] }
            : dynamicProtoChainIds(ctx, state, ctorGlobalProtoStart(gc, out, loc, ctx, state, keyCouldBeSym));
          const cDedup = ctx && ctx.step.idxProtoDedup && ctx.step.idxProtoDedup.heap === state.heap &&
            ctx.step.idxProtoDedup.key === key ? ctx.step.idxProtoDedup.seen : null;
          for (let ci = 0; ci < ctorChain.ids.length; ci++) {
            const cid = ctorChain.ids[ci];
            if (cDedup) {
              const dkS = 'C:S:' + cid;
              const dk = keyCouldBeSym ? dkS : ('C:N:' + cid);
              if (cDedup.has(dkS) || (!keyCouldBeSym && cDedup.has(dk))) continue;
              cDedup.add(dk);
            }
            const cc = D.overlayGet(state.heap, cid);
            if (cc && cc.getters && Object.keys(cc.getters).length > 0) out.push(D.opaque([], null, loc));
            collectCellMatches(cc, cid);
          }
          if (ctorChain.unknown) {
            if (ctorChain.unbounded || ctorChain.opaques.length === 0) out.push(D.opaque([], null, loc));
            for (let oi = 0; oi < ctorChain.opaques.length; oi++) {
              out.push(protoOpaqueReadValue(ctx, state, ctorChain.opaques[oi], loc, keyCouldBeSym));
            }
          }
          const untrackedCtor = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPatC);
          if (untrackedCtor && untrackedCtor.kind !== D.V.BOTTOM) out.push(untrackedCtor);
          return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, out));
        }
      }
      // ECMA-262 §10.3 / §20.2.4: built-in non-constructor methods (`O:Function:JP`
      // from prototype/static lookups such as `Object.keys`, `Object.prototype.toString`,
      // `Function.prototype.call`) have only own `length` (Number) and `name` (String),
      // `[[Prototype]] === Function.prototype`, plus any user writes recorded on
      // `Function.prototype`, `Object.prototype`, or `dom:__untracked_writes__['Function']`.
      if (obj.jsonOrProto && obj.typeName === 'Function' && !obj.domCell &&
          !(obj.typeNames && obj.typeNames.size > 1) &&
          !(ctx && ctx.opaque.metaMutated) && !elemType) {
        const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
        const opc = state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        const cellHasOpaqueAccessFn = (c) => !!(c && (
          D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
          (c.getters && Object.keys(c.getters).length > 0) ||
          (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
        ));
        if (!cellHasOpaqueAccessFn(fpc) && !cellHasOpaqueAccessFn(opc)) {
          const readPatF = strPatternOfKey(key);
          const keyCouldBeSymF = indexKeyCouldBeSymbol(ctx, state, key);
          const fnL = obj.labels;
          const outF = [
            D.concrete(undefined, undefined, loc, fnL),
            Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc, fnL), { jsonOrProto: true })),
          ];
          if ((!readPatF || strPatternMatches(readPatF, 'name')) && numericKeyCouldMatchProp(key, 'name')) {
            outF.push(D.opaque(obj.assumptionIds || [], 'String', loc, fnL));
          }
          if ((!readPatF || strPatternMatches(readPatF, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
            outF.push(D.interval(0, Infinity, loc, fnL, true));
          }
          const keyIsPrimFn = !!(key && key.kind !== D.V.BOTTOM &&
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
          if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
              (!readPatF || strPatternMatches(readPatF, 'constructor')) &&
              numericKeyCouldMatchProp(key, 'constructor')) {
            const cRef = D.withProtoPath(D.opaque(obj.assumptionIds || [], 'GlobalFunctionCtor', loc, fnL), ['constructor']);
            outF.push(keyIsPrimFn ? Object.freeze(Object.assign({}, cRef, { implicitProtoKey: 'constructor' })) : cRef);
          }
          if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
              (!readPatF || strPatternMatches(readPatF, '__proto__')) &&
              numericKeyCouldMatchProp(key, '__proto__')) {
            const pRef = D.withProtoPath(D.objectRef('builtin:Function.prototype', 'Function', loc, fnL), ['__proto__']);
            outF.push(keyIsPrimFn ? Object.freeze(Object.assign({}, pRef, { implicitProtoKey: '__proto__' })) : pRef);
          }
          const collectFnProtoCell = (c, protoIdForTag) => {
            if (!c) return;
            if (c.fields) {
              for (const pk in c.fields) {
                if (readPatF && !strPatternMatches(readPatF, pk)) continue;
                if (!numericKeyCouldMatchProp(key, pk)) continue;
                const fv = c.fields[pk];
                if (fv && fv.kind !== D.V.BOTTOM) {
                  outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, fv, protoIdForTag, pk, loc) : fv);
                }
              }
            }
            const anyV = D.cellMeta(c, 'any');
            if (anyV && anyV.kind !== D.V.BOTTOM) {
              outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, anyV, protoIdForTag, '*', loc) : anyV);
            }
            const cw = D.cellMeta(c, 'computedWrite');
            if (cw && cw.kind !== D.V.BOTTOM) {
              const cwKey = D.cellMeta(c, 'computedWriteKey');
              const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
              if (!keyDisjointFromPattern(key, readPatF, cwPat)) {
                outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, cw, protoIdForTag, '*', loc) : cw);
              }
            }
            if (keyCouldBeSymF) {
              if (c.symbols) {
                for (const sk in c.symbols) {
                  const sv = c.symbols[sk];
                  if (sv && sv.kind !== D.V.BOTTOM) outF.push(sv);
                }
              }
              const anySym = D.cellMeta(c, 'anySymbol');
              if (anySym && anySym.kind !== D.V.BOTTOM) outF.push(anySym);
            }
          };
          const fnChain = dynamicProtoChainIds(ctx, state, ['builtin:Function.prototype']);
          for (let ci = 0; ci < fnChain.ids.length; ci++) {
            const cid = fnChain.ids[ci];
            const cc = D.overlayGet(state.heap, cid);
            if (cc && cc.getters && Object.keys(cc.getters).length > 0) outF.push(D.opaque([], null, loc));
            collectFnProtoCell(cc, cid);
          }
          if (fnChain.unknown) {
            if (fnChain.unbounded || fnChain.opaques.length === 0) outF.push(D.opaque([], null, loc));
            for (let oi = 0; oi < fnChain.opaques.length; oi++) {
              outF.push(protoOpaqueReadValue(ctx, state, fnChain.opaques[oi], loc, keyCouldBeSymF));
            }
          }
          const untrackedFn = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Function', key, readPatF);
          if (untrackedFn && untrackedFn.kind !== D.V.BOTTOM) outF.push(untrackedFn);
          return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, outF));
        }
      }
      // Fallback for GlobalObjectCtor when a prototype/global has accessors or `any`.
      // Never tag with `implicitProtoKey: 'prototype'` here: a user-defined getter
      // on `Object` / `Function.prototype` / `Object.prototype` may return
      // `Object.prototype` for non-`'prototype'` keys as well.
      if (obj.typeName === 'GlobalObjectCtor' && keyCouldBeSpecial(key, 'prototype', '!prototype')) {
        const protoPathTag = ['constructor.prototype'];
        const protoRef = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), protoPathTag);
        fallbackVal = D.join(fallbackVal, protoRef, ctx.typeDB);
      }
      // ECMA-262 §10.1.8.1: invoke matching user-defined own getters on
      // built-in constructor global cells (`dom:global:Object`, etc.) so
      // stateful getters returning `Object.prototype` or mutating closures are
      // soundly observed even when `key` excludes `'prototype'`.
      if (obj.typeName && hasOwn(CLOSED_CTOR_META, obj.typeName) && !elemType && state.heap) {
        const gcFallback = D.overlayGet(state.heap, 'dom:global:' + CLOSED_CTOR_META[obj.typeName].name);
        if (gcFallback && gcFallback.getters) {
          const readPatG = strPatternOfKey(key);
          let gAccState = state;
          let ranGetter = false;
          for (const gk in gcFallback.getters) {
            if (!hasOwn(gcFallback.getters, gk)) continue;
            if (readPatG && !strPatternMatches(readPatG, gk)) continue;
            if (!numericKeyCouldMatchProp(key, gk)) continue;
            if (!cwKeyCouldMatchProp(key, gk)) continue;
            const gVal = gcFallback.getters[gk];
            if (!gVal || gVal.kind === D.V.BOTTOM) continue;
            const gVars = D.disjunctVariants(gVal);
            for (let gi = 0; gi < gVars.length; gi++) {
              const gv = gVars[gi];
              if (!gv || (gv.kind !== D.V.CLOSURE && !gv.boundCall)) continue;
              const r = await invokeAccessor(ctx, state, gv, obj, [], loc);
              ranGetter = true;
              if (r && r.state) gAccState = D.joinStates(gAccState, r.state, ctx.typeDB);
              if (r && r.value && r.value.kind !== D.V.BOTTOM) {
                fallbackVal = D.join(fallbackVal, r.value, ctx.typeDB);
              }
            }
          }
          if (ranGetter) state = gAccState;
        }
      }
      const readPat = strPatternOfKey(key);
      const isWebIdlDisjointDomKey = (() => {
        if (!readPat || (!readPat.prefix && !readPat.suffix)) return false;
        if (elemType || (obj.labels && obj.labels.size > 0)) return false;
        if (!ctx || ctx.closedWorld === false) return false;
        const domIdx = ctx.htmlDomIndex;
        if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts) return false;
        const db = ctx.typeDB;
        if (!db || !obj.typeName) return false;
        const isDomNodeOrDoc = obj.typeName === 'Node' || obj.typeName === 'Element' ||
          obj.typeName === 'HTMLElement' || obj.typeName === 'Document' ||
          D.typeChainIncludes(db, obj.typeName, 'Node') ||
          D.typeChainIncludes(db, obj.typeName, 'Document');
        if (!isDomNodeOrDoc) return false;
        if (obj.typeName === 'DOMStringMap' || obj.typeName === 'CSSStyleDeclaration' ||
            obj.typeName === 'DOMTokenList' || obj.typeName === 'NamedNodeMap') return false;
        if (builtinProtoHasUnknown(state, obj.typeName) || builtinProtoHasUnknown(state, 'Object')) return false;
        const dirty = state && state.heap ? D.overlayGet(state.heap, 'dom:__attrsDirty') : null;
        if (dirty && dirty.fields && dirty.fields['*']) return false;
        // Reject patterns that could match event handlers, ARIA, or vendor-prefixed properties.
        const pfx = readPat.prefix || '';
        const wildPrefixes = ['on', 'aria', 'webkit', 'moz', 'ms', 'o'];
        for (let wi = 0; wi < wildPrefixes.length; wi++) {
          const wp = wildPrefixes[wi];
          if (pfx.length === 0 || wp.startsWith(pfx) || pfx.startsWith(wp)) return false;
        }
        // Cache the union of all WebIDL property/method names declared on Node/Document subtypes.
        let nodeNames = ctx.caches && ctx.caches.nodeWebIdlNames;
        if (!nodeNames && db.types) {
          nodeNames = new Set();
          for (const tn in db.types) {
            if (tn === 'Node' || tn === 'Document' ||
                D.typeChainIncludes(db, tn, 'Node') || D.typeChainIncludes(db, tn, 'Document')) {
              const td = db.types[tn];
              if (td && td.props) for (const p in td.props) nodeNames.add(p);
              if (td && td.methods) for (const m in td.methods) nodeNames.add(m);
            }
          }
          for (const op of D.OBJECT_PROTO_KEYS) nodeNames.add(op);
          if (ctx.caches) ctx.caches.nodeWebIdlNames = nodeNames;
        }
        if (nodeNames) {
          for (const wn of nodeNames) {
            if (strPatternMatches(readPat, wn)) return false;
          }
        }
        if (domIdx.byId) {
          for (const sid of domIdx.byId.keys()) {
            if (strPatternMatches(readPat, sid)) return false;
          }
        }
        if (domIdx.byName) {
          for (const sname of domIdx.byName.keys()) {
            if (strPatternMatches(readPat, sname)) return false;
          }
        }
        return true;
      })();
      const isFreshKey = !!((key && key.freshExpando && !elemType && !(obj.labels && obj.labels.size > 0)) || isWebIdlDisjointDomKey);
      const isUnattachedDetachedDom = (() => {
        if (!obj.domCell || typeof obj.domCell !== 'string') return false;
        if (obj.domCell.startsWith('cel:')) {
          const tc = state && state.heap ? D.overlayGet(state.heap, obj.domCell) : null;
          return !(tc && tc.meta && (tc.meta.attachedToDoc || tc.meta.hasForeignChild));
        }
        if (obj.domCell.startsWith('celchild:')) {
          const selfC = state && state.heap ? D.overlayGet(state.heap, obj.domCell) : null;
          if (selfC && selfC.meta && selfC.meta.attachedToDoc) return false;
          if (obj.domCell.startsWith('celchild:cel:')) {
            const rootC = state && state.heap ? D.overlayGet(state.heap, obj.domCell.slice('celchild:'.length)) : null;
            if (rootC && rootC.meta && (rootC.meta.attachedToDoc || rootC.meta.hasForeignChild)) return false;
          }
          return true;
        }
        return false;
      })();
      const untrackedVal = (!elemType && !isUnattachedDetachedDom)
        ? readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPat)
        : null;
      if (obj.domCell && !elemType) {
        const dcell = D.overlayGet(state.heap, obj.domCell);
        if (dcell && key && key.singletonKeyId &&
            !ctx.alloc.multiSingletonKeyIds.has(key.singletonKeyId)) {
          const skVal = D.cellMeta(dcell, 'sk:' + key.singletonKeyId);
          if (skVal && skVal.kind !== D.V.BOTTOM) {
            return D.setReg(state, instr.dest, untrackedVal ? D.join(skVal, untrackedVal, ctx.typeDB) : skVal);
          }
        }
        const metaComputed = dcell ? D.cellMeta(dcell, 'computedWrite') : null;
        let matchedWrite = untrackedVal;
        if (metaComputed && metaComputed.kind !== D.V.BOTTOM) {
          const cwKey = D.cellMeta(dcell, 'computedWriteKey');
          const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
          if (!keyDisjointFromPattern(key, readPat, cwPat)) {
            matchedWrite = matchedWrite ? D.join(matchedWrite, metaComputed, ctx.typeDB) : metaComputed;
          }
        }
        if (isFreshKey) {
          if (dcell && dcell.fields) {
            for (const fk in dcell.fields) {
              if (readPat && !strPatternMatches(readPat, fk)) continue;
              const fv = dcell.fields[fk];
              if (fv && fv.kind !== D.V.BOTTOM) {
                matchedWrite = matchedWrite ? D.join(matchedWrite, fv) : fv;
              }
            }
          }
          const outV = matchedWrite
            ? D.join(matchedWrite, D.concrete(undefined, undefined, loc))
            : D.concrete(undefined, undefined, loc);
          return D.setReg(state, instr.dest, outV);
        }
        if (matchedWrite) {
          return D.setReg(state, instr.dest, D.join(matchedWrite, fallbackVal));
        }
      }
      if (isFreshKey) {
        const outV = untrackedVal
          ? D.join(untrackedVal, D.concrete(undefined, undefined, loc))
          : D.concrete(undefined, undefined, loc);
        return D.setReg(state, instr.dest, outV);
      }
      if (untrackedVal) {
        return D.setReg(state, instr.dest, D.join(untrackedVal, fallbackVal));
      }
      return D.setReg(state, instr.dest, fallbackVal);
    }

    // ECMA-262 §10.2 / §10.1.8: dynamic index lookup on a function object
    // (`fn[k]`) reads matching own properties on `fnCell` (plus `prototype` /
    // `name` / `length`) and walks its `[[Prototype]]` chain (custom or
    // default %Function.prototype% -> %Object.prototype%).
    if (obj && (obj.kind === D.V.CLOSURE || obj.boundCall) && obj.fnCell) {
      const fnCell = D.overlayGet(state.heap, obj.fnCell);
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
          const fCwPat = fCwKey ? strPatternOfKey(fCwKey) : null;
          if (!keyDisjointFromPattern(key, readPatFn, fCwPat)) outFn.push(fCw);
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

  function primIndexLookup(ctx, state, obj, primType, key, loc, allowBulk) {
    const knownProps = KNOWN_PRIM_PROTO_PROPS[primType];
    if (!knownProps) return null;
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
      if (canMatchProp('length', null)) {
        out.push(obj.kind === D.V.CONCRETE && typeof obj.value === 'string'
          ? D.concrete(obj.value.length, 'number', loc)
          : D.interval(0, Infinity, loc, undefined, true));
      }
    }
    if (canMatchProp('__proto__', '!__proto__')) {
      const primProtoTag = [keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj) ? '__proto__:coerced' : '__proto__'];
      out.push(D.withProtoPath(D.objectRef('builtin:' + primType + '.prototype', primType, loc), primProtoTag));
    }
    if (canMatchProp('constructor', '!constructor')) {
      const ctorVal = builtinCtorValue(ctx, primType, loc);
      if (ctorVal) {
        const primCtorTag = [keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj) ? 'constructor:coerced' : 'constructor'];
        out.push(D.withProtoPath(ctorVal, primCtorTag));
      }
    }
    if (primType === 'Symbol' && canMatchProp('description', null)) {
      out.push(D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels));
    }
    if (!numOnly) {
      let anyMethod = false;
      for (const p of knownProps) {
        if (p === '__proto__' || p === 'constructor' || p === 'description' || (primType === 'String' && p === 'length')) continue;
        if (!readPat || strPatternMatches(readPat, p)) { anyMethod = true; break; }
      }
      if (anyMethod) out.push(D.boundMethod('Function', null, loc));
    }
    if (state.heap) {
      // ECMA-262 §10.1.8.1: inherited members come from the *current*
      // [[Prototype]] chain of the intrinsic (see dynamicProtoChainIds).
      pushProtoChainIndexMatches(ctx, state, ['builtin:' + primType + '.prototype'], key, readPat, out, loc);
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
