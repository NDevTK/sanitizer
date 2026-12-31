// transfer/props/set-index.js — computed index assignment (`obj[key] = v`),
// dynamic opaque write summaries, and dynamic `__proto__` setter handling.
//
// Sibling module of `transfer/props/set-prop.js` (mirroring `get-prop.js` / `get-index.js`).
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { OP } = require('../../ir.js');
const { REASONS } = require('../../assumptions.js');
const TDB = require('../../typedb.js');
const { profilerRecordPrecisionEvent, profilerRecordComputedWrite } = require('../../pipeline/context.js');
const {
  PRIMITIVE_OPAQUE_TYPES,
  boundMethodCellKey,
  buildComputedWriteMetaPatch,
  builtinProtoHasWriteOpaqueMeta,
  cwKeyCouldMatchProp,
  exactStrKey,
  isEventHandlerIdlAttr,
  strPatternMatches,
  strPatternOfKey,
} = require('./helpers.js');
const {
  noteOpaquePropWrite,
  valueCanIntroduceCustomProto,
  valueMayBeCallable,
} = require('./json-closure.js');
const { recordProtoPollutionWrite } = require('./proto-provenance.js');

function createSetIndex(deps, hooks) {
  const {
    classProtoParentId, coerceObjectToPrimitive, coerceTypedArrayWriteVal, dbType,
    domSubtreeClearChild, extractStringCandidates, getFunctionById, hasOwn, instrLoc,
    intrinsicDefaultParentId, invalidateAllCelDomSubtreeHtml, invalidateAttachedCelDomSubtreeHtml, invokeCalleeValue,
    isDomMutationType, isDomStateHolder, isTrackedDomSubtreeCell, markDefiniteThrow, markDomAttrsDirty,
    markEscapedArgsValue, markMayThrow, maybeEmitDynamicDomWriteSink,
    receiverNullishThrowKind, replaceHeapCell, resolveProxyChain, unwrapPromiseValue,
    writeHeapCell, writeHeapField, writeHeapMeta,
  } = deps;
  const {
    closureDefaultProtoId, indexKeyCouldBeSymbol, isIntrinsicGetterOnlyProp,
    isKeyInBoundsForDenseArray, keyCouldBeSpecial, maybeStampDenseOnLengthWrite,
    propCouldMutateDomAttrs, recordOpaqueWriteSummary, resolveDynRef,
    resolveOwnKeyRefToken, toProxyTrapKey, writePropCore,
  } = hooks;

  // Record a dynamic-key write onto an `OPAQUE` (DOM/host) target so expando
  // singleton keys (`sk:*`), `computedWrite` / `computedWriteKey`, and untracked
  // alias tracking stay sound across `o[k] = v`, `Object.defineProperty`,
  // `Reflect.set`, and `Object.assign`.
  function recordDynamicOpaqueWrite(ctx, state, variant, key, val, loc, isSingleDomTarget, defineOwnOnly, isCtorSelfCopy) {
    if (!variant || (variant.kind !== D.V.OPAQUE && variant.kind !== D.V.BOUND_METHOD) || !val || val.kind === D.V.BOTTOM) return state;
    if (variant.kind === D.V.BOUND_METHOD) {
      if (ctx) {
        if (!ctx.tamper.builtinProtoTouched && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, variant, key, 'bound-method-write');
        }
        ctx.tamper.builtinProtoTouched = true;
      }
      const bKey = boundMethodCellKey(variant);
      let cur = state;
      const dcell = D.overlayGet(cur.heap, bKey);
      const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
      const cwMetaPatch = buildComputedWriteMetaPatch(dcell, val, keyMetaVal, loc, ctx ? ctx.typeDB : null, ctx, valueMayBeCallable(cur, val));
      if (ctx && ctx.profiler) {
        profilerRecordComputedWrite(ctx.profiler, 'computedWrite', bKey, cwMetaPatch.computedWriteKey, cwMetaPatch.computedWrite, loc);
      }
      const baseCell = dcell || Object.freeze({ kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Function', origin: loc });
      cur = replaceHeapCell(cur, bKey, D.cellPatchMaps(baseCell, { meta: cwMetaPatch }), false);
      cur = recordOpaqueWriteSummary(ctx, cur, 'dom:__untracked_writes__', 'Function', key, val, loc);
      return cur;
    }
    let globalBuiltinCell = null;
    if (ctx && variant.typeName && variant.typeName.startsWith('Global')) {
      if (!ctx.tamper.builtinProtoTouched && ctx.profiler) {
        profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, variant, key, 'global-ctor-write');
      }
      ctx.tamper.builtinProtoTouched = true;
      const tdG = dbType(ctx.typeDB, variant.typeName);
      if (tdG && typeof tdG.builtinName === 'string') {
        globalBuiltinCell = 'dom:global:' + tdG.builtinName;
      }
    }
    if (ctx && !variant.domCell &&
        (variant.jsonDecoded || variant.jsonOrProto || !variant.typeName ||
         variant.typeName === 'Object' || variant.typeName === 'Array' || variant.typeName === 'Function')) {
      const mayBeArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Array');
      const isCanonArrIdxKey = (kVal) => {
        if (!kVal || kVal.kind === D.V.BOTTOM) return false;
        return D.disjunctVariants(kVal).every((kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return true;
          if (kv.kind === D.V.CONCRETE) {
            const s = typeof kv.value === 'number' ? String(kv.value) : (typeof kv.value === 'string' ? kv.value : null);
            return !!(s && /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            return kv.values.every((x) => {
              const s = typeof x === 'number' ? String(x) : (typeof x === 'string' ? x : null);
              return !!(s && /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
            });
          }
          if (kv.kind === D.V.INTERVAL) {
            return !!(kv.isInt && typeof kv.lo === 'number' && kv.lo >= 0 &&
              typeof kv.hi === 'number' && kv.hi <= 4294967294);
          }
          return false;
        });
      };
      const arrProtoChanged = !defineOwnOnly && mayBeArrTarget &&
        (!key || keyCouldBeSpecial(key, '__proto__', '!__proto__')) &&
        !D.disjunctVariants(val).every(vv =>
          !vv || vv.kind === D.V.BOTTOM ||
          (vv.kind === D.V.CONCRETE && (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) ||
          (vv.kind === D.V.OBJECT && vv.objId === 'builtin:Array.prototype'));
      const isSymDynWrite = !!(key && D.disjunctVariants(key).some(kv =>
        kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' &&
           !(kv.symbolName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined)))));
      const isToStringTagDynWrite = !!(key && D.disjunctVariants(key).some(kv =>
        kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' &&
           (!kv.symbolName || kv.symbolName === 'any' || kv.symbolName === 'toStringTag') &&
           !(kv.symbolName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined)))));
      const isProtoDynWrite = !defineOwnOnly && (!key || keyCouldBeSpecial(key, '__proto__', '!__proto__'));
      const protoCustomDynWrite = isProtoDynWrite && valueCanIntroduceCustomProto(state, val);
      const protoCustomTagDynWrite = isProtoDynWrite && valueCanIntroduceCustomProto(state, val, null, true);
      if (protoCustomDynWrite || isSymDynWrite) {
        if (!ctx.opaque.metaMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, variant, key, 'dyn-write');
        }
        ctx.opaque.metaMutated = true;
      }
      if (isToStringTagDynWrite || protoCustomTagDynWrite) {
        if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, variant, key, 'dyn-write');
        }
        ctx.opaque.toStringTagMutated = true;
      }
      if (mayBeArrTarget && (arrProtoChanged || !isCanonArrIdxKey(key))) {
        if (!ctx.opaque.arrayNonIdxMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueArrayNonIdxMutated', loc, variant, key, 'dyn-write');
        }
        ctx.opaque.arrayNonIdxMutated = true;
      }
      const mayBeSparseArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array');
      if (mayBeSparseArrTarget) {
        const keyCouldBeLenOrIdx = !key || D.disjunctVariants(key).some((kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return false;
          if (kv.kind === D.V.CONCRETE) {
            if (typeof kv.value === 'symbol') return false;
            if (kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function')) return true;
            const s = String(kv.value);
            return s === 'length' || (/^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            return kv.values.some((x) => {
              if (typeof x === 'symbol') return false;
              if (x !== null && (typeof x === 'object' || typeof x === 'function')) return true;
              const s = String(x);
              return s === 'length' || (/^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
            });
          }
          if (kv.kind === D.V.INTERVAL) {
            return !(Number.isFinite(kv.hi) && kv.hi < 0) && !(Number.isFinite(kv.lo) && kv.lo >= 4294967295);
          }
          if (kv.kind === D.V.OPAQUE && (kv.typeName === 'Boolean' || kv.typeName === 'Symbol')) return false;
          return true;
        });
        if (keyCouldBeLenOrIdx) ctx.opaque.arraySparseMutated = true;
      }
      noteOpaquePropWrite(ctx, state, val, loc, variant, key);
    }
    let cur = state;
    const writeDomCell = variant.domCell || globalBuiltinCell;
    if (writeDomCell) {
      const writeSkId = (key && key.singletonKeyId &&
        !(ctx && ctx.alloc && ctx.alloc.multiSingletonKeyIds.has(key.singletonKeyId)))
        ? key.singletonKeyId : null;
      const dcell = D.overlayGet(cur.heap, writeDomCell);
      let effectiveCwVal = val;
      let skipDomCw = false;
      let extraCtorFields = null;
      let extraCtorMa = null;
      if (isCtorSelfCopy && globalBuiltinCell && writeDomCell === globalBuiltinCell &&
          !defineOwnOnly && !(ctx && ctx.opaque.metaMutated)) {
        const dcellClean = !dcell || (!dcell.getters && !dcell.setters && !D.cellMeta(dcell, 'hasAccessor') &&
          !dcell.protoUnknown && D.cellProtos(dcell).length === 0);
        const fpCell = D.overlayGet(cur.heap, 'builtin:Function.prototype');
        const opCell = D.overlayGet(cur.heap, 'builtin:Object.prototype');
        const protoClean = (pc, allowObjProto) => !pc || (
          !pc.getters && !pc.setters && !D.cellMeta(pc, 'hasAccessor') &&
          !D.cellMeta(pc, 'any') && !D.cellMeta(pc, 'widened') && !D.cellMeta(pc, 'opaqueSource') &&
          !pc.protoUnknown &&
          D.cellProtos(pc).every(p => p === null || (allowObjProto && p === 'builtin:Object.prototype'))
        );
        if (dcellClean && protoClean(fpCell, true) && protoClean(opCell, false)) {
          // ECMA-262 §10.1.8 / §10.1.9: `Ctor[k] = Ctor[k]` on a built-in
          // constructor whose `[[Prototype]]` chain is `Function.prototype ->
          // Object.prototype -> null` leaves own properties unchanged and for
          // any non-own key `k` outside concrete prototype properties can only
          // write values inherited from `Function.prototype` / `Object.prototype`
          // `computedWrite` (or `undefined`), never `Ctor`'s own properties
          // (such as `Object.prototype` or `Function`).
          const selfMayBeUndef = D.disjunctVariants(val).some(vv => {
            if (!vv || vv.kind === D.V.TOP) return true;
            if (vv.kind === D.V.CONCRETE) return vv.value === undefined;
            if (vv.kind === D.V.ONE_OF) return Array.isArray(vv.values) && vv.values.indexOf(undefined) !== -1;
            if (vv.kind === D.V.OPAQUE) {
              if (vv.typeNames && vv.typeNames.size > 0) return vv.typeNames.has('Undefined');
              return !vv.typeName || vv.typeName === 'Undefined';
            }
            return false;
          });
          let inhCw = selfMayBeUndef ? D.concrete(undefined, undefined, loc) : null;
          const fpCw = fpCell ? D.cellMeta(fpCell, 'computedWrite') : null;
          if (fpCw && fpCw.kind !== D.V.BOTTOM) inhCw = inhCw ? D.join(inhCw, fpCw, ctx ? ctx.typeDB : null) : fpCw;
          const opCw = opCell ? D.cellMeta(opCell, 'computedWrite') : null;
          if (opCw && opCw.kind !== D.V.BOTTOM) inhCw = inhCw ? D.join(inhCw, opCw, ctx ? ctx.typeDB : null) : opCw;
          const protoCells = [fpCell, opCell];
          for (let pci = 0; pci < protoCells.length; pci++) {
            const pc = protoCells[pci];
            if (!pc || !pc.fields) continue;
            for (const fk in pc.fields) {
              if (!cwKeyCouldMatchProp(key, fk)) continue;
              if (dcell && dcell.fields && hasOwn(dcell.fields, fk)) continue;
              const pv = pc.fields[fk];
              if (!pv || pv.kind === D.V.BOTTOM) continue;
              if (!extraCtorFields) extraCtorFields = Object.create(null);
              extraCtorFields[fk] = extraCtorFields[fk] ? D.join(extraCtorFields[fk], pv, ctx ? ctx.typeDB : null) : pv;
              if (!extraCtorMa) extraCtorMa = new Set(dcell && dcell.maybeAbsentFields ? dcell.maybeAbsentFields : null);
              extraCtorMa.add(fk);
            }
          }
          if (inhCw) effectiveCwVal = inhCw;
          else skipDomCw = true;
        }
      }
      if (!skipDomCw || extraCtorFields) {
        const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
        const cwMetaPatch = !skipDomCw
          ? buildComputedWriteMetaPatch(dcell, effectiveCwVal, keyMetaVal, loc, ctx ? ctx.typeDB : null, ctx, valueMayBeCallable(cur, effectiveCwVal))
          : null;
        if (cwMetaPatch && ctx && ctx.profiler) {
          profilerRecordComputedWrite(ctx.profiler, 'computedWrite', writeDomCell, cwMetaPatch.computedWriteKey, cwMetaPatch.computedWrite, loc);
        }
        if (cwMetaPatch && writeSkId && isSingleDomTarget) {
          cwMetaPatch['sk:' + writeSkId] = effectiveCwVal;
        }
        const baseDomCell = dcell || Object.freeze({ kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: variant.typeName || 'Object', isDomCell: true, origin: loc });
        const patchMap = {};
        if (cwMetaPatch) patchMap.meta = cwMetaPatch;
        if (extraCtorFields) patchMap.fields = extraCtorFields;
        const extraPatch = extraCtorMa ? { maybeAbsentFields: D.freezeSet(extraCtorMa) } : undefined;
        cur = replaceHeapCell(cur, writeDomCell, D.cellPatchMaps(baseDomCell, patchMap, extraPatch), false);
      }
      if (isTrackedDomSubtreeCell(writeDomCell) &&
          (cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML'))) {
        cur = domSubtreeClearChild(cur, writeDomCell, loc, ctx);
      } else if (typeof writeDomCell === 'string' && writeDomCell.startsWith('celchild:') &&
          (cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML'))) {
        if (writeDomCell.startsWith('celchild:cel:')) {
          cur = domSubtreeClearChild(cur, writeDomCell.slice('celchild:'.length), loc, ctx);
        } else if (writeDomCell !== 'celchild:clone' &&
            !(writeDomCell.startsWith('celchild:celdoc:') &&
              !writeDomCell.startsWith('celchild:celdoc:parsed-html:'))) {
          cur = invalidateAllCelDomSubtreeHtml(cur, ctx, loc);
        }
      } else if (cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML')) {
        const writeDh = D.domHtmlFromValue(val);
        if (!writeDh || writeDh.tags.size > 0) {
          cur = invalidateAttachedCelDomSubtreeHtml(cur, loc, ctx);
        }
      }
      if ((writeDomCell === 'dom:global:document' ||
           (variant.typeName && D.typeChainIncludes(ctx.typeDB, variant.typeName, 'Document'))) &&
          cwKeyCouldMatchProp(key, 'body')) {
        cur = writeHeapField(cur, 'dom:__attrsDirty', 'docRootReplaced', D.concrete(true, 'boolean', loc));
        cur = invalidateAllCelDomSubtreeHtml(cur, ctx, loc);
      }
      if ((isDomStateHolder(ctx, variant) || variant.typeName === 'CSSStyleDeclaration' ||
          variant.typeName === 'DOMTokenList' || variant.typeName === 'NamedNodeMap' ||
          variant.typeName === 'Attr') && propCouldMutateDomAttrs(ctx.typeDB, variant, key, true)) {
        const isSubface = variant.typeName === 'CSSStyleDeclaration' ||
          variant.typeName === 'DOMTokenList' || variant.typeName === 'DOMStringMap';
        const mayHitHtmlOrId = !isSubface && (cwKeyCouldMatchProp(key, 'id') ||
          cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML'));
        cur = markDomAttrsDirty(cur, variant, mayHitHtmlOrId ? 'id' : null, false, val, ctx);
      }
    } else if (ctx) {
      if ((!variant.typeName || D.typeChainIncludes(ctx.typeDB, variant.typeName, 'Node')) &&
          (cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML'))) {
        const writeDh = D.domHtmlFromValue(val);
        if (!writeDh || writeDh.tags.size > 0) {
          cur = invalidateAllCelDomSubtreeHtml(cur, ctx, loc);
        }
      }
      if ((!variant.typeName || D.typeChainIncludes(ctx.typeDB, variant.typeName, 'Document')) &&
          cwKeyCouldMatchProp(key, 'body')) {
        cur = writeHeapField(cur, 'dom:__attrsDirty', 'docRootReplaced', D.concrete(true, 'boolean', loc));
        cur = invalidateAllCelDomSubtreeHtml(cur, ctx, loc);
      }
      if ((isDomStateHolder(ctx, variant) || variant.typeName === 'CSSStyleDeclaration' ||
          variant.typeName === 'DOMTokenList' || variant.typeName === 'NamedNodeMap' ||
          variant.typeName === 'Attr') && propCouldMutateDomAttrs(ctx.typeDB, variant, key, true)) {
        cur = markDomAttrsDirty(cur, variant, null, false, val, ctx);
      }
      cur = recordOpaqueWriteSummary(ctx, cur, 'dom:__untracked_writes__', variant.typeName || '*', key, val, loc);
    }
    return cur;
  }

  // ECMA-262 §B.2.2.1.2 / §10.1.2: a dynamic write `o[k] = v` that may hit
  // `k === "__proto__"` on an ordinary object inheriting the Annex B
  // `Object.prototype.__proto__` setter (no own `__proto__`, not null-proto,
  // not %Object.prototype% itself — an immutable-prototype exotic object) may
  // replace `o.[[Prototype]]` with any object/null variant of `v`; opaque or
  // function variants make it unknown (`protoOpaque` bounds it when known).
  // Primitives are ignored by the setter. The update is weak (the key may
  // differ), so the spec-default [[Prototype]] is kept alongside.
  function applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc, cellIdOverride) {
    const targetId = cellIdOverride || variant.objId;
    if (targetId === 'builtin:Object.prototype' || cell.nullProto ||
        (cell.fields && hasOwn(cell.fields, '__proto__')) ||
        !keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
      return cur;
    }
    const addedProtos = [];
    let addUnknown = false;
    let addOpaque = null;
    let addMayHaveAccessors = false;
    let hasSelfCycle = false;
    for (const pv of D.disjunctVariants(unwrapPromiseValue(val))) {
      if (!pv) continue;
      if (pv.kind === D.V.CONCRETE && pv.value === null) {
        addedProtos.push(null);
      } else if (pv.kind === D.V.OBJECT && pv.objId) {
        if (pv.objId === targetId) {
          hasSelfCycle = true;
          if (cell) D.noteAuxMetaRead(cur.heap, targetId, D.AUX_META_IS_SUMMARY);
          if (cell && cell.isSummary) addedProtos.push(pv.objId);
        } else {
          addedProtos.push(pv.objId);
        }
      } else if (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE || pv.kind === D.V.CLOSURE || pv.kind === D.V.BOUND_METHOD) {
        if (pv.kind === D.V.OPAQUE && (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) &&
            [...D.allTypeNames(pv)].every(tn => PRIMITIVE_OPAQUE_TYPES.has(tn))) continue;
        addUnknown = true;
        if (pv.kind !== D.V.TOP) addOpaque = addOpaque ? D.join(addOpaque, pv, ctx.typeDB) : pv;
        if (!(pv.kind === D.V.OPAQUE && (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
          addMayHaveAccessors = true;
        }
      }
    }
    if (hasSelfCycle) cur = markMayThrow(cur);
    if (addedProtos.length === 0 && !addUnknown) return cur;
    const curCell = D.overlayGet(cur.heap, targetId);
    if (!curCell || curCell.frozen || curCell.nonExtensible || curCell.kind === 'Proxy') return cur;
    const protoSet = new Set(D.cellProtos(curCell));
    const hadExplicit = protoSet.size > 0 || !!curCell.protoUnknown;
    if (!hadExplicit) {
      let dp = cellIdOverride ? closureDefaultProtoId(ctx, variant) : intrinsicDefaultParentId(ctx.typeDB, targetId);
      if (dp === undefined) dp = classProtoParentId(cur, targetId);
      if (dp === undefined) {
        dp = (curCell.kind === 'Array' || variant.typeName === 'Array') ? 'builtin:Array.prototype' : 'builtin:Object.prototype';
      }
      protoSet.add(dp);
    }
    const sizeBefore = protoSet.size;
    for (let pi = 0; pi < addedProtos.length; pi++) protoSet.add(addedProtos[pi]);
    const unknownBefore = !!curCell.protoUnknown;
    const prevPoBefore = unknownBefore ? D.cellMeta(curCell, 'protoOpaque') : null;
    const opaqueAlreadyCovered = !addUnknown || (unknownBefore && (
      !prevPoBefore ||
      (addOpaque && D.leq(addOpaque, prevPoBefore, ctx.typeDB))
    ));
    if (protoSet.size === sizeBefore && !addUnknown) return cur;
    if (protoSet.size === sizeBefore && hadExplicit && opaqueAlreadyCovered) return cur;
    const nextObj = Object.assign({}, curCell);
    const nextUnknown = unknownBefore || addUnknown;
    const nextMayAcc = (unknownBefore && curCell.protoMayHaveAccessors !== false) || (addUnknown && addMayHaveAccessors);
    if (typeof targetId === 'string' && targetId.startsWith('builtin:')) {
      ctx.tamper.builtinProtoTouched = true;
      ctx.opaque.metaMutated = true;
    }
    D.applyProtoSet(nextObj, protoSet, nextUnknown, nextMayAcc ? undefined : false);
    if (addUnknown) {
      const prevPo = D.cellMeta(curCell, 'protoOpaque');
      const unbounded = !addOpaque || (unknownBefore && !prevPo);
      const nm = Object.assign(Object.create(null), nextObj.meta || null);
      if (unbounded) delete nm.protoOpaque;
      else nm.protoOpaque = prevPo ? D.join(prevPo, addOpaque, ctx.typeDB) : addOpaque;
      if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
      else delete nextObj.meta;
    }
    return replaceHeapCell(cur, targetId, Object.freeze(nextObj), false);
  }

  function applySetIndex(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = unwrapPromiseValue(D.getReg(state, instr.object));
    const key = D.getReg(state, instr.key);
    const val = D.getReg(state, instr.value);
    if (key && key.kind === D.V.OBJECT && key.objId) {
      const kr = coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
      if (kr && typeof kr.then === 'function') {
        return kr.then((r) => applySetIndexPostCoerce(ctx, r.state, instr, obj, (r.value && r.value !== key) ? r.value : key, val, loc));
      }
      return applySetIndexPostCoerce(ctx, kr.state, instr, obj, (kr.value && kr.value !== key) ? kr.value : key, val, loc);
    }
    return applySetIndexPostCoerce(ctx, state, instr, obj, key, val, loc);
  }

  function applySetIndexPostCoerce(ctx, state, instr, obj, key, val, loc) {
    // Snapshot pre-write dynIdx entry BEFORE heap mutations run: within a
    // block `state` is transient (`!state._frozen`), so `writeHeapField`/
    // `writeHeapMeta` invalidate `state.dynIdx` in-place during the loop below.
    const preORef = resolveDynRef(ctx, state, instr.object);
    const preKRef = resolveDynRef(ctx, state, instr.key);
    const preDynKey = (state.dynIdx && preORef && preKRef) ? (preORef.key + '\0' + preKRef.key) : null;
    const prevDynEntry = preDynKey ? state.dynIdx[preDynKey] : null;
    if (prevDynEntry && preDynKey && ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(preDynKey)) {
      if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
      ctx.walk.entryDynIdxHitKeys.add(preDynKey);
    }
    const preDr = state.denseRel;
    const preObjCell = (obj && obj.kind === D.V.OBJECT && obj.objId && state.heap)
      ? D.overlayGetRaw(state.heap, obj.objId)
      : null;
    const applyDenseIndexPost = (curSt, isLengthKey) => {
      if (!curSt || !curSt.heap || !obj || obj.kind !== D.V.OBJECT || !obj.objId) return curSt;
      if (isLengthKey) {
        return maybeStampDenseOnLengthWrite(preDr, curSt, obj, instr.value, val, preObjCell);
      }
      if (instr.key == null || !D.isNonNegativeIntVal(key)) return curSt;
      const postCell = D.overlayGetRaw(curSt.heap, obj.objId);
      if (!postCell || postCell.isDomCell || postCell.frozen || postCell.nonExtensible ||
          postCell.kind === 'Proxy' || postCell.kind === 'TypedArray' ||
          (postCell.kind !== 'Array' && postCell.kind !== 'Object' && postCell.kind !== 'object') ||
          D.cellMeta(postCell, 'hasAccessor') ||
          (postCell.setters && Object.keys(postCell.setters).length > 0)) {
        return curSt;
      }
      const curPref = preDr && preDr.prefix ? preDr.prefix[obj.objId] : null;
      const advancesPrefix = (curPref === instr.key) ||
        (!curPref && key.kind === D.V.CONCRETE && key.value === 0);
      if (!advancesPrefix) return curSt;
      const nextTok = (preDr && preDr.inc && preDr.inc[instr.key])
        ? preDr.inc[instr.key]
        : (instr.key + '+1');
      return D.setDensePrefix(curSt, obj.objId, nextTok);
    };
    const finishDenseIndexWrite = (res, isLengthKey) => {
      if (res && typeof res.then === 'function') {
        return res.then((st) => applyDenseIndexPost(st, isLengthKey));
      }
      return applyDenseIndexPost(res, isLengthKey);
    };
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    markEscapedArgsValue(ctx, val);
    const defineOwnOnly = !!instr.isDefineField;
    function finishUnresolvedDynIdx(cur) {
      if (!defineOwnOnly) {
        const oRef = resolveDynRef(ctx, cur, instr.object);
        const kRef = resolveDynRef(ctx, cur, instr.key);
        const meta = D.dynIdxKeyAndMeta(
          ctx, cur, obj, key,
          oRef, kRef,
          true, val, prevDynEntry ? prevDynEntry.val : null,
          false, prevDynEntry ? prevDynEntry.coveredObjIds : null
        );
        if (meta) {
          cur = D.setDynIdx(cur, meta.dynKey, {
            val: meta.storeVal || val,
            objIds: meta.objIds,
            coveredObjIds: meta.coveredObjIds,
            partial: meta.partial,
            regs: meta.regs,
            cells: meta.cells,
          });
          if (ctx) ctx.step.preservedOpaqueDynKey = meta.dynKey;
          if (!meta.partial) {
            let safeWatch = true;
            const baseWatch = [];
            if (meta.objIds) {
              for (let oi = 0; oi < meta.objIds.length; oi++) {
                const oid = meta.objIds[oi];
                if (typeof oid !== 'string' || oid.startsWith('@')) { safeWatch = false; break; }
                baseWatch.push(oid);
              }
            }
            if (safeWatch) {
              const storedVal = meta.storeVal || val;
              const sVars = D.disjunctVariants(storedVal);
              let tailAcc = null;
              let arrCount = 0;
              let allArrTail = sVars.length > 0;
              const arrIds = [];
              for (let vi = 0; vi < sVars.length; vi++) {
                const sv = sVars[vi];
                if (!sv || sv.kind === D.V.BOTTOM) continue;
                if (sv.kind === D.V.CONCRETE && (sv.value === null || sv.value === undefined)) continue;
                if (sv.kind !== D.V.OBJECT || !sv.objId) { allArrTail = false; break; }
                const sc = cur.heap ? D.overlayGetRaw(cur.heap, sv.objId) : null;
                if (!D.isSafeArrayTailCell(cur.heap, sc, sv.objId)) { allArrTail = false; break; }
                const fl = sc.fields && sc.fields.length;
                let vTail = null;
                if (fl && fl.kind === D.V.CONCRETE && typeof fl.value === 'number' &&
                    Number.isInteger(fl.value) && fl.value >= 1) {
                  const lastK = String(fl.value - 1);
                  if (hasOwn(sc.fields, lastK) && !(sc.maybeAbsentFields && sc.maybeAbsentFields.has(lastK))) {
                    vTail = sc.fields[lastK];
                  }
                } else if (typeof instr.value === 'string' && cur.denseRel && cur.denseRel.tail &&
                    hasOwn(cur.denseRel.tail, 'r:' + instr.value) &&
                    D.isPositiveNumVal(fl)) {
                  vTail = cur.denseRel.tail['r:' + instr.value].val;
                }
                if (!vTail || vTail.kind === D.V.BOTTOM) { allArrTail = false; break; }
                arrIds.push(sv.objId);
                arrCount++;
                tailAcc = tailAcc ? D.join(tailAcc, vTail, ctx.typeDB) : vTail;
              }
              if (allArrTail && arrCount > 0 && tailAcc) {
                const wIds = arrIds.concat(baseWatch, meta.cells || []);
                cur = D.setDenseTail(cur, 'd:' + meta.dynKey, tailAcc, wIds, meta.regs || []);
              }
            }
          }
        }
      }
      return cur;
    }
    if (instr.isProtoMethod || instr.accessorKind) {
      const isSymKey = !!(key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
      const rawKeys = isSymKey
        ? [key.symbolName || 'any']
        : extractStringCandidates(key);
      if (rawKeys.length > 0) {
        const weak = rawKeys.length > 1 || (isSymKey && (!key.symbolName || !!key.symIsSummary));
        let propKind;
        if (instr.isProtoMethod) {
          if (isSymKey) {
            propKind = instr.accessorKind === 'get' ? 'protoSymbolGetter'
              : (instr.accessorKind === 'set' ? 'protoSymbolSetter' : 'protoSymbol');
          } else {
            propKind = instr.accessorKind === 'get' ? 'protoGetter'
              : (instr.accessorKind === 'set' ? 'protoSetter' : 'proto');
          }
        } else if (isSymKey) {
          propKind = instr.accessorKind === 'get' ? 'symbolGetter'
            : (instr.accessorKind === 'set' ? 'symbolSetter' : 'symbol');
        } else {
          propKind = instr.accessorKind === 'get' ? 'getter'
            : (instr.accessorKind === 'set' ? 'setter' : undefined);
        }
        for (let ki = 0; ki < rawKeys.length; ki++) {
          const wRes = writePropCore(ctx, state, obj, rawKeys[ki], val, loc, weak, propKind);
          if (wRes && typeof wRes.then === 'function') {
            return (async () => {
              let curSt = await wRes;
              for (let kj = ki + 1; kj < rawKeys.length; kj++) {
                curSt = await writePropCore(ctx, curSt, obj, rawKeys[kj], val, loc, weak, propKind);
              }
              return curSt;
            })();
          }
          state = wRes;
        }
        return state;
      }
    }
    const findCorrelatedCopySource = (st) => {
      if (!st || !st.dynIdx || !instr || instr.key == null || instr.value == null) return null;
      const kRefCopy = resolveDynRef(ctx, st, instr.key);
      if (!kRefCopy || !kRefCopy.key) return null;
      const kSuffix = '\0' + kRefCopy.key;
      for (const dk in st.dynIdx) {
        if (!dk.endsWith(kSuffix)) continue;
        const de = st.dynIdx[dk];
        if (!de || de.partial || de.specialOnly) continue;
        if (!Array.isArray(de.sameValRegs) || de.sameValRegs.indexOf(instr.value) === -1) continue;
        if (!Array.isArray(de.coveredObjIds) || de.coveredObjIds.length !== 1) continue;
        const cid = de.coveredObjIds[0];
        if (typeof cid === 'string' && !cid.startsWith('prim:') && !cid.startsWith('ctor:') &&
            !cid.startsWith('bm:') && cid !== 'fn:jp' &&
            cid !== D.OPAQUE_JSON_COV_ID && cid !== D.OPAQUE_JSON_OR_PROTO_COV_ID) {
          return cid;
        }
      }
      return null;
    };
    const findCorrelatedCtorCopySource = (st, typeName) => {
      if (!st || !st.dynIdx || !instr || instr.key == null || instr.value == null || !typeName) return false;
      const kRefCopy = resolveDynRef(ctx, st, instr.key);
      if (!kRefCopy || !kRefCopy.key) return false;
      const kSuffix = '\0' + kRefCopy.key;
      const wantCid = 'ctor:' + typeName;
      for (const dk in st.dynIdx) {
        if (!dk.endsWith(kSuffix)) continue;
        const de = st.dynIdx[dk];
        if (!de || de.partial || de.specialOnly) continue;
        if (!Array.isArray(de.sameValRegs) || de.sameValRegs.indexOf(instr.value) === -1) continue;
        if (Array.isArray(de.coveredObjIds) && de.coveredObjIds.length === 1 && de.coveredObjIds[0] === wantCid) {
          return true;
        }
      }
      return false;
    };
    const canAcceptOnForOpaque = (v) => {
      if (!v || v.kind !== D.V.OPAQUE) return false;
      const checkTn = (tn) => {
        if (!tn) return true;
        if (isDomMutationType(ctx, tn)) return true;
        if (tn === 'Function' || tn === 'Array' || tn === 'RegExp' || tn === 'Date' ||
            tn === 'Map' || tn === 'Set' || tn === 'WeakMap' || tn === 'WeakSet' ||
            tn === 'Promise' || tn === 'Error' || tn === 'ArrayBuffer' || tn === 'DataView' ||
            tn === 'TypedArray' || PRIMITIVE_OPAQUE_TYPES.has(tn)) {
          return false;
        }
        return true;
      };
      if (v.typeNames && v.typeNames.size > 0) {
        for (const tn of D.allTypeNames(v)) {
          if (checkTn(tn)) return true;
        }
        return false;
      }
      return checkTn(v.typeName);
    };
    const writeFiniteStrKeys = (baseState, keyForMeta, names, forceWeak) => {
      if (names.length === 1) {
        return writePropCore(ctx, baseState, obj, names[0], val, loc, !!forceWeak, undefined, undefined, defineOwnOnly);
      }
      const variants = D.disjunctVariants(obj);
      // Batched weak write for finite `ONE_OF` / `DISJUNCT` string keys:
      //  * Plain heap objects / closure `fnCell`s patch all `names` in ONE `D.cellPatchMaps`
      //    call instead of O(|fields| * |names|) repeated cell copies, preserving correlated
      //    copy / self-copy (`dst[k] = src[k]`) field precision for both `ONE_OF` and finite
      //    `DISJUNCT` keys and for single- or multi-variant targets.
      //  * Untracked `OPAQUE` targets (e.g. `O:Function` during library mixin loops) and
      //    `BOUND_METHOD` targets record ONE `dom:__untracked_writes__` bucket with exact
      //    `keyForMeta` via `recordDynamicOpaqueWrite`, dispatching `writePropCore` only for
      //    keys that match a TypeDB sink/source, DOM mutation/event handler, or `__proto__`.
      let cur = baseState;
      const hasProtoKey = names.indexOf('__proto__') !== -1;
      let nonNullishTargetCount = 0;
      for (let vi = 0; vi < variants.length; vi++) {
        const v = variants[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
        nonNullishTargetCount++;
      }
      const isSingleDomTarget = nonNullishTargetCount === 1;
      const isSingleTarget = variants.length === 1;
      const corrSrcIdCache = !defineOwnOnly ? findCorrelatedCopySource(baseState) : null;
      const corrSrcCellCache = corrSrcIdCache ? D.overlayGet(baseState.heap, corrSrcIdCache) : null;
      const corrSrcValidBase = !!(corrSrcIdCache && corrSrcCellCache && corrSrcCellCache.fields &&
        corrSrcCellCache.kind !== 'Proxy' && !corrSrcCellCache.getters &&
        !D.cellMeta(corrSrcCellCache, 'hasAccessor'));
      const corrSrcPlainBase = !!(corrSrcValidBase && !corrSrcCellCache.protoUnknown &&
        D.cellProtos(corrSrcCellCache).length === 0 &&
        !D.cellMeta(corrSrcCellCache, 'computedWrite') &&
        !D.cellMeta(corrSrcCellCache, 'any') &&
        !D.cellMeta(corrSrcCellCache, 'opaqueSource'));
      const keyProvenOwnOfSrcBase = !!(corrSrcValidBase && keyForMeta &&
        D.disjunctVariants(keyForMeta).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(corrSrcIdCache)));
      const corrValForKey = (ks) => {
        if (!corrSrcValidBase) return val;
        if (hasOwn(corrSrcCellCache.fields, ks)) {
          const defOwnOnSrc = !(corrSrcCellCache.maybeAbsentFields && corrSrcCellCache.maybeAbsentFields.has(ks)) ||
            keyProvenOwnOfSrcBase;
          if (defOwnOnSrc) return corrSrcCellCache.fields[ks];
          if (corrSrcPlainBase && D.OBJECT_PROTO_KEYS.indexOf(ks) === -1) {
            return D.join(corrSrcCellCache.fields[ks], D.concrete(undefined, undefined, loc));
          }
          return val;
        }
        if (corrSrcPlainBase && D.OBJECT_PROTO_KEYS.indexOf(ks) === -1) {
          return D.concrete(undefined, undefined, loc);
        }
        return val;
      };
      const pendingTasks = [];
      const remainingVars = [];
      for (let vi = 0; vi < variants.length; vi++) {
        const v = variants[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) {
          if (variants.length > 1) {
            cur = markMayThrow(cur);
          } else {
            remainingVars.push(v);
          }
          continue;
        }
        const cellId = (v.kind === D.V.OBJECT && v.objId)
          ? v.objId
          : (((v.kind === D.V.CLOSURE || v.boundCall) && v.fnCell) ? v.fnCell : null);
        if (!defineOwnOnly && !hasProtoKey && cellId === 'builtin:Object.prototype' &&
            corrSrcIdCache === 'builtin:Object.prototype') {
          const bpSelfCell = D.overlayGet(cur.heap, cellId);
          const bpSelfClean = !bpSelfCell || (
            !bpSelfCell.frozen && !bpSelfCell.nonExtensible &&
            !(bpSelfCell.nonWritable && bpSelfCell.nonWritable.size > 0) &&
            !bpSelfCell.setters && !bpSelfCell.getters &&
            !D.cellMeta(bpSelfCell, 'hasAccessor') &&
            !bpSelfCell.protoUnknown && D.cellProtos(bpSelfCell).every(p => p === null)
          );
          if (bpSelfClean) {
            const selfMayBeUndef = D.disjunctVariants(val).some(vv => {
              if (!vv || vv.kind === D.V.TOP) return true;
              if (vv.kind === D.V.CONCRETE) return vv.value === undefined;
              if (vv.kind === D.V.ONE_OF) return Array.isArray(vv.values) && vv.values.indexOf(undefined) !== -1;
              if (vv.kind === D.V.OPAQUE) {
                if (vv.typeNames && vv.typeNames.size > 0) return vv.typeNames.has('Undefined');
                return !vv.typeName || vv.typeName === 'Undefined';
              }
              return false;
            });
            if (!selfMayBeUndef) continue;
          }
        }
        if (!defineOwnOnly && !hasProtoKey && cellId && !String(cellId).startsWith('builtin:')) {
          const cell = D.overlayGet(cur.heap, cellId);
          if (!cell || (cell.kind !== 'Proxy' && cell.kind !== 'Array' && cell.kind !== 'URL' &&
              cell.kind !== 'TypedArray' && cell.kind !== 'ArrayBuffer' && cell.kind !== 'DataView' &&
              cell.kind !== 'Map' && cell.kind !== 'Set' &&
              !cell.frozen && !cell.nonExtensible && !(cell.nonWritable && cell.nonWritable.size > 0))) {
            let hasSetter = false;
            if (cell && cell.setters) {
              for (let ki = 0; ki < names.length; ki++) {
                if (hasOwn(cell.setters, names[ki])) { hasSetter = true; break; }
              }
            }
            if (!hasSetter) {
              const baseCell = cell || Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: null,
                origin: null,
              });
              const oldFields = baseCell.fields || Object.create(null);
              const isOrdinaryTarget = !baseCell.getters && !baseCell.setters &&
                !D.cellMeta(baseCell, 'hasAccessor') && !baseCell.sealed;
              const corrSrcId = isOrdinaryTarget ? corrSrcIdCache : null;
              const corrSrcCell = corrSrcId ? corrSrcCellCache : null;
              const corrSrcValid = !!(corrSrcId && corrSrcValidBase);
              const corrSrcPlain = !!(corrSrcValid && corrSrcPlainBase);
              const isRoundTripCopy = !!(corrSrcValid && cell && corrSrcId !== cellId &&
                corrSrcCell.copiedFrom && !corrSrcCell.copiedFromBroken &&
                corrSrcCell.copiedFrom.srcId === cellId &&
                corrSrcCell.copiedFrom.fields === baseCell.fields &&
                !corrSrcCell.protoUnknown && D.cellProtos(corrSrcCell).length === 0);
              const keyProvenOwnOfSrc = !!(corrSrcValid && keyProvenOwnOfSrcBase);
              const valMayBeUndef = !!(isRoundTripCopy && !keyProvenOwnOfSrc &&
                D.disjunctVariants(val).some(vv => !vv || vv.kind === D.V.TOP ||
                  (vv.kind === D.V.CONCRETE && vv.value === undefined) ||
                  (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.indexOf(undefined) !== -1) ||
                  (vv.kind === D.V.OPAQUE && (!vv.typeName || vv.typeName === 'Undefined'))));
              const canSetCopiedFrom = !!(isSingleTarget && corrSrcValid && corrSrcId !== cellId && !isRoundTripCopy &&
                !baseCell.copiedFromBroken && (baseCell.kind === 'Object' || baseCell.kind === 'object') &&
                ((baseCell.copiedFrom && baseCell.copiedFrom.srcId === corrSrcId &&
                  baseCell.copiedFrom.fields === corrSrcCell.fields) ||
                 (!baseCell.copiedFrom && D.isCellSubsetOfFields(baseCell, corrSrcCell.fields))));
              const wasSubsetPlain = !!(canSetCopiedFrom && !baseCell.copiedFrom && D.isCellSubsetOfFields(baseCell, corrSrcCell.fields));
              const trackAbsent = !(isSingleTarget && keyForMeta && keyForMeta.kind === D.V.ONE_OF) &&
                !baseCell.isDomCell && (
                  baseCell.kind === 'Object' || baseCell.kind === 'object' ||
                  baseCell.kind === 'Function' || baseCell.kind === 'Class' || baseCell.kind === 'Error'
                );
              const nf = Object.create(null);
              let anyChanged = false;
              let nextMa = null;
              let nextAo = null;
              let lastPrev = undefined;
              let lastWriteV = undefined;
              let lastJoined = undefined;
              for (let ki = 0; ki < names.length; ki++) {
                const ks = names[ki];
                let writeV = val;
                if (corrSrcValid) {
                  if (isRoundTripCopy && hasOwn(oldFields, ks) &&
                      !(baseCell.maybeAbsentFields && baseCell.maybeAbsentFields.has(ks))) {
                    if (!valMayBeUndef) {
                      writeV = oldFields[ks];
                    } else if (D.OBJECT_PROTO_KEYS.indexOf(ks) === -1) {
                      writeV = D.join(oldFields[ks], D.concrete(undefined, undefined, loc));
                    }
                  } else if (hasOwn(corrSrcCell.fields, ks)) {
                    const defOwnOnSrc = !(corrSrcCell.maybeAbsentFields && corrSrcCell.maybeAbsentFields.has(ks)) ||
                      keyProvenOwnOfSrc;
                    if (defOwnOnSrc) {
                      writeV = corrSrcCell.fields[ks];
                    } else if (corrSrcPlain && D.OBJECT_PROTO_KEYS.indexOf(ks) === -1) {
                      writeV = D.join(corrSrcCell.fields[ks], D.concrete(undefined, undefined, loc));
                    }
                  } else if (corrSrcPlain && D.OBJECT_PROTO_KEYS.indexOf(ks) === -1) {
                    writeV = D.concrete(undefined, undefined, loc);
                  }
                }
                const hadPrev = hasOwn(oldFields, ks);
                const prev = hasOwn(nf, ks) ? nf[ks] : (hadPrev ? oldFields[ks] : undefined);
                if (prev === undefined) {
                  nf[ks] = writeV;
                  anyChanged = true;
                  if (trackAbsent && !(baseCell.maybeAbsentFields && baseCell.maybeAbsentFields.has(ks))) {
                    if (!nextMa) nextMa = new Set(baseCell.maybeAbsentFields || []);
                    nextMa.add(ks);
                  }
                } else if (prev === writeV) {
                  // No-op for this key.
                } else if (prev === lastPrev && writeV === lastWriteV) {
                  if (lastJoined !== prev) {
                    nf[ks] = lastJoined;
                    anyChanged = true;
                  }
                } else {
                  lastPrev = prev;
                  lastWriteV = writeV;
                  lastJoined = D.join(prev, writeV);
                  if (lastJoined !== prev) {
                    nf[ks] = lastJoined;
                    anyChanged = true;
                  }
                }
                if (baseCell.absentOwn && baseCell.absentOwn.has(ks)) {
                  if (!nextAo) nextAo = new Set(baseCell.absentOwn);
                  nextAo.delete(ks);
                }
              }
              const alreadySameCopyMeta = !!(canSetCopiedFrom && baseCell.copiedFrom &&
                baseCell.copiedFrom.srcId === corrSrcId &&
                baseCell.copiedFrom.fields === corrSrcCell.fields);
              if (anyChanged || nextMa || nextAo || (canSetCopiedFrom && !alreadySameCopyMeta) || !cell) {
                let extraProps = null;
                if (canSetCopiedFrom || nextMa || nextAo) {
                  extraProps = {};
                  if (canSetCopiedFrom) {
                    extraProps.copiedFrom = Object.freeze({ srcId: corrSrcId, fields: corrSrcCell.fields });
                    extraProps.copiedFromBroken = false;
                  }
                  if (nextMa) extraProps.maybeAbsentFields = D.freezeSet(nextMa);
                  if (nextAo) extraProps.absentOwn = nextAo.size > 0 ? D.freezeSet(nextAo) : undefined;
                }
                const patched = D.cellPatchMaps(baseCell, anyChanged ? { fields: nf } : null, extraProps);
                cur = replaceHeapCell(cur, cellId, patched, !!(wasSubsetPlain && names.length > 1));
              }
              continue;
            }
          }
        }
        if (v.kind === D.V.BOUND_METHOD) {
          cur = recordDynamicOpaqueWrite(ctx, cur, v, keyForMeta, val, loc, isSingleDomTarget, defineOwnOnly);
          continue;
        }
        if (v.kind === D.V.OPAQUE && !v.domCell && !(v.typeName && v.typeName.startsWith('Global'))) {
          if (v.typeName && PRIMITIVE_OPAQUE_TYPES.has(v.typeName) && !builtinProtoHasWriteOpaqueMeta(cur, v.typeName)) {
            cur = markMayThrow(cur);
            continue;
          }
          const allowOn = canAcceptOnForOpaque(v);
          const typeNames = (v.typeNames && v.typeNames.size > 0)
            ? Array.from(D.allTypeNames(v))
            : (v.typeName ? [v.typeName] : null);
          const hasDomType = !!(isDomStateHolder(ctx, v) || (typeNames && typeNames.some(tn => isDomMutationType(ctx, tn))));
          const nodeMayBeEl = v.domSelfTag !== '#text' && v.domSelfTag !== '#comment' && v.domSelfTag !== '#document-fragment';
          for (let ki = 0; ki < names.length; ki++) {
            const ks = names[ki];
            let needCore = ks === '__proto__' || (allowOn && isEventHandlerIdlAttr(ctx, ks));
            if (!needCore && ctx.typeDB && typeNames) {
              for (let ti = 0; ti < typeNames.length; ti++) {
                const tn = typeNames[ti];
                if (TDB.classifySinkByTypeViaDB(ctx.typeDB, tn, ks) ||
                    (tn === 'Node' && nodeMayBeEl && TDB.classifySinkByTypeViaDB(ctx.typeDB, 'Element', ks))) {
                  needCore = true; break;
                }
                const pd = TDB.lookupProp(ctx.typeDB, tn, ks);
                if (pd && (pd.source || hasDomType)) { needCore = true; break; }
              }
            }
            if (!needCore && hasDomType &&
                (ks === 'innerHTML' || ks === 'outerHTML' || propCouldMutateDomAttrs(ctx.typeDB, v, ks, false))) {
              needCore = true;
            }
            if (needCore) pendingTasks.push({ target: v, prop: ks, val: corrValForKey(ks) });
          }
          cur = recordDynamicOpaqueWrite(ctx, cur, v, keyForMeta, val, loc, isSingleDomTarget, defineOwnOnly);
          continue;
        }
        remainingVars.push(v);
      }
      if (remainingVars.length > 0) {
        const remTarget = remainingVars.length === 1 ? remainingVars[0] : D.disjunct(remainingVars, obj.provenance);
        for (let ki = 0; ki < names.length; ki++) {
          const ks = names[ki];
          pendingTasks.push({ target: remTarget, prop: ks, val: corrValForKey(ks) });
        }
      }
      for (let ti = 0; ti < pendingTasks.length; ti++) {
        const t = pendingTasks[ti];
        const wRes = writePropCore(ctx, cur, t.target, t.prop, t.val, loc, true, undefined, undefined, defineOwnOnly);
        if (wRes && typeof wRes.then === 'function') {
          return (async () => {
            let curSt = await wRes;
            for (let tj = ti + 1; tj < pendingTasks.length; tj++) {
              const t2 = pendingTasks[tj];
              curSt = await writePropCore(ctx, curSt, t2.target, t2.prop, t2.val, loc, true, undefined, undefined, defineOwnOnly);
            }
            return curSt;
          })();
        }
        cur = wRes;
      }
      return cur;
    };
    const exactKStr = exactStrKey(key);
    if (exactKStr !== null) {
      const wRes = finishDenseIndexWrite(
        writePropCore(ctx, state, obj, exactKStr, val, loc, false, undefined, undefined, defineOwnOnly),
        exactKStr === 'length'
      );
      if (obj && obj.kind === D.V.DISJUNCT && !defineOwnOnly) {
        if (wRes && typeof wRes.then === 'function') {
          return wRes.then((curSt) => !D.isDefiniteThrow(curSt) ? finishUnresolvedDynIdx(curSt) : curSt);
        }
        return !D.isDefiniteThrow(wRes) ? finishUnresolvedDynIdx(wRes) : wRes;
      }
      return wRes;
    }
    if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
      const names = new Array(key.values.length);
      for (let ki = 0; ki < key.values.length; ki++) names[ki] = String(key.values[ki]);
      return finishDenseIndexWrite(writeFiniteStrKeys(state, key, names, true), false);
    }
    // Symbol property writes (`obj[Symbol.iterator] = fn`, `obj[Symbol.toStringTag] = "Tag"`):
    // per ECMA-262, Symbol keys occupy a disjoint key space and can NEVER
    // overwrite string or array-index properties on `obj`.
    if (key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol') {
      let isSelfTagRestore = false;
      if (key.symbolName === 'toStringTag' && instr && instr.object != null && instr.value != null &&
          ctx && ctx.module && ctx.step.currentFnId) {
        const protoHasTag = (pid) => {
          const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
          return !!(pc && ((pc.symbols && hasOwn(pc.symbols, 'toStringTag')) || D.cellMeta(pc, 'anySymbol')));
        };
        if (!protoHasTag('builtin:Object.prototype') && !protoHasTag('builtin:Array.prototype')) {
          const curFn = getFunctionById(ctx.module, ctx.step.currentFnId);
          if (curFn && curFn.cfg && curFn.cfg.blocks) {
            const findDef = (reg) => {
              let curR = reg;
              const seenR = new Set();
              while (curR != null && !seenR.has(curR)) {
                seenR.add(curR);
                let found = null;
                for (const [, blk] of curFn.cfg.blocks) {
                  if (!blk || !blk.instructions) continue;
                  for (let ii = 0; ii < blk.instructions.length; ii++) {
                    if (blk.instructions[ii] && blk.instructions[ii].dest === curR) {
                      found = blk.instructions[ii];
                      break;
                    }
                  }
                  if (found) break;
                }
                if (!found) return { reg: curR, def: null };
                if (found.op === OP.COPY && found.src != null) { curR = found.src; continue; }
                return { reg: curR, def: found };
              }
              return { reg: curR, def: null };
            };
            const valInfo = findDef(instr.value);
            if (valInfo.def && valInfo.def.op === OP.GET_INDEX && valInfo.def.object != null && valInfo.def.key != null) {
              const targetObjReg = findDef(instr.object).reg;
              const readObjReg = findDef(valInfo.def.object).reg;
              const readKeyVal = D.getReg(state, valInfo.def.key);
              if (targetObjReg === readObjReg &&
                  readKeyVal && readKeyVal.kind === D.V.OPAQUE &&
                  readKeyVal.typeName === 'Symbol' && readKeyVal.symbolName === 'toStringTag') {
                isSelfTagRestore = true;
              }
            }
          }
        }
      }
      return writePropCore(ctx, state, obj, key.symbolName || 'any', val, loc, !key.symbolName || !!key.symIsSummary, 'symbol', undefined, defineOwnOnly, isSelfTagRestore);
    }
    if (key && key.kind === D.V.DISJUNCT && Array.isArray(key.variants)) {
      const extractFiniteStrKeys = (vars) => {
        const names = [];
        const seen = new Set();
        for (let vi = 0; vi < vars.length; vi++) {
          const kv = vars[vi];
          if (!kv || kv.kind === D.V.BOTTOM) continue;
          const ex = (kv.kind === D.V.CONCRETE && kv.value !== null &&
              (typeof kv.value === 'object' || typeof kv.value === 'function' || typeof kv.value === 'symbol'))
            ? null
            : exactStrKey(kv);
          if (ex !== null) {
            if (!seen.has(ex)) { seen.add(ex); names.push(ex); }
          } else if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            for (let wi = 0; wi < kv.values.length; wi++) {
              const x = kv.values[wi];
              if (x !== null && (typeof x === 'object' || typeof x === 'function' || typeof x === 'symbol')) return null;
              const xs = String(x);
              if (!seen.has(xs)) { seen.add(xs); names.push(xs); }
            }
          } else {
            return null;
          }
        }
        return names.length > 0 ? names : null;
      };
      const symVars = [];
      const nonSymVars = [];
      for (let ki = 0; ki < key.variants.length; ki++) {
        const kv = key.variants[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') symVars.push(kv);
        else nonSymVars.push(kv);
      }
      if (symVars.length > 0) {
        return (async () => {
          let curSt = state;
          const symWeak = nonSymVars.length > 0 || symVars.length > 1;
          for (let si = 0; si < symVars.length; si++) {
            const sv = symVars[si];
            curSt = await writePropCore(ctx, curSt, obj, sv.symbolName || 'any', val, loc, symWeak || !sv.symbolName || !!sv.symIsSummary, 'symbol', undefined, defineOwnOnly);
          }
          if (nonSymVars.length === 0) return curSt;
          const restKey = nonSymVars.length === 1 ? nonSymVars[0] : D.disjunct(nonSymVars, key.provenance);
          const finiteRest = extractFiniteStrKeys(nonSymVars);
          if (finiteRest) {
            return await writeFiniteStrKeys(curSt, restKey, finiteRest, true);
          }
          return await finishUnresolvedSetIndex(curSt, restKey);
        })();
      }
      const finiteNames = extractFiniteStrKeys(nonSymVars);
      if (finiteNames) {
        return finishDenseIndexWrite(writeFiniteStrKeys(state, key, finiteNames, finiteNames.length > 1), false);
      }
    }
    return finishDenseIndexWrite(finishUnresolvedSetIndex(state, key), false);

    function finishUnresolvedSetIndex(cur, key) {
    // Unresolved / interval / opaque key: raise assumption and
    // conservatively perform a weak write onto reachable heap
    // cells so taint written via `arr[idx] = h` is never dropped.
    ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'computed index write with unresolved target or key — may-be lattice did not narrow the dispatch',
      loc
    );
    const keyIsNumeric = !!(key && (key.kind === D.V.INTERVAL ||
      (key.kind === D.V.OPAQUE && key.typeName === 'Number')));
    let symPromise = null;
    if (!keyIsNumeric && indexKeyCouldBeSymbol(ctx, cur, key)) {
      let symTarget = obj;
      if (!defineOwnOnly && cur && cur.heap) {
        const nonProxyVars = D.disjunctVariants(obj).filter(v => {
          if (!v || v.kind !== D.V.OBJECT || !v.objId) return true;
          const c = D.overlayGet(cur.heap, v.objId);
          return !(c && c.kind === 'Proxy');
        });
        symTarget = nonProxyVars.length === 0
          ? null
          : (nonProxyVars.length === 1 ? nonProxyVars[0] : D.disjunct(nonProxyVars, loc));
      }
      if (symTarget) {
        const sRes = writePropCore(ctx, cur, symTarget, 'any', val, loc, true, 'symbol', undefined, defineOwnOnly);
        if (sRes && typeof sRes.then === 'function') symPromise = sRes;
        else cur = sRes;
      }
    }
    const objVariants = D.disjunctVariants(obj).slice();
    let nonNullishTargetCount = 0;
    for (let ovi = 0; ovi < objVariants.length; ovi++) {
      const ov = objVariants[ovi];
      if (!ov || ov.kind === D.V.BOTTOM) continue;
      if (ov.kind === D.V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
      nonNullishTargetCount++;
    }
    const isSingleDomTarget = nonNullishTargetCount === 1;
    let cachedKeyMetaVal = null;
    const getKeyMetaVal = () => cachedKeyMetaVal || (cachedKeyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null));
    const keyMayBeNonArrIdx = !key || !D.disjunctVariants(key).every(kv => {
      if (!kv || kv.kind === D.V.BOTTOM) return true;
      if (kv.kind === D.V.INTERVAL) return true;
      if (kv.kind === D.V.CONCRETE) {
        return typeof kv.value === 'number' ||
          (typeof kv.value === 'string' && /^(?:0|[1-9]\d*)$/.test(kv.value) && Number(kv.value) < 4294967295);
      }
      if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
        return kv.values.every(x => typeof x === 'number' ||
          (typeof x === 'string' && /^(?:0|[1-9]\d*)$/.test(x) && Number(x) < 4294967295));
      }
      if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
      if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
          !(kv.typeNames && kv.typeNames.size > 1) && kv.sanitizedFor && kv.sanitizedFor.has('arr-idx')) return true;
      return false;
    });
    let hasProxyUnres = false;
    if (!defineOwnOnly && !symPromise) {
      for (let ovi = 0; ovi < objVariants.length; ovi++) {
        const v = objVariants[ovi];
        if (v && v.kind === D.V.OBJECT && v.objId) {
          const c = D.overlayGetRaw(cur.heap, v.objId);
          if (c && c.kind === 'Proxy') { hasProxyUnres = true; break; }
        }
      }
    }
    if (symPromise || hasProxyUnres) {
      return (async () => {
        if (symPromise) cur = await symPromise;
        const seenProxyIds = new Set();
        const savedInstrThrew = ctx.step.instrThrew;
        const preDefinite = D.isDefiniteThrow(cur);
        let anyNormal = false;
        let anyThrew = false;
        let thrownErr = null;
        let finalized = false;
        try {
          for (let ovi = 0; ovi < objVariants.length; ovi++) {
            const variant = objVariants[ovi];
            if (!variant) continue;
            if (!defineOwnOnly && variant.kind === D.V.OBJECT && variant.objId) {
              const cell = D.overlayGet(cur.heap, variant.objId);
              if (cell && cell.kind === 'Proxy') {
                if (seenProxyIds.has(variant.objId)) continue;
                seenProxyIds.add(variant.objId);
                const chain = resolveProxyChain(cur, variant, 'set');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  anyThrew = true;
                  const te = D.opaque([], 'TypeError', loc);
                  thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
                  cur = markMayThrow(cur);
                  continue;
                }
                if (chain.revoked) cur = markMayThrow(cur);
                const trapKey = toProxyTrapKey(ctx, cur, key, loc);
                for (const tr of chain.traps) {
                  ctx.step.instrThrew = false;
                  const r = await invokeCalleeValue(
                    ctx, cur, { _id: 'proxy_set' }, tr.trap, tr.handler,
                    [tr.target, trapKey, val, tr.proxy], loc
                  );
                  const tDefThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(r.state)));
                  ctx.step.instrThrew = false;
                  if (tDefThrew) {
                    anyThrew = true;
                    const pt = D.pendingThrown(r.state);
                    if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
                    cur = D.setMayThrow(D.setDefiniteThrow(r.state, preDefinite), true);
                  } else {
                    anyNormal = true;
                    cur = r.state;
                  }
                }
                for (const tgt of chain.targets) {
                  const tgtVars = D.disjunctVariants(tgt);
                  for (let ti = 0; ti < tgtVars.length; ti++) objVariants.push(tgtVars[ti]);
                }
                continue;
              }
            }
            anyNormal = true;
            cur = writeUnresolvedVariantSync(cur, variant, undefined);
          }
          finalized = true;
          if (anyThrew && !anyNormal) {
            ctx.step.instrThrew = savedInstrThrew;
            return markDefiniteThrow(ctx, cur, thrownErr || D.pendingThrown(cur) || D.opaque([], 'TypeError', loc), loc);
          }
          ctx.step.instrThrew = savedInstrThrew;
          if (anyThrew) cur = D.setMayThrow(D.setDefiniteThrow(cur, preDefinite), true);
          return finishUnresolvedDynIdx(cur);
        } finally {
          if (!finalized) ctx.step.instrThrew = savedInstrThrew;
        }
      })();
    }
    const baseCorrSrcId = findCorrelatedCopySource(cur);
    for (let ovi = 0; ovi < objVariants.length; ovi++) {
      const variant = objVariants[ovi];
      if (!variant) continue;
      cur = writeUnresolvedVariantSync(cur, variant, baseCorrSrcId);
    }
    return finishUnresolvedDynIdx(cur);

    function writeUnresolvedVariantSync(cur, variant, cachedCorrSrcId) {
      if (variant.kind === D.V.BOUND_METHOD) {
        return recordDynamicOpaqueWrite(ctx, cur, variant, key, val, loc, isSingleDomTarget);
      }
      if (variant.kind === D.V.OPAQUE) {
        if (!variant.domCell && variant.typeName && PRIMITIVE_OPAQUE_TYPES.has(variant.typeName) &&
            !builtinProtoHasWriteOpaqueMeta(cur, variant.typeName)) {
          return markMayThrow(cur);
        }
        if (!keyIsNumeric && variant.typeName) {
          maybeEmitDynamicDomWriteSink(ctx, variant, val, loc, '<dynamic>');
        }
        const isCtorSelf = !!(variant.typeName && variant.typeName.startsWith('Global') &&
          findCorrelatedCtorCopySource(cur, variant.typeName));
        return recordDynamicOpaqueWrite(ctx, cur, variant, key, val, loc, isSingleDomTarget, defineOwnOnly, isCtorSelf);
      }
      const isFnDynTarget = (variant.kind === D.V.CLOSURE || !!variant.boundCall) && !!variant.fnCell;
      if (variant.kind !== D.V.OBJECT && !isFnDynTarget) return cur;
      const targetId = isFnDynTarget ? variant.fnCell : variant.objId;
      let cell = D.overlayGet(cur.heap, targetId);
      if (isFnDynTarget && !cell) {
        cell = Object.freeze({
          kind: 'object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Function',
          origin: loc,
        });
        cur = writeHeapCell(cur, targetId, cell);
      } else if (typeof targetId === 'string' && targetId.startsWith('builtin:')) {
        ctx.tamper.builtinProtoTouched = true;
        if (!cell) {
          cell = Object.freeze({
            kind: 'Object',
            fields: Object.freeze(Object.create(null)),
            typeName: null,
            origin: null,
          });
          cur = writeHeapCell(cur, targetId, cell);
        }
      }
      if (!cell || !cell.fields) return cur;
      if (cell.frozen) {
        return markMayThrow(cur);
      }
      if (typeof targetId === 'string' && targetId.startsWith('builtin:') && !cell.nonExtensible) {
        recordProtoPollutionWrite(ctx, targetId, variant, null, key, val, loc);
      }
      const isArr = !isFnDynTarget && (cell.kind === 'Array' || variant.typeName === 'Array');
      const isTypedArr = !isFnDynTarget && cell.kind === 'TypedArray';
      let wroteAny = false;
      if (isArr && (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep'))) {
        const curCell = D.overlayGet(cur.heap, targetId);
        if (curCell) {
          cell = D.cellDeleteMeta(curCell, 'splitSource', 'splitSep');
          cur = replaceHeapCell(cur, targetId, cell, false);
        }
      }
      const propagateTypedArrayBufAny = (st, c, cId, elemVal) => {
        if (!c || c.kind !== 'TypedArray' || !c.fields || !c.fields.buffer ||
            c.fields.buffer.kind !== D.V.OBJECT || !c.fields.buffer.objId) {
          return st;
        }
        const bc = D.overlayGet(st.heap, c.fields.buffer.objId);
        if (!bc || bc.kind !== 'ArrayBuffer') return st;
        const bPrevAny = D.cellMeta(bc, 'any');
        const bNextAny = bPrevAny ? D.join(bPrevAny, elemVal) : elemVal;
        const wVal = D.concrete(cId, 'string', loc);
        const bPrevW = D.cellMeta(bc, 'writer');
        const bNextW = bPrevW ? D.join(bPrevW, wVal) : wVal;
        return replaceHeapCell(st, c.fields.buffer.objId, D.cellPatchMaps(bc, {
          meta: { any: bNextAny, writer: bNextW },
        }), true);
      };
      const keyProvenInBounds = isArr && isKeyInBoundsForDenseArray(ctx, cell, targetId, instr.object, key, cur.heap);
      if (key && key.kind === D.V.INTERVAL) {
        const ivWriteVal = isTypedArr ? coerceTypedArrayWriteVal(cell, val, loc) : val;
        let nf = null;
        let lastPrev = undefined;
        let lastJoined = undefined;
        for (const k in cell.fields) {
          const n = Number(k);
          if (!Number.isFinite(n) || !Number.isInteger(n) || String(n) !== k) continue;
          if (n < key.lo || n > key.hi) continue;
          if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
          const prev = cell.fields[k];
          let nextV;
          if (prev === ivWriteVal) nextV = prev;
          else if (prev === lastPrev) nextV = lastJoined;
          else { lastPrev = prev; lastJoined = D.join(prev, ivWriteVal); nextV = lastJoined; }
          if (nextV !== prev) {
            if (!nf) nf = Object.create(null);
            nf[k] = nextV;
          }
          wroteAny = true;
        }
        if (nf) {
          cell = D.cellPatchMaps(
            cell,
            { fields: nf },
            (!isArr || keyProvenInBounds) && cell.denseUpToLength ? { denseUpToLength: true } : undefined
          );
          cur = replaceHeapCell(cur, targetId, cell, false);
        }
        if (cell.nonExtensible) {
          cur = markMayThrow(cur);
        } else {
          if (!wroteAny) {
            const slot = Number.isFinite(key.lo) && key.lo >= 0 ? String(Math.floor(key.lo)) : '0';
            const prev = cell.fields[slot];
            cur = writeHeapField(cur, targetId, slot, prev ? D.join(prev, ivWriteVal) : ivWriteVal, true);
          }
          if (isTypedArr) {
            const prevTaAny = D.cellMeta(cell, 'any');
            cur = writeHeapMeta(cur, targetId, 'any', prevTaAny ? D.join(prevTaAny, ivWriteVal) : ivWriteVal);
            cur = propagateTypedArrayBufAny(cur, cell, targetId, ivWriteVal);
          }
          if (isArr && !keyProvenInBounds) {
            const curCellH = D.overlayGet(cur.heap, targetId);
            if (curCellH && !D.cellMeta(curCellH, 'hasHoles')) {
              cur = replaceHeapCell(cur, targetId, D.cellWithMeta(curCellH, 'hasHoles', D.concrete(true, 'boolean', loc)), false);
            }
          }
        }
      } else {
        const isOrdinaryCopyTarget = !isArr && !isTypedArr && cell &&
          (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Function') &&
          !cell.getters && !cell.setters && !D.cellMeta(cell, 'hasAccessor') &&
          !cell.nonExtensible && !cell.frozen && !cell.sealed &&
          !(cell.nonWritable && cell.nonWritable.size > 0);
        const corrSrcId = isOrdinaryCopyTarget
          ? (cachedCorrSrcId !== undefined ? cachedCorrSrcId : findCorrelatedCopySource(cur))
          : null;
        const corrSrcCell = corrSrcId ? D.overlayGet(cur.heap, corrSrcId) : null;
        const isDirectSelfCopy = !!(corrSrcId && corrSrcId === targetId && corrSrcCell === cell);
        const copiedFromSnap = (corrSrcId && corrSrcId !== targetId && corrSrcCell &&
          corrSrcCell.kind !== 'Proxy' && !corrSrcCell.getters && !D.cellMeta(corrSrcCell, 'hasAccessor') &&
          !corrSrcCell.protoUnknown && D.cellProtos(corrSrcCell).length === 0 &&
          corrSrcCell.copiedFrom && !corrSrcCell.copiedFromBroken &&
          corrSrcCell.copiedFrom.fields) ? corrSrcCell.copiedFrom : null;
        const isRoundTripCopy = !!(copiedFromSnap && copiedFromSnap.srcId === targetId &&
          copiedFromSnap.fields === cell.fields);
        const subsetCopyMeta = (() => {
          if (!isOrdinaryCopyTarget || !corrSrcId || corrSrcId === targetId || !corrSrcCell ||
              !corrSrcCell.fields || corrSrcCell.kind === 'Proxy' || corrSrcCell.getters ||
              D.cellMeta(corrSrcCell, 'hasAccessor') || isRoundTripCopy || cell.copiedFromBroken) {
            return null;
          }
          if (cell.kind !== 'Object' && cell.kind !== 'object') return null;
          const samePrevCopy = !!(cell.copiedFrom &&
            cell.copiedFrom.srcId === corrSrcId &&
            cell.copiedFrom.fields === corrSrcCell.fields);
          if (samePrevCopy) return cell.copiedFrom;
          if (cell.copiedFrom || !D.isCellSubsetOfFields(cell, corrSrcCell.fields)) return null;
          return Object.freeze({ srcId: corrSrcId, fields: corrSrcCell.fields });
        })();
        const targetRefTok = (isDirectSelfCopy && resolveOwnKeyRefToken && instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, cur, instr.object, false) : null;
        const keyProvenOwnOfTarget = !!(isDirectSelfCopy && key &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && (
            kv.ownKeyOf.has(targetId) || (targetRefTok && kv.ownKeyOf.has(targetRefTok))
          )));
        const keyProvenOwnOfSrc = !!(copiedFromSnap && key &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(corrSrcId)));
        const valMayBeUndef = !!(copiedFromSnap && !keyProvenOwnOfSrc &&
          D.disjunctVariants(val).some(vv => !vv || vv.kind === D.V.TOP ||
            (vv.kind === D.V.CONCRETE && vv.value === undefined) ||
            (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.indexOf(undefined) !== -1) ||
            (vv.kind === D.V.OPAQUE && (!vv.typeName || vv.typeName === 'Undefined'))));
        const preserveExistingFields = isDirectSelfCopy || (isRoundTripCopy && !valMayBeUndef) ||
          !!(subsetCopyMeta && (!cell.fields || Object.keys(cell.fields).every(
            fk => hasOwn(corrSrcCell.fields, fk) && cell.fields[fk] === corrSrcCell.fields[fk] &&
              !(corrSrcCell.maybeAbsentFields && corrSrcCell.maybeAbsentFields.has(fk))
          )));
        const selfValMayBeUndef = isDirectSelfCopy && D.disjunctVariants(val).some(vv => {
          if (!vv || vv.kind === D.V.TOP) return true;
          if (vv.kind === D.V.CONCRETE) return vv.value === undefined;
          if (vv.kind === D.V.ONE_OF) return Array.isArray(vv.values) && vv.values.indexOf(undefined) !== -1;
          if (vv.kind === D.V.OPAQUE) {
            if (vv.typeNames && vv.typeNames.size > 0) return vv.typeNames.has('Undefined');
            return !vv.typeName || vv.typeName === 'Undefined';
          }
          return false;
        });
        const isNullProtoSelfCopy = !!(isDirectSelfCopy &&
          (targetId === 'builtin:Object.prototype' || (cell.nullProto && !cell.protoUnknown)));
        const skipComputedWrite = (isDirectSelfCopy && (keyProvenOwnOfTarget || (isNullProtoSelfCopy && !selfValMayBeUndef))) ||
          (isRoundTripCopy && !valMayBeUndef && keyProvenOwnOfSrc);
        if (skipComputedWrite) {
          // ECMA-262 §10.1.8 / §10.1.9: on an ordinary object with no
          // accessors/non-writable fields, `obj[k] = obj[k]` (or `obj[k] = sub[k]`
          // where every own property of `sub` equals `obj`'s current snapshot)
          // for a proven own key `k` — or for any non-`undefined` value read
          // from a `null`-prototype object (where every non-own read yields
          // `undefined`) — cannot alter any existing property or add a new own
          // property.
          if (!defineOwnOnly) {
            cur = applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc, isFnDynTarget ? targetId : null);
          }
        } else {
          const effWriteVal = ((isRoundTripCopy && valMayBeUndef) || (isNullProtoSelfCopy && selfValMayBeUndef))
            ? D.concrete(undefined, undefined, loc) : val;
          let nf = null;
          if (!preserveExistingFields) {
            const writeKeyPat = strPatternOfKey(key);
            const taElemVal = isTypedArr ? coerceTypedArrayWriteVal(cell, effWriteVal, loc) : null;
            let lastPrev = undefined;
            let lastWriteV = undefined;
            let lastJoined = undefined;
            for (const k in cell.fields) {
              if (isArr && k === 'length') continue;
              if (writeKeyPat && !strPatternMatches(writeKeyPat, k)) continue;
              if (!cwKeyCouldMatchProp(key, k)) continue;
              if (!defineOwnOnly && isIntrinsicGetterOnlyProp(cell, k)) { cur = markMayThrow(cur); continue; }
              if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
              let kWriteVal;
              if (copiedFromSnap && hasOwn(copiedFromSnap.fields, k)) {
                const snapV = copiedFromSnap.fields[k];
                if (!valMayBeUndef) {
                  kWriteVal = snapV;
                } else if (D.OBJECT_PROTO_KEYS.indexOf(k) === -1) {
                  kWriteVal = D.join(snapV, D.concrete(undefined, undefined, loc));
                } else {
                  kWriteVal = val;
                }
              } else {
                kWriteVal = (isTypedArr && /^\d+$/.test(k)) ? taElemVal : effWriteVal;
              }
              const prev = cell.fields[k];
              let nextV;
              if (prev === kWriteVal) nextV = prev;
              else if (prev === lastPrev && kWriteVal === lastWriteV) nextV = lastJoined;
              else {
                lastPrev = prev;
                lastWriteV = kWriteVal;
                lastJoined = D.join(prev, kWriteVal);
                nextV = lastJoined;
              }
              if (nextV !== prev) {
                if (!nf) nf = Object.create(null);
                nf[k] = nextV;
              }
              wroteAny = true;
            }
          }
          if (cell.nonExtensible) {
            if (nf) {
              cell = D.cellPatchMaps(cell, { fields: nf });
              cur = replaceHeapCell(cur, targetId, cell, false);
            }
            cur = markMayThrow(cur);
          } else if (isArr) {
            let arrBase = cell;
            if (!wroteAny && cell.isSummary && !cell.isDomCell &&
                (!hasOwn(cell.fields, '0') || (cell.maybeAbsentFields && cell.maybeAbsentFields.has('0')))) {
              cur = writeHeapField(cur, targetId, '0', val);
              arrBase = D.overlayGet(cur.heap, targetId) || cell;
            }
            let arrFields = nf;
            if (!wroteAny && arrBase === cell) {
              if (!arrFields) arrFields = Object.create(null);
              arrFields['0'] = val;
            }
            const curLen = arrBase.fields.length;
            const minLen = (curLen && curLen.kind === D.V.CONCRETE && typeof curLen.value === 'number' && curLen.value >= 0)
              ? curLen.value
              : ((curLen && curLen.kind === D.V.INTERVAL && Number.isFinite(curLen.lo) && curLen.lo >= 0) ? curLen.lo : 0);
            const lenAlreadySet = !!(curLen && curLen.kind === D.V.INTERVAL &&
              curLen.lo === minLen && curLen.hi === Infinity && curLen.isInt !== false &&
              (!curLen.labels || curLen.labels.size === 0) &&
              (!curLen.assumptionIds || curLen.assumptionIds.length === 0));
            if (!lenAlreadySet) {
              if (!arrFields) arrFields = Object.create(null);
              arrFields.length = D.interval(minLen, Infinity, loc, undefined, true);
            }
            const prevAny = D.cellMeta(arrBase, 'any');
            const nextAny = prevAny ? D.join(prevAny, val) : val;
            let arrMeta;
            if (keyMayBeNonArrIdx) {
              const keyMetaVal = getKeyMetaVal();
              arrMeta = buildComputedWriteMetaPatch(arrBase, val, keyMetaVal, loc, ctx ? ctx.typeDB : null, ctx, valueMayBeCallable(cur, val));
              arrMeta.any = nextAny;
              if (ctx && ctx.profiler) {
                profilerRecordComputedWrite(ctx.profiler, 'computedWrite', targetId, arrMeta.computedWriteKey, arrMeta.computedWrite, loc);
              }
            } else {
              arrMeta = { any: nextAny };
            }
            const needHoles = !keyProvenInBounds && !D.cellMeta(arrBase, 'hasHoles');
            if (needHoles) {
              arrMeta.hasHoles = D.concrete(true, 'boolean', loc);
            }
            const mapPatch = arrFields ? { fields: arrFields, meta: arrMeta } : { meta: arrMeta };
            const extraArr = (!arrFields && arrBase.denseUpToLength && (!lenAlreadySet || needHoles))
              ? { denseUpToLength: false } : null;
            const nextArrCell = D.cellPatchMaps(arrBase, mapPatch, extraArr);
            cur = replaceHeapCell(cur, targetId, nextArrCell, false);
            if (!defineOwnOnly && keyMayBeNonArrIdx) cur = applyDynamicProtoSetter(ctx, cur, variant, nextArrCell, key, val, loc);
          } else {
            const taKeyMayBeNonIdx = isTypedArr ? keyMayBeNonArrIdx : true;
            let taNextAny = null;
            let taElemValPost = null;
            if (isTypedArr) {
              taElemValPost = coerceTypedArrayWriteVal(cell, effWriteVal, loc);
              const prevTaAny = D.cellMeta(cell, 'any');
              taNextAny = prevTaAny ? D.join(prevTaAny, taElemValPost) : taElemValPost;
            }
            if (!isTypedArr || taKeyMayBeNonIdx) {
              const prevCw = D.cellMeta(cell, 'computedWrite');
              const keyMetaVal = getKeyMetaVal();
              const cwWriteVal = (preserveExistingFields && !isNullProtoSelfCopy) ? val : effWriteVal;
              const cwCorrSrcValid = !!(corrSrcId && corrSrcId !== targetId && corrSrcCell && corrSrcCell.fields &&
                corrSrcCell.kind !== 'Proxy' && !corrSrcCell.getters && !D.cellMeta(corrSrcCell, 'hasAccessor'));
              const cwCorrSrcProtos = cwCorrSrcValid ? D.cellProtos(corrSrcCell) : null;
              const cwCorrSrcNoCustomProto = !!(cwCorrSrcValid && !corrSrcCell.protoUnknown &&
                (cwCorrSrcProtos.length === 0 || (cwCorrSrcProtos.length === 1 && cwCorrSrcProtos[0] === null)));
              const cwCorrSrcPlain = !!(cwCorrSrcNoCustomProto &&
                !D.cellMeta(corrSrcCell, 'computedWrite') &&
                !D.cellMeta(corrSrcCell, 'any') &&
                !D.cellMeta(corrSrcCell, 'opaqueSource'));
              const cwKeyOwnOfSrc = !!(cwCorrSrcValid && key &&
                D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(corrSrcId)));
              let nextCwCopiedFrom;
              if (cwCorrSrcPlain) {
                if (!prevCw) {
                  nextCwCopiedFrom = Object.freeze({
                    srcId: corrSrcId,
                    fields: corrSrcCell.fields,
                    maybeAbsentFields: corrSrcCell.maybeAbsentFields || null,
                    keyOwnOnly: cwKeyOwnOfSrc,
                    nullProto: !!(corrSrcCell.nullProto && !corrSrcCell.protoUnknown),
                  });
                } else if (cell.cwCopiedFrom &&
                    cell.cwCopiedFrom.srcId === corrSrcId &&
                    cell.cwCopiedFrom.fields === corrSrcCell.fields) {
                  const mergedOwn = !!(cell.cwCopiedFrom.keyOwnOnly && cwKeyOwnOfSrc);
                  nextCwCopiedFrom = (mergedOwn === !!cell.cwCopiedFrom.keyOwnOnly)
                    ? cell.cwCopiedFrom
                    : Object.freeze({
                        srcId: corrSrcId,
                        fields: corrSrcCell.fields,
                        maybeAbsentFields: corrSrcCell.maybeAbsentFields || null,
                        keyOwnOnly: mergedOwn,
                        nullProto: !!cell.cwCopiedFrom.nullProto,
                      });
                }
              }
              const cwMetaPatch = buildComputedWriteMetaPatch(cell, cwWriteVal, keyMetaVal, loc, ctx ? ctx.typeDB : null, ctx, valueMayBeCallable(cur, cwWriteVal));
              if (isTypedArr && taNextAny) {
                cwMetaPatch.any = taNextAny;
              }
              const plainSkId = (key && key.singletonKeyId && ctx && ctx.alloc &&
                  !ctx.alloc.multiSingletonKeyIds.has(key.singletonKeyId))
                ? key.singletonKeyId : null;
              if (plainSkId && isSingleDomTarget) {
                D.noteAuxMetaRead(cur.heap, targetId, D.AUX_META_IS_SUMMARY);
              }
              const isFnCellTarget = isFnDynTarget || cell.kind === 'Function' || cell.typeName === 'Function';
              const fnKeySafeForSk = !isFnCellTarget || (
                !cwKeyCouldMatchProp(keyMetaVal, 'length') &&
                !cwKeyCouldMatchProp(keyMetaVal, 'name') &&
                !cwKeyCouldMatchProp(keyMetaVal, 'prototype') &&
                !cwKeyCouldMatchProp(keyMetaVal, '__proto__') &&
                !cwKeyCouldMatchProp(keyMetaVal, 'arguments') &&
                !cwKeyCouldMatchProp(keyMetaVal, 'caller')
              );
              if (plainSkId && isSingleDomTarget && !cell.isSummary &&
                  (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Function') &&
                  fnKeySafeForSk &&
                  !cell.frozen && !cell.nonExtensible &&
                  !(cell.getters && Object.keys(cell.getters).length > 0) &&
                  !D.cellMeta(cell, 'hasAccessor')) {
                cwMetaPatch['sk:' + plainSkId] = cwWriteVal;
              }
              const prevOmit = D.cellMeta(cell, 'restOmit');
              if (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string') {
                const parts = prevOmit.value.split('\0').filter(Boolean);
                const kept = parts.filter(ok => !cwKeyCouldMatchProp(keyMetaVal, ok));
                if (kept.length !== parts.length) {
                  cwMetaPatch.restOmit = kept.length > 0
                    ? D.concrete('\0' + kept.join('\0') + '\0', 'string', loc)
                    : undefined;
                }
              }
              if (defineOwnOnly && keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
                cwMetaPatch.definedOwnProto = D.concrete(true, 'boolean', loc);
              }
              if (ctx && ctx.profiler) {
                profilerRecordComputedWrite(ctx.profiler, 'computedWrite', targetId, cwMetaPatch.computedWriteKey, cwMetaPatch.computedWrite, loc);
              }
              const clearsDense = !nf && !!(cell.denseUpToLength && cwKeyCouldMatchProp(keyMetaVal, 'length'));
              const extraCp = (subsetCopyMeta || nextCwCopiedFrom || clearsDense) ? {} : null;
              if (subsetCopyMeta) {
                extraCp.copiedFrom = subsetCopyMeta;
                extraCp.copiedFromBroken = false;
              }
              if (nextCwCopiedFrom) {
                extraCp.cwCopiedFrom = nextCwCopiedFrom;
              }
              if (clearsDense) {
                extraCp.denseUpToLength = false;
              }
              const cwCell = D.cellPatchMaps(cell, nf ? { fields: nf, meta: cwMetaPatch } : { meta: cwMetaPatch }, extraCp);
              cur = replaceHeapCell(cur, targetId, cwCell, false);
              if (isTypedArr && taElemValPost) {
                cur = propagateTypedArrayBufAny(cur, cwCell, targetId, taElemValPost);
              }
              if (!defineOwnOnly) {
                cur = applyDynamicProtoSetter(ctx, cur, variant, cwCell, key, val, loc, isFnDynTarget ? targetId : null);
              }
            } else if (isTypedArr) {
              const taCell = D.cellPatchMaps(cell, nf ? { fields: nf, meta: { any: taNextAny } } : { meta: { any: taNextAny } });
              cur = replaceHeapCell(cur, targetId, taCell, false);
              cur = propagateTypedArrayBufAny(cur, taCell, targetId, taElemValPost);
            }
          }
        }
      }
      return cur;
    }
    }
  }

  return {
    applySetIndex,
    recordDynamicOpaqueWrite,
  };
}

module.exports = Object.freeze({
  createSetIndex,
});
