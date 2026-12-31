// transfer/props/get-prop.js — static property lookup, prototype chain
// traversal, Proxy get traps, and TypeDB/DOM property read resolution.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const GEN = require('../../generations.js');
const { OP } = require('../../ir.js');
const { REASONS } = require('../../assumptions.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const {
  BUILTIN_SPECIES_CTORS,
  BUILTIN_TO_STRING_TAG,
  GLOBAL_TO_STRING_TAG,
  KNOWN_PRIM_PROTO_PROPS,
  boundMethodCellKey,
  builtinIteratorSpec,
  builtinProtoHasOpaqueMeta,
  builtinProtoHasUnknownSymbol,
  computePropTamperSig,
  cwKeyCouldMatchProp,
  isDefinitelyNullishVariant,
  narrowComputedWriteForProp,
  protoRefTypeName,
  replayHeapReadLog,
} = require('./helpers.js');
const { tagProtoPollutionRead } = require('./proto-provenance.js');
const { NON_CALLABLE_JSON_OR_PROTO_TYPES } = require('./json-closure.js');
const { createGetPropOpaque } = require('./get-prop-opaque.js');
const { getSaveOnlyGetProps, isCleanOwnWritableDataProp } = require('../primitives.js');

function isCleanPrimPropAbsent(pName) {
  return typeof pName === 'string' && pName.length > 0 &&
    !/^\d+$/.test(pName) &&
    !KNOWN_PRIM_PROTO_PROPS.String.has(pName) &&
    !KNOWN_PRIM_PROTO_PROPS.Number.has(pName) &&
    !KNOWN_PRIM_PROTO_PROPS.Boolean.has(pName);
}

function narrowUntypedJsonParent(val, typeDB) {
  if (!val || val.kind === D.V.BOTTOM) return val;
  if (val.kind === D.V.OPAQUE) {
    if (val.jsonDecoded && !val.typeName && !val.typeNames) {
      return Object.freeze(Object.assign({}, val, { typeName: 'Object', notNull: true }));
    }
    return val;
  }
  if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
    let changed = false;
    let next = null;
    for (let vi = 0; vi < val.variants.length; vi++) {
      const vv = val.variants[vi];
      if (vv && vv.kind === D.V.OPAQUE && vv.jsonDecoded && !vv.typeName && !vv.typeNames) {
        if (!changed) { changed = true; next = val.variants.slice(); }
        next[vi] = Object.freeze(Object.assign({}, vv, { typeName: 'Object', notNull: true }));
      }
    }
    return changed ? D.disjunct(next, val.provenance, typeDB) : val;
  }
  return val;
}

function createGetProp(deps, hooks) {
  const {
    CLASS_PROTO_SUFFIX, DEFAULT_ITERATOR_METHOD, accessorClosures, allocSourceSym, classBodyMember, classProtoParentId, classPrototypeCells, dbType, domCellRead, getFunctionById, hasOwn, instrLoc, intrinsicDefaultParentId, invokeAccessor, invokeCalleeValue, isClosedShapeCell, markDefiniteThrow, markMayThrow, receiverNullishThrowKind, recordSourceDelivery, resolveProxyChain, unwrapPromiseValue
  } = deps;
  const {
    attachViaIfFlowCarrier, builtinCtorValue, builtinInstanceTypeOfCtor, builtinProtoId, concreteRegExpProp, dynamicProtoChainIds, functionMemberFallback, lookupUserBuiltinProto, primitiveTypeOfValue, protoOpaqueReadValue, resolveDynRef, resolveDynRefWithDefs, unknownBuiltinMember
  } = hooks;

  const { lookupOpaqueProp } = createGetPropOpaque(deps, {
    builtinCtorValue, builtinInstanceTypeOfCtor, builtinProtoId,
    lookupFnCellCustomProto, lookupUserBuiltinProto,
    resolveComputedWriteForProp, unknownBuiltinMember,
  });

  const PROMISE_METHODS = new Set(['then', 'catch', 'finally']);

  // Narrow a heap cell's `meta.computedWrite` for a concrete `propName` when
  // `cell.cwCopiedFrom`, `cwSpecialTracked`, or `cwCallableTracked` restricts it.
  function resolveComputedWriteForProp(cell, cw, propName, loc) {
    return narrowComputedWriteForProp(cell, cw, propName, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
  }

  function applyGetProp(ctx, state, instr) {
    if (ctx && instr && instr.propName === 'length' && instr.dest != null && !instr.propKind) {
      if (!ctx.frame.lenReadShrinkEpoch) ctx.frame.lenReadShrinkEpoch = new Map();
      ctx.frame.lenReadShrinkEpoch.set(instr.dest, ctx.epochs.arrShrink || 0);
    }
    const loc = instrLoc(ctx, instr);
    let obj = D.getReg(state, instr.object);
    if (!obj) {
      return D.setReg(state, instr.dest, D.top(loc));
    }
    // Internal cell metadata lookup (e.g. `super()` reading `meta.ctor`):
    // bypasses getters, Proxies, and prototype chains completely.
    if (instr.propKind === 'meta') {
      const result = D.disjunctMap(obj, (variant) =>
        propLookupForVariant(ctx, state, variant, instr, loc));
      return D.setReg(state, instr.dest, result);
    }
    const propKind = instr.propKind || null;
    const propNs = propKind === 'symbol' ? 'symbol' : (propKind === 'private' ? 'private' : 'field');
    // `super.method` (both class `extends` and object-literal `{ __proto__, m() { super.x } }`):
    if (instr.superProp) {
      if (instr.superIsProtoObj) {
        // Object-literal `super.prop`: read directly from the prototype object `obj`,
        // invoking any inherited getter with `this = superFallbackThis`.
        const thisVal = instr.superFallbackThis != null ? D.getReg(state, instr.superFallbackThis) : obj;
        const gClosures = accessorClosures(state, obj, 'get', instr.propName, propNs);
        if (gClosures.length > 0) {
          return (async () => {
            let joined = null;
            let curSt = state;
            for (const fnVal of gClosures) {
              const r = await invokeAccessor(ctx, curSt, fnVal, thisVal, [], loc);
              curSt = r.state;
              joined = joined ? D.join(joined, r.value) : r.value;
            }
            return D.setReg(curSt, instr.dest, joined || D.concrete(undefined, undefined, loc));
          })();
        }
        const v = propLookupForVariant(ctx, state, obj, instr, loc);
        return D.setReg(state, instr.dest, v);
      }
      const protoValMap = propKind === 'symbol' ? 'protoSymbols' : 'protoFields';
      const protoGetMap = propKind === 'symbol' ? 'protoSymbolGetters' : 'protoGetters';
      const instValMap = propKind === 'symbol' ? 'symbols' : 'fields';
      const instGetMap = propKind === 'symbol' ? 'symbolGetters' : 'getters';
      const thisValForSuper = instr.superFallbackThis != null ? D.getReg(state, instr.superFallbackThis) : obj;
      let cur = obj;
      const seen = new Set();
      while (cur && cur.kind === D.V.OBJECT && !seen.has(cur.objId)) {
        seen.add(cur.objId);
        const cell = D.overlayGet(state.heap, cur.objId);
        const matProto = D.overlayGet(state.heap, cur.objId + ':proto');
        if (matProto) {
          const matGetter = D.cellMapGet(matProto, instGetMap, instr.propName);
          if (matGetter !== undefined) {
            return (async () => {
              const r = await invokeAccessor(ctx, state, matGetter, thisValForSuper, [], loc);
              return D.setReg(r.state, instr.dest, r.value);
            })();
          }
          const matMember = D.cellMapGet(matProto, instValMap, instr.propName);
          if (matMember !== undefined) {
            return D.setReg(state, instr.dest, matMember);
          }
        }
        if (cell) {
          const protoGetter = D.cellMapGet(cell, protoGetMap, instr.propName);
          if (protoGetter !== undefined) {
            return (async () => {
              const r = await invokeAccessor(ctx, state, protoGetter, thisValForSuper, [], loc);
              return D.setReg(r.state, instr.dest, r.value);
            })();
          }
          const protoMember = D.cellMapGet(cell, protoValMap, instr.propName);
          if (protoMember !== undefined) {
            return D.setReg(state, instr.dest, protoMember);
          }
        }
        cur = D.cellMeta(cell, 'parent') || null;
      }
      if (cur && cur.kind === D.V.CLOSURE && cur.fnCell) {
        const fc = D.overlayGet(state.heap, cur.fnCell);
        const fnProtoId = (fc && fc.fields && fc.fields.prototype &&
            fc.fields.prototype.kind === D.V.OBJECT && fc.fields.prototype.objId)
          ? fc.fields.prototype.objId
          : (cur.fnCell + ':proto');
        const fnProtoRef = D.objectRef(fnProtoId, 'Object', loc);
        const gClosures = accessorClosures(state, fnProtoRef, 'get', instr.propName, propNs);
        if (gClosures.length > 0) {
          return (async () => {
            let joined = null;
            let curSt = state;
            for (const fnVal of gClosures) {
              const r = await invokeAccessor(ctx, curSt, fnVal, thisValForSuper, [], loc);
              curSt = r.state;
              joined = joined ? D.join(joined, r.value) : r.value;
            }
            return D.setReg(curSt, instr.dest, joined || D.concrete(undefined, undefined, loc));
          })();
        }
        const fnProtoVal = propLookupForVariant(ctx, state, fnProtoRef, instr, loc);
        return D.setReg(state, instr.dest, fnProtoVal);
      }
      if (instr.superFallbackThis != null) {
        obj = D.getReg(state, instr.superFallbackThis);
        if (!obj) return D.setReg(state, instr.dest, D.top(loc));
      }
    }
    if (propNs !== 'field' || !PROMISE_METHODS.has(instr.propName)) {
      obj = unwrapPromiseValue(obj);
    }
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    // ECMA-262 §7.3.2 (GetV) + §13.3.2 (MemberExpression):
    // Reaching a property read on `r` proves `r` is non-nullish. If `r` was
    // produced by `GetProp(parent, prevProp)` where `prevProp` is not an index
    // and is absent from untouched Object/String/Number/Boolean prototypes,
    // then `parent` could not have been nullish or a JS primitive (which yields
    // `undefined`, throwing TypeError here). Hence an untyped `jsonDecoded`
    // `parent` is provably a non-null JSON Object/Array.
    // Gated on `!ctx.tamper.builtinProtoTouched` so even a transient write +
    // delete on `Object.prototype` / primitive prototypes disables narrowing.
    if (!instr.superProp && propNs === 'field' && ctx && ctx.module && ctx.step.currentFnId != null &&
        !(ctx.opaque && ctx.opaque.metaMutated) &&
        !(ctx.tamper && ctx.tamper.builtinProtoTouched)) {
      const curFnForNarrow = getFunctionById(ctx.module, ctx.step.currentFnId);
      const defsForNarrow = curFnForNarrow && curFnForNarrow._defs;
      if (defsForNarrow) {
        let walkReg = instr.object;
        let seenReg0 = null;
        let seenRegs = null;
        while (walkReg != null) {
          if (seenReg0 === null) {
            seenReg0 = walkReg;
          } else if (walkReg === seenReg0) {
            break;
          } else {
            if (!seenRegs) seenRegs = new Set([seenReg0]);
            if (seenRegs.has(walkReg)) break;
            seenRegs.add(walkReg);
          }
          const defIns = defsForNarrow.get(walkReg);
          if (!defIns || defIns.op !== OP.GET_PROP || defIns.superProp ||
              defIns.propKind != null || defIns.object == null) break;
          if (!isCleanPrimPropAbsent(defIns.propName)) break;
          const pReg = defIns.object;
          const pVal = D.getReg(state, pReg);
          const nVal = narrowUntypedJsonParent(pVal, ctx.typeDB);
          if (nVal !== pVal) state = D.setReg(state, pReg, nVal);
          walkReg = pReg;
        }
      }
    }
    if (!instr.superProp && propNs === 'field' && state.dynIdx && typeof instr.propName === 'string') {
      const oRef = resolveDynRef(ctx, state, instr.object);
      let dynHitKey = null;
      let dynHit = null;
      if (oRef) {
        const directK = oRef.key + '\0lit:' + instr.propName;
        if (hasOwn(state.dynIdx, directK)) {
          dynHitKey = directK;
          dynHit = state.dynIdx[directK];
        }
      }
      if (!dynHit && ctx && ctx.module && ctx.step.currentFnId != null) {
        const curFn = getFunctionById(ctx.module, ctx.step.currentFnId);
        const defs = curFn && curFn._defs;
        const objDef = defs ? defs.get(instr.object) : null;
        if (objDef && objDef.op === OP.GET_PROP && objDef.propKind == null &&
            typeof objDef.propName === 'string' && objDef.object != null) {
          const baseRef = resolveDynRefWithDefs(state, defs, objDef.object);
          const pk = baseRef ? ('p:' + baseRef.key + '.' + objDef.propName + '\0lit:' + instr.propName) : null;
          if (pk && hasOwn(state.dynIdx, pk)) {
            dynHitKey = pk;
            dynHit = state.dynIdx[pk];
          }
        }
      }
      if (dynHit && dynHitKey && ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(dynHitKey)) {
        if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
        ctx.walk.entryDynIdxHitKeys.add(dynHitKey);
      }
      if (dynHit && dynHit.coveredObjIds) {
        const hasJsonCov = dynHit.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1;
        const hasJpCov = dynHit.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1;
        if ((hasJsonCov || hasJpCov) && (
            ctx.opaque.metaMutated ||
            (hasJpCov && ctx.opaque.jsonOrProtoMutated) ||
            (ctx.opaque.integrityMutated && dynHit.objIds && dynHit.objIds.indexOf('@opaqueWrite') !== -1))) {
          dynHit = null;
        }
      }
      if (dynHit && dynHit.val && dynHit.val.kind !== D.V.BOTTOM) {
        return D.setReg(state, instr.dest, dynHit.val);
      }
    }
    const mayHaveAccessor = !!(ctx && ctx.tamper && ctx.tamper.hasAccessor &&
      (ctx.tamper.accessorPropWildcard ||
        (typeof instr.propName === 'string' && ctx.tamper.accessorPropNames.has(propNs + '\0' + instr.propName))));
    const mayHaveProxy = !!(propNs !== 'private' && ctx && ctx.tamper && ctx.tamper.hasProxy);
    if (!instr.superProp && propNs === 'field' && typeof instr.propName === 'string' &&
        state.heap && state.heap._readLog &&
        obj && obj.kind === D.V.OBJECT && obj.objId &&
        !D.isDomCellKey(obj.objId) && !obj.objId.startsWith('builtin:') && !obj.objId.startsWith('env:') &&
        !mayHaveProxy && !mayHaveAccessor) {
      const bso = ctx && ctx.frame && ctx.frame.blockStrongOverwritten;
      if (bso && bso.has(obj.objId + '\x00' + instr.propName)) {
        const sc = D.overlayGetStruct(state.heap, obj.objId);
        if (isCleanOwnWritableDataProp(sc, instr.propName)) {
          const fv = sc.fields[instr.propName];
          if (fv && fv.kind !== D.V.BOTTOM) {
            return D.setReg(state, instr.dest, fv);
          }
        }
      } else if (ctx && ctx.frame && ctx.module && ctx.step.currentFnId != null) {
        const soInfo = getSaveOnlyGetProps(getFunctionById(ctx.module, ctx.step.currentFnId));
        if (soInfo && soInfo.getProps.has(instr)) {
          const sc = D.overlayGetStruct(state.heap, obj.objId);
          if (isCleanOwnWritableDataProp(sc, instr.propName)) {
            const fv = sc.fields[instr.propName];
            if (fv && fv.kind !== D.V.BOTTOM) {
              if (!ctx.frame.saveOnlyRegOrigin) ctx.frame.saveOnlyRegOrigin = new Map();
              const prevOrig = ctx.frame.saveOnlyRegOrigin.get(instr.dest);
              if (prevOrig === undefined) {
                ctx.frame.saveOnlyRegOrigin.set(instr.dest, { objId: obj.objId, prop: instr.propName });
                const rl = state.heap._readLog;
                if (!rl._saveOnlyFields) rl._saveOnlyFields = new Map();
                let sf = rl._saveOnlyFields.get(obj.objId);
                if (!sf) { sf = new Set(); rl._saveOnlyFields.set(obj.objId, sf); }
                sf.add(instr.propName);
                return D.setReg(state, instr.dest, fv);
              }
              if (prevOrig !== null && prevOrig.objId === obj.objId && prevOrig.prop === instr.propName) {
                return D.setReg(state, instr.dest, fv);
              }
              if (prevOrig !== null) {
                D.overlayGetField(state.heap, prevOrig.objId, prevOrig.prop);
                ctx.frame.saveOnlyRegOrigin.set(instr.dest, null);
              }
            }
          }
        }
      }
    }
    // Single-variant fast path: bypass `disjunctVariants` 1-element array
    // allocation on the common non-disjunct receiver case.
    if (!obj || obj.kind !== D.V.DISJUNCT) {
      if (!instr.propKind && (instr.propName === 'caller' || instr.propName === 'arguments') && obj && obj.kind !== D.V.BOTTOM) {
        let singleRestricted = false;
        if (obj.kind === D.V.OBJECT && obj.objId === 'builtin:Function.prototype') {
          singleRestricted = true;
        } else if (obj.kind === D.V.CLOSURE || obj.boundCall) {
          const fc = obj.fnCell ? D.overlayGetField(state.heap, obj.fnCell, instr.propName) : null;
          if (!(fc && fc.fields && hasOwn(fc.fields, instr.propName))) {
            if (obj.boundCall) {
              singleRestricted = true;
            } else {
              const rFn = (obj.functionId && ctx && ctx.module) ? getFunctionById(ctx.module, obj.functionId) : null;
              singleRestricted = !!(rFn && (rFn.isArrow || rFn._strict || rFn.isAsync || rFn.isGenerator || rFn.isMethod));
            }
          }
        }
        if (singleRestricted) {
          const nextSt = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return D.setReg(nextSt, instr.dest, D.bottom());
        }
      }
      let singleSpecial = false;
      if (obj && obj.kind !== D.V.BOTTOM && (mayHaveAccessor || mayHaveProxy)) {
        if (mayHaveAccessor && accessorClosures(state, obj, 'get', instr.propName, propNs).length > 0) {
          singleSpecial = true;
        } else if (mayHaveProxy && obj.kind === D.V.OBJECT && obj.objId) {
          const vc = (propNs !== 'symbol' && typeof instr.propName === 'string')
            ? D.overlayGetField(state.heap, obj.objId, instr.propName)
            : D.overlayGetStruct(state.heap, obj.objId);
          if (vc && vc.kind === 'Proxy') singleSpecial = true;
        }
      }
      if (!singleSpecial) {
        if (!obj || obj.kind === D.V.BOTTOM) {
          return D.setReg(state, instr.dest, D.bottom());
        }
        const raw = propLookupForVariant(ctx, state, obj, instr, loc);
        const result = (obj._via && obj._via.length > 0) ? attachViaIfFlowCarrier(raw, obj._via) : raw;
        const outState = D.setReg(state, instr.dest, result);
        if (instr.propName === 'length' && !instr.propKind && !instr.superProp) {
          return attachLengthDenseRel(state, outState, obj, instr, result, ctx, loc);
        }
        return outState;
      }
    }
    // Accessor / Proxy path: only taken when some receiver variant
    // has a getter for this name or is a Proxy cell, so the plain
    // data-property path below is bit-for-bit what it always was.
    const rawVariants = D.disjunctVariants(obj);
    const nonNullishVariants = (obj && obj.kind === D.V.DISJUNCT)
      ? rawVariants.filter(v => !isDefinitelyNullishVariant(v))
      : rawVariants;
    const variants = nonNullishVariants.length > 0 ? nonNullishVariants : rawVariants;
    let hasSpecial = false;
    if (mayHaveAccessor || mayHaveProxy) {
      for (const v of variants) {
        if (mayHaveAccessor && accessorClosures(state, v, 'get', instr.propName, propNs).length > 0) {
          hasSpecial = true;
          break;
        }
        if (mayHaveProxy && v && v.kind === D.V.OBJECT && v.objId) {
          const vc = (propNs !== 'symbol' && typeof instr.propName === 'string')
            ? D.overlayGetField(state.heap, v.objId, instr.propName)
            : D.overlayGetStruct(state.heap, v.objId);
          if (vc && vc.kind === 'Proxy') {
            hasSpecial = true;
            break;
          }
        }
      }
    }
    if (hasSpecial) {
      return (async () => {
        let joined = null;
        let newState = state;
        const savedInstrThrew = ctx.step.instrThrew;
        const preDefinite = D.isDefiniteThrow(newState);
        let anyRevokedDefThrow = false;
        let anyVariantNormal = false;
        let anyVariantThrew = false;
        let variantThrownErr = null;
        let finalized = false;
        const consumeSpecialCall = (r, via) => {
          const stepDefThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(r.state)));
          ctx.step.instrThrew = false;
          if (stepDefThrew) {
            anyVariantThrew = true;
            const pt = D.pendingThrown(r.state);
            if (pt) variantThrownErr = variantThrownErr ? D.join(variantThrownErr, pt, ctx.typeDB) : pt;
            newState = D.setMayThrow(D.setDefiniteThrow(r.state, preDefinite), true);
            return;
          }
          anyVariantNormal = true;
          newState = r.state;
          const v = r.value !== undefined ? r.value : D.concrete(undefined, undefined, loc);
          if (v && v.kind !== D.V.BOTTOM) {
            const rv = (via && via.length > 0) ? attachViaIfFlowCarrier(v, via) : v;
            joined = joined ? D.join(joined, rv) : rv;
          }
        };
        try {
          for (const variant of variants) {
            const vc = (variant && variant.kind === D.V.OBJECT && variant.objId)
              ? D.overlayGet(newState.heap, variant.objId)
              : null;
            if (propNs !== 'private' && vc && vc.kind === 'Proxy') {
              const chain = resolveProxyChain(newState, variant, 'get');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                anyRevokedDefThrow = true;
                newState = markMayThrow(newState);
                continue;
              }
              if (chain.revoked) newState = markMayThrow(newState);
              for (const tr of chain.traps) {
                const trapKey = propNs === 'symbol'
                  ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: instr.propName }))
                  : D.concrete(instr.propName, 'string', loc);
                ctx.step.instrThrew = false;
                const r = await invokeCalleeValue(
                  ctx, newState, instr, tr.trap, tr.handler,
                  [tr.target, trapKey, tr.proxy], loc
                );
                let invViolated = false;
                if (propNs !== 'symbol' && tr.target && tr.target.kind === D.V.OBJECT && tr.target.objId &&
                    r && r.value && r.value.kind !== D.V.BOTTOM && !ctx.step.instrThrew && !D.isDefiniteThrow(r.state)) {
                  const tCell = D.overlayGet(r.state.heap, tr.target.objId);
                  if (tCell && tCell.nonConfig && tCell.nonConfig.has(instr.propName)) {
                    const hasGetter = !!(tCell.getters && hasOwn(tCell.getters, instr.propName));
                    const isNonWData = !!(tCell.nonWritable && tCell.nonWritable.has(instr.propName) &&
                      tCell.fields && hasOwn(tCell.fields, instr.propName));
                    const isSetterOnly = !hasGetter && !!(tCell.setters && hasOwn(tCell.setters, instr.propName));
                    if (isSetterOnly) {
                      const rvVars = D.disjunctVariants(r.value);
                      if (rvVars.length > 0 && rvVars.every(v => v && v.kind !== D.V.BOTTOM && !(v.kind === D.V.CONCRETE && v.value === undefined) && v.kind !== D.V.OPAQUE && v.kind !== D.V.TOP)) {
                        invViolated = true;
                      }
                    } else if (isNonWData) {
                      const tv0 = tCell.fields[instr.propName];
                      if (tv0 && tv0.kind === D.V.CONCRETE) {
                        const rvVars = D.disjunctVariants(r.value);
                        if (rvVars.length > 0 && rvVars.every(v => v && v.kind === D.V.CONCRETE && !Object.is(v.value, tv0.value))) {
                          invViolated = true;
                        }
                      }
                    }
                  }
                }
                if (invViolated) {
                  anyVariantThrew = true;
                  const te = D.opaque([], 'TypeError', loc);
                  variantThrownErr = variantThrownErr ? D.join(variantThrownErr, te, ctx.typeDB) : te;
                  newState = markMayThrow(r.state);
                } else {
                  consumeSpecialCall(r, null);
                }
              }
              for (const tv of chain.targets) {
                const tGetters = accessorClosures(newState, tv, 'get', instr.propName, propNs);
                if (tGetters.length > 0) {
                  for (const g of tGetters) {
                    ctx.step.instrThrew = false;
                    const r = await invokeAccessor(ctx, newState, g, tv, [], loc);
                    consumeSpecialCall({ state: r.state, value: r.value || D.concrete(undefined, undefined, loc) }, variant._via);
                  }
                  if (tGetters.mayMiss) {
                    anyVariantNormal = true;
                    const v = propLookupForVariant(ctx, newState, tv, instr, loc);
                    if (v && v.kind !== D.V.BOTTOM) {
                      const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                      joined = joined ? D.join(joined, rv) : rv;
                    }
                  }
                } else {
                  anyVariantNormal = true;
                  const v = propLookupForVariant(ctx, newState, tv, instr, loc);
                  if (v && v.kind !== D.V.BOTTOM) {
                    const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                    joined = joined ? D.join(joined, rv) : rv;
                  }
                }
              }
              continue;
            }
            const getters = accessorClosures(newState, variant, 'get', instr.propName, propNs);
            if (getters.length > 0) {
              for (const getter of getters) {
                ctx.step.instrThrew = false;
                const r = await invokeAccessor(ctx, newState, getter, variant, [], loc);
                consumeSpecialCall({ state: r.state, value: r.value || D.concrete(undefined, undefined, loc) }, variant._via);
              }
              if (getters.mayMiss) {
                anyVariantNormal = true;
                const v = propLookupForVariant(ctx, newState, variant, instr, loc);
                if (v && v.kind !== D.V.BOTTOM) {
                  const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                  joined = joined ? D.join(joined, rv) : rv;
                }
              }
            } else {
              anyVariantNormal = true;
              const v = propLookupForVariant(ctx, newState, variant, instr, loc);
              if (v && v.kind !== D.V.BOTTOM) {
                const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                joined = joined ? D.join(joined, rv) : rv;
              }
            }
          }
          finalized = true;
          if (!anyVariantNormal && (anyVariantThrew || anyRevokedDefThrow)) {
            ctx.step.instrThrew = savedInstrThrew;
            newState = markDefiniteThrow(
              ctx,
              newState,
              variantThrownErr || D.pendingThrown(newState) || D.opaque([], 'TypeError', loc),
              loc
            );
            return D.setReg(newState, instr.dest, D.bottom());
          }
          ctx.step.instrThrew = savedInstrThrew;
          if (anyVariantThrew || anyRevokedDefThrow) {
            newState = D.setMayThrow(D.setDefiniteThrow(newState, preDefinite), true);
          }
          return D.setReg(newState, instr.dest, joined || D.bottom());
        } finally {
          if (!finalized) ctx.step.instrThrew = savedInstrThrew;
        }
      })();
    }
    if (!instr.propKind && (instr.propName === 'caller' || instr.propName === 'arguments') && variants.length > 0) {
      const isRestrictedFnProp = (vv) => {
        if (!vv || vv.kind === D.V.BOTTOM) return false;
        if (vv.kind === D.V.OBJECT && vv.objId === 'builtin:Function.prototype') return true;
        if (vv.kind === D.V.CLOSURE || vv.boundCall) {
          const fc = vv.fnCell ? D.overlayGetField(state.heap, vv.fnCell, instr.propName) : null;
          if (fc && fc.fields && hasOwn(fc.fields, instr.propName)) return false;
          if (vv.boundCall) return true;
          const rFn = (vv.functionId && ctx && ctx.module) ? getFunctionById(ctx.module, vv.functionId) : null;
          return !!(rFn && (rFn.isArrow || rFn._strict || rFn.isAsync || rFn.isGenerator || rFn.isMethod));
        }
        return false;
      };
      if (variants.every(isRestrictedFnProp)) {
        const nextSt = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(nextSt, instr.dest, D.bottom());
      }
      if (variants.some(isRestrictedFnProp)) {
        state = markMayThrow(state);
      }
    }
    let result;
    if (variants.length === 0) {
      result = D.bottom();
    } else if (variants.length === 1) {
      const vv = variants[0];
      const raw = propLookupForVariant(ctx, state, vv, instr, loc);
      result = (vv && vv._via && vv._via.length > 0) ? attachViaIfFlowCarrier(raw, vv._via) : raw;
    } else if (variants.length < 4) {
      const vals = [];
      for (let i = 0; i < variants.length; i++) {
        const vv = variants[i];
        const v = propLookupForVariant(ctx, state, vv, instr, loc);
        if (v && v.kind !== D.V.BOTTOM) {
          vals.push((vv && vv._via && vv._via.length > 0) ? attachViaIfFlowCarrier(v, vv._via) : v);
        }
      }
      result = vals.length === 0 ? D.bottom() : (vals.length === 1 ? vals[0] : D.joinMany(vals, ctx ? ctx.typeDB : null));
      return D.setReg(state, instr.dest, result);
    } else {
      const canUseGetPropCache = !!(ctx && ctx.caches && !instr.superProp && !instr.isOwnKey &&
        state.heap && typeof instr.propName === 'string');
      let gpFrozenHeap = null;
      let gpHeapTrie = null;
      let gpTamperSig = null;
      let gpPropKey = null;
      let gpHeapMap = null;
      let gpSubLog = null;
      let gpL2Key = null;
      const gpOrigReadLog = state.heap && state.heap._readLog;
      const computeGetPropL2Key = (val) => {
        if (!val || val.kind === D.V.BOTTOM) return null;
        const vs = D.disjunctVariants(val);
        let extra = '';
        for (let i = 0; i < vs.length; i++) {
          const u = vs[i];
          if (!u) continue;
          if ((u.ownKeyOf && u.ownKeyOf.size > 0) || (u.forInOf && u.forInOf.size > 0) ||
              (u.inBoundsOf && u.inBoundsOf.size > 0) || u.keyFresh || u.refinedProps ||
              u._keySourceSym || u.freshExpando || u.boundCall) {
            return null;
          }
          if (u.kind === D.V.CONCRETE && u.formula) return null;
          if (u.kind !== D.V.OPAQUE && u.assumptionIds && u.assumptionIds.length > 0) return null;
          if (u._via && u._via.length > 0) {
            extra += '\x02' + i + 'v:';
            for (let vi = 0; vi < u._via.length; vi++) {
              if (vi > 0) extra += ',';
              extra += D.viaStepKey(u._via[vi]);
            }
          }
          if (u._protoPath && u._protoPath.length > 0) {
            extra += '\x02' + i + 'p:' + u._protoPath.join(',');
          }
        }
        return D.valueFingerprint(val, false) + extra;
      };
      if (canUseGetPropCache) {
        const h = state.heap;
        if (!h._mutable && h._trie && (!h.own || h.own.size === 0)) {
          gpFrozenHeap = h;
        } else if (h._mutable && (!h.own || h.own.size === 0) &&
            h.parent && !h.parent._mutable && h.parent._trie &&
            (!h.parent.own || h.parent.own.size === 0)) {
          gpFrozenHeap = h.parent;
        }
        gpHeapTrie = gpFrozenHeap ? gpFrozenHeap._trie : null;
        if (gpHeapTrie) {
          gpTamperSig = computePropTamperSig(ctx);
          const hasProtoWrites = !!(ctx.tamper.protoWrites && ctx.tamper.protoWrites.size > 0);
          const locKey = hasProtoWrites && loc ? ((loc.file || '') + ':' + (loc.pos != null ? loc.pos : '')) : '';
          gpPropKey = hasProtoWrites
            ? (propNs + '\0' + instr.propName + '\0' + locKey)
            : (propNs + '\0' + instr.propName);
          if (!ctx.caches.getProp) ctx.caches.getProp = new WeakMap();
          gpHeapMap = ctx.caches.getProp.get(gpHeapTrie);
          let hit = null;
          if (gpHeapMap) {
            const byProp = gpHeapMap.get(gpTamperSig);
            const byObj = byProp && byProp.get(gpPropKey);
            if (byObj) {
              hit = byObj.get(obj) || null;
              if (!hit && byObj._l2) {
                gpL2Key = computeGetPropL2Key(obj);
                if (gpL2Key !== null) {
                  hit = byObj._l2.get(gpL2Key) || null;
                  if (hit) byObj.set(obj, hit);
                }
              }
            }
          }
          if (hit) {
            if (gpOrigReadLog !== undefined && hit.readLog) {
              replayHeapReadLog(gpOrigReadLog, hit.readLog);
            }
            return D.setReg(state, instr.dest, hit.val);
          }
          gpSubLog = D.createReadLog();
        }
      }
      const workState = gpSubLog
        ? D.deriveState(state, {
            heap: D.overlayWithReadLog(gpFrozenHeap, gpSubLog),
            dynIdx: state.dynIdx,
            denseRel: state.denseRel,
          })
        : state;
      const gpAsmBefore = gpSubLog && ctx.assumptions && ctx.assumptions.list ? ctx.assumptions.list.length : -1;
      const gpFlowBefore = gpSubLog ? ((ctx.epochs && ctx.epochs.flowEmit) || 0) : 0;
      const gpUserInvBefore = gpSubLog ? ((ctx.epochs && ctx.epochs.userInvoke) || 0) : 0;
      const gpMutBefore = gpSubLog ? ((ctx.epochs && ctx.epochs.mutSeq) || 0) : 0;
      const gpSymBefore = gpSubLog && ctx.symbols && ctx.symbols.cache ? ctx.symbols.cache.size : -1;
      const gpReadsBefore = gpSubLog && ctx.walk ? (ctx.walk.currentScriptReads || 0) : 0;
      const prevPropDedup = ctx && ctx.step ? ctx.step.propProtoDedup : null;
      if (ctx && ctx.step) {
        ctx.step.propProtoDedup = {
          heap: workState.heap,
          propName: instr.propName,
          mapName: propNs === 'symbol' ? 'symbols' : 'fields',
          loc,
          builtinProto: null,
          protoChain: null,
        };
      }
      const rawOrder = [];
      const rawViaMap = new Map();
      try {
        for (let i = 0; i < variants.length; i++) {
          const vv = variants[i];
          const v = propLookupForVariant(ctx, workState, vv, instr, loc);
          if (!v || v.kind === D.V.BOTTOM) continue;
          const vvVia = (vv && vv._via && vv._via.length > 0) ? vv._via : null;
          if (!rawViaMap.has(v)) {
            rawViaMap.set(v, vvVia);
            rawOrder.push(v);
          } else if (vvVia) {
            const prevVia = rawViaMap.get(v);
            if (prevVia !== vvVia) {
              rawViaMap.set(v, prevVia ? D.mergeVia(prevVia, vvVia) : vvVia);
            }
          }
        }
      } finally {
        if (ctx && ctx.step) ctx.step.propProtoDedup = prevPropDedup;
      }
      const vals = new Array(rawOrder.length);
      for (let i = 0; i < rawOrder.length; i++) {
        const rv = rawOrder[i];
        const mVia = rawViaMap.get(rv);
        vals[i] = mVia ? attachViaIfFlowCarrier(rv, mVia) : rv;
      }
      result = vals.length === 0 ? D.bottom() : (vals.length === 1 ? vals[0] : D.joinMany(vals, ctx ? ctx.typeDB : null));
      if (gpSubLog) {
        if (gpOrigReadLog !== undefined) replayHeapReadLog(gpOrigReadLog, gpSubLog);
        const asmNow = ctx.assumptions && ctx.assumptions.list ? ctx.assumptions.list.length : -1;
        const symNow = ctx.symbols && ctx.symbols.cache ? ctx.symbols.cache.size : -1;
        const readsNow = ctx.walk ? (ctx.walk.currentScriptReads || 0) : 0;
        const pureGetProp =
          asmNow === gpAsmBefore &&
          symNow === gpSymBefore &&
          readsNow === gpReadsBefore &&
          ((ctx.epochs && ctx.epochs.flowEmit) || 0) === gpFlowBefore &&
          ((ctx.epochs && ctx.epochs.userInvoke) || 0) === gpUserInvBefore &&
          ((ctx.epochs && ctx.epochs.mutSeq) || 0) === gpMutBefore;
        if (pureGetProp) {
          if (!gpHeapMap) {
            gpHeapMap = new Map();
            ctx.caches.getProp.set(gpHeapTrie, gpHeapMap);
          }
          let byProp = gpHeapMap.get(gpTamperSig);
          if (!byProp) { byProp = new Map(); gpHeapMap.set(gpTamperSig, byProp); }
          let byObj = byProp.get(gpPropKey);
          if (!byObj) { byObj = new Map(); byProp.set(gpPropKey, byObj); }
          const entry = { val: result, readLog: gpSubLog };
          byObj.set(obj, entry);
          const l2k = gpL2Key !== null ? gpL2Key : computeGetPropL2Key(obj);
          if (l2k !== null) {
            if (!byObj._l2) byObj._l2 = new Map();
            byObj._l2.set(l2k, entry);
          }
        }
      }
      return D.setReg(state, instr.dest, result);
    }
    const outState = D.setReg(state, instr.dest, result);
    if (instr.propName === 'length' && !instr.propKind && !instr.superProp) {
      return attachLengthDenseRel(state, outState, obj, instr, result, ctx, loc);
    }
    return outState;
  }

  const DENSE_OPAQUE_INDEXED_TYPES = new Set([
    'NodeList', 'HTMLCollection', 'NamedNodeMap', 'FileList', 'DOMTokenList', 'StyleSheetList',
    'TypedArray', 'Int8Array', 'Uint8Array', 'Uint8ClampedArray',
    'Int16Array', 'Uint16Array', 'Int32Array', 'Uint32Array',
    'Float16Array', 'Float32Array', 'Float64Array', 'BigInt64Array', 'BigUint64Array',
  ]);

  function attachLengthDenseRel(state, outState, obj, instr, result, ctx, loc) {
    if (obj && obj.kind === D.V.OPAQUE && obj.typeName && !(obj.typeNames && obj.typeNames.size > 1) &&
        DENSE_OPAQUE_INDEXED_TYPES.has(obj.typeName) && instr && instr.object != null &&
        result && result.kind !== D.V.BOTTOM && D.isNonNegativeIntVal(result) &&
        !(ctx && ctx.tamper && ctx.tamper.builtinProtoTouched)) {
      return D.setDenseLenReg(outState, instr.dest, 'oreg:' + instr.object, 0);
    }
    if (obj && obj.kind === D.V.OBJECT && obj.objId && state.heap &&
        result && result.kind !== D.V.BOTTOM) {
      const cell = D.overlayGetRaw(state.heap, obj.objId);
      if (cell && !cell.isDomCell && cell.kind !== 'Proxy' &&
          (cell.kind === 'Array' || cell.kind === 'Object' || cell.kind === 'object') &&
          !(cell.getters && hasOwn(cell.getters, 'length')) && !D.cellMeta(cell, 'hasAccessor')) {
        const hasOwnLen = !!(cell.fields && hasOwn(cell.fields, 'length'));
        const ownLenMaybeAbsent = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has('length'));
        if (hasOwnLen && !ownLenMaybeAbsent) {
          if (cell.denseUpToLength === true) {
            outState = D.setDenseLenReg(outState, instr.dest, obj.objId, 0);
            if (D.isNonNegativeIntVal(result)) {
              outState = D.setDensePrefix(outState, obj.objId, instr.dest);
            }
          }
        } else if (result.kind === D.V.CONCRETE && result.value === 0) {
          outState = D.setDensePrefix(outState, obj.objId, instr.dest);
          if (cell.denseUpToLength === true) {
            outState = D.setDenseLenReg(outState, instr.dest, obj.objId, 0);
          }
        } else if (cell.denseUpToLength === true && !cell.protoUnknown && !D.cellMeta(cell, 'opaqueSource')) {
          const rawProtos = D.cellProtos(cell);
          const startProtos = rawProtos.length > 0
            ? rawProtos
            : (cell.nullProto ? [] : ['builtin:Object.prototype']);
          let protoOk = false;
          if (startProtos.length === 0) {
            protoOk = true;
          } else {
            const pgRes = lookupInProtoChain(state, startProtos, 'length', 'getters', ctx, loc);
            if (!pgRes.found) {
              const pfRes = lookupInProtoChain(state, startProtos, 'length', 'fields', ctx, loc);
              if (pfRes.found) {
                protoOk = D.cannotBePositiveNumber(pfRes.value) && !pfRes.anyMissedBuiltin;
              } else {
                const opCell = D.overlayGetRaw(state.heap, 'builtin:Object.prototype');
                const opHasLen = !!(opCell && (
                  (opCell.fields && hasOwn(opCell.fields, 'length')) ||
                  (opCell.getters && hasOwn(opCell.getters, 'length')) ||
                  D.cellMeta(opCell, 'computedWrite')
                ));
                if (!opHasLen) {
                  protoOk = true;
                  for (let pi = 0; pi < startProtos.length; pi++) {
                    const pid = startProtos[pi];
                    if (pid === null || pid === 'builtin:Object.prototype') continue;
                    const pc = typeof pid === 'string' ? D.overlayGetRaw(state.heap, pid) : null;
                    if (!pc || pc.isDomCell || pc.protoUnknown ||
                        (pc.kind !== 'Object' && pc.kind !== 'object') ||
                        D.cellProtos(pc).length > 0) {
                      protoOk = false;
                      break;
                    }
                  }
                }
              }
            }
          }
          if (protoOk) {
            outState = D.setDenseLenReg(outState, instr.dest, obj.objId, 0);
            if (D.isNonNegativeIntVal(result)) {
              outState = D.setDensePrefix(outState, obj.objId, instr.dest);
            }
          }
        }
      }
    }
    return outState;
  }

  // Resolve a single (non-disjunct) receiver variant against a
  // property name. Returns a Value. Extracted so applyGetProp can
  // fan out over Disjuncts via disjunctMap.
  // Strictly iterative, cycle-safe prototype chain field lookup on heap cells.
  // Returns `{ found: true, value }` when an own property is found on an ancestor
  // prototype cell(s), `{ found: false, endsAtNull: true }` when every branch
  // ends at `null` (`Object.create(null)`), or `{ found: false, endsAtNull: false }`
  // when at least one branch reaches a standard built-in prototype.
  function lookupInProtoChain(state, startProtos, propName, mapName, ctx, loc) {
    if (!state || !state.heap || !startProtos || startProtos.length === 0) {
      return { found: false, endsAtNull: false, anyMissedNull: false, anyMissedBuiltin: false };
    }
    const targetMap = mapName || 'fields';
    const dedup = ctx && ctx.step && ctx.step.propProtoDedup;
    let dedupKey = null;
    if (dedup && dedup.heap === state.heap &&
        dedup.propName === propName && dedup.mapName === targetMap && dedup.loc === loc) {
      if (startProtos.length === 1) {
        const p0 = startProtos[0];
        dedupKey = p0 === null ? '\0null' : (typeof p0 === 'string' ? p0 : '\0other');
      } else {
        let dk = '';
        for (let i = 0; i < startProtos.length; i++) {
          if (i > 0) dk += '\x01';
          const pi = startProtos[i];
          dk += pi === null ? '\0null' : (typeof pi === 'string' ? pi : '\0other');
        }
        dedupKey = dk;
      }
      if (dedup.protoChain && dedup.protoChain.has(dedupKey)) return dedup.protoChain.get(dedupKey);
    }
    const db = ctx ? ctx.typeDB : null;
    const visited = new Set();
    const work = [];
    let allEndAtNull = true;
    let foundVal = null;
    let anyFound = false;
    let anyMissedNull = false;
    let anyMissedBuiltin = false;
    for (let i = 0; i < startProtos.length; i++) {
      const p = startProtos[i];
      if (p === null) {
        anyMissedNull = true;
      } else if (typeof p === 'string') {
        work.push(p);
      } else {
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
    }
    const bodyMap = targetMap === 'symbols' ? 'protoSymbols' : 'protoFields';
    while (work.length > 0) {
      const curId = work.pop();
      if (visited.has(curId)) continue;
      visited.add(curId);
      const c = (targetMap === 'fields' && typeof propName === 'string')
        ? D.overlayGetField(state.heap, curId, propName)
        : (targetMap === 'symbols' ? D.overlayGetStruct(state.heap, curId) : D.overlayGet(state.heap, curId));
      const isBuiltinProto = typeof curId === 'string' && curId.startsWith('builtin:');
      if (c) {
        const hit = D.cellMapGet(c, targetMap, propName);
        if (hit !== undefined) {
          const taggedHit = isBuiltinProto ? tagProtoPollutionRead(ctx, hit, curId, propName, loc) : hit;
          foundVal = foundVal ? D.join(foundVal, taggedHit, db) : taggedHit;
          anyFound = true;
          const maybeAbsent = targetMap === 'fields' && !!(c.maybeAbsentFields && c.maybeAbsentFields.has(propName));
          if (!maybeAbsent) continue;
        }
        if (targetMap === 'fields' && typeof propName === 'string' && propName.length > 0) {
          const cw = D.cellMeta(c, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const builtinOwner = isBuiltinProto ? curId.slice(8, curId.indexOf('.')) : null;
            const skipOrdinaryProtoCw = propName === '__proto__' &&
              !c.nullProto && !c.protoUnknown && !D.cellMeta(c, 'definedOwnProto');
            const skipBuiltinMember = isBuiltinProto && (
              propName === 'constructor' || propName === '__proto__' ||
              (builtinOwner && db && TDB.lookupMethod(db, builtinOwner, propName))
            );
            if (!skipOrdinaryProtoCw && !skipBuiltinMember) {
              const effCw = resolveComputedWriteForProp(c, cw, propName, loc);
              if (effCw) {
                const taggedCw = isBuiltinProto ? tagProtoPollutionRead(ctx, effCw, curId, propName, loc) : effCw;
                foundVal = foundVal ? D.join(foundVal, taggedCw, db) : taggedCw;
                anyFound = true;
              }
            }
          }
        }
      }
      if (typeof curId === 'string' && curId.endsWith(CLASS_PROTO_SUFFIX)) {
        const cls = D.overlayGet(state.heap, curId.slice(0, -CLASS_PROTO_SUFFIX.length));
        if (cls && cls.kind === 'Class') {
          const bodyHit = D.cellMapGet(cls, bodyMap, propName);
          if (bodyHit !== undefined) {
            foundVal = foundVal ? D.join(foundVal, bodyHit, db) : bodyHit;
            anyFound = true;
            continue;
          }
          const nextProtos = c ? D.cellProtos(c) : [];
          if (nextProtos.length > 0) {
            if (c.protoUnknown) { allEndAtNull = false; anyMissedBuiltin = true; }
            for (let i = 0; i < nextProtos.length; i++) {
              const np = nextProtos[i];
              if (np === null) anyMissedNull = true;
              else if (typeof np === 'string' && !visited.has(np)) work.push(np);
            }
          } else {
            const pp = classProtoParentId(state, curId);
            if (typeof pp === 'string') {
              if (!visited.has(pp)) work.push(pp);
            } else if (pp === null) {
              anyMissedNull = true;
            } else {
              allEndAtNull = false;
              anyMissedBuiltin = true;
            }
          }
          continue;
        }
      }
      if (!c) {
        allEndAtNull = false;
        anyMissedBuiltin = true;
        continue;
      }
      if (curId === 'builtin:Object.prototype') {
        allEndAtNull = false;
        anyMissedBuiltin = true;
        continue;
      }
      if (isBuiltinProto) {
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
      const nextProtos = D.cellProtos(c);
      if (nextProtos.length === 0 || c.protoUnknown) {
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
      let pushedAny = false;
      let sawNull = false;
      for (let i = 0; i < nextProtos.length; i++) {
        const np = nextProtos[i];
        if (np === null) {
          anyMissedNull = true;
          sawNull = true;
        } else if (typeof np === 'string' && !visited.has(np)) {
          work.push(np);
          pushedAny = true;
        }
      }
      if (!pushedAny && !sawNull && nextProtos.length > 0) {
        // Every outgoing prototype edge led back to an already-visited summary
        // cell (abstract cycle over distinct concrete objects); a miss along
        // the underlying acyclic concrete chain still reaches the built-in proto.
        allEndAtNull = false;
        anyMissedBuiltin = true;
      }
    }
    const out = anyFound
      ? {
          found: true,
          value: (anyMissedNull && foundVal)
            ? D.join(foundVal, D.concrete(undefined, undefined, loc), db)
            : foundVal,
          endsAtNull: allEndAtNull,
          anyMissedNull,
          anyMissedBuiltin,
        }
      : { found: false, endsAtNull: allEndAtNull, anyMissedNull, anyMissedBuiltin };
    if (dedupKey !== null) {
      if (!dedup.protoChain) dedup.protoChain = new Map();
      dedup.protoChain.set(dedupKey, out);
    }
    return out;
  }

  function closureDefaultProtoId(ctx, obj) {
    if (obj && obj.kind === D.V.CLOSURE && obj.functionId && ctx && ctx.module) {
      const fn = getFunctionById(ctx.module, obj.functionId);
      if (fn) {
        if (fn.isAsync && fn.isGenerator) return 'builtin:AsyncGeneratorFunction.prototype';
        if (fn.isGenerator) return 'builtin:GeneratorFunction.prototype';
        if (fn.isAsync) return 'builtin:AsyncFunction.prototype';
      }
    }
    return 'builtin:Function.prototype';
  }

  function lookupFnCellCustomProto(ctx, state, fnHeapCell, propName, mapName, loc) {
    if (!fnHeapCell) return undefined;
    const protos = D.cellProtos(fnHeapCell);
    if (!fnHeapCell.nullProto && !fnHeapCell.protoUnknown && protos.length === 0) return undefined;
    const db = ctx ? ctx.typeDB : null;
    if (mapName !== 'symbols' && propName === '__proto__') {
      if (fnHeapCell.nullProto && !fnHeapCell.protoUnknown && protos.every(p => p === null)) {
        return D.concrete(undefined, undefined, loc);
      }
      const parts = [];
      for (let i = 0; i < protos.length; i++) {
        parts.push(protos[i] === null
          ? D.concrete(null, 'null', loc)
          : D.withProtoPath(D.objectRef(protos[i], protoRefTypeName(state, protos[i]), loc), ['__proto__']));
      }
      if (fnHeapCell.protoUnknown) {
        const po = D.cellMeta(fnHeapCell, 'protoOpaque');
        parts.push((po && po.kind !== D.V.BOTTOM)
          ? D.withProtoPath(po, ['__proto__'])
          : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc));
      }
      return parts.length > 0 ? D.joinMany(parts, db) : D.concrete(undefined, undefined, loc);
    }
    const res = lookupInProtoChain(state, protos, propName, mapName, ctx, loc);
    const parts = [];
    if (res.found && res.value && res.value.kind !== D.V.BOTTOM) parts.push(res.value);
    if (fnHeapCell.protoUnknown) {
      const po = D.cellMeta(fnHeapCell, 'protoOpaque');
      const isSymFnMap = mapName === 'symbols';
      parts.push((po && po.kind !== D.V.BOTTOM)
        ? protoOpaqueReadValue(ctx, state, po, loc, isSymFnMap, propName)
        : D.opaque([], null, loc));
    }
    if (!res.endsAtNull && (!res.found || res.anyMissedBuiltin)) {
      const ch = dynamicProtoChainIds(ctx, state, fnHeapCell.protoUnknown ? [] : protos);
      const hasFnProto = ch.ids.indexOf('builtin:Function.prototype') !== -1;
      const bType = hasFnProto ? 'Function' : 'Object';
      let matchedBuiltin = false;
      const userDef = lookupUserBuiltinProto(ctx, state, bType, propName, mapName, loc);
      if (userDef !== undefined) { parts.push(userDef); matchedBuiltin = true; }
      if (mapName !== 'symbols' && propName === 'constructor') {
        const bc = builtinCtorValue(ctx, bType, loc);
        if (bc) { parts.push(D.withProtoPath(bc, ['constructor'])); matchedBuiltin = true; }
      }
      if (mapName !== 'symbols' && db && TDB.lookupMethod(db, bType, propName)) {
        parts.push(D.boundMethod(bType, propName, loc));
        matchedBuiltin = true;
      }
      if (ch.unknown) {
        const isSymFnMap = mapName === 'symbols';
        if (ch.unbounded || ch.opaques.length === 0) parts.push(D.opaque([], null, loc));
        for (let oi = 0; oi < ch.opaques.length; oi++) {
          parts.push(protoOpaqueReadValue(ctx, state, ch.opaques[oi], loc, isSymFnMap, propName));
        }
        matchedBuiltin = true;
      }
      if (res.anyMissedBuiltin && !matchedBuiltin) {
        parts.push(D.concrete(undefined, undefined, loc));
      }
    }
    if (parts.length === 0) return D.concrete(undefined, undefined, loc);
    return D.joinMany(parts, db);
  }

  function propLookupForVariant(ctx, state, obj, instr, loc) {
    if (!obj || obj.kind === D.V.BOTTOM) return D.bottom();
    if (obj.kind === D.V.DISJUNCT) {
      const parts = [];
      for (let vi = 0; vi < obj.variants.length; vi++) {
        const v = obj.variants[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
        const r = propLookupForVariant(ctx, state, v, instr, loc);
        if (r && r.kind !== D.V.BOTTOM) parts.push(r);
      }
      return parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom();
    }
    if (obj.kind === D.V.OPAQUE && !(obj.typeNames && obj.typeNames.size > 1) &&
        (obj.typeName === 'null' || obj.typeName === 'Null' ||
         obj.typeName === 'undefined' || obj.typeName === 'Undefined')) {
      return D.bottom();
    }
    if (obj.kind === D.V.OPAQUE && obj.typeNames && obj.typeNames.size > 1) {
      const parts = [];
      for (const tn of obj.typeNames) {
        if (tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined') continue;
        const copy = Object.assign({}, obj);
        copy.typeName = tn;
        delete copy.typeNames;
        const r = propLookupForVariant(ctx, state, Object.freeze(copy), instr, loc);
        if (r && r.kind !== D.V.BOTTOM) parts.push(r);
      }
      return parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom();
    }
    // Disjoint internal metadata read (`super()` reading `meta.ctor`, etc.):
    if (instr.propKind === 'meta') {
      if (instr.propName === 'ctor' &&
          (obj.kind === D.V.CLOSURE || obj.kind === D.V.BOUND_METHOD || obj.boundCall ||
           (obj.kind !== D.V.OBJECT && TDB.builtinNameOf(ctx.typeDB, obj)))) {
        return obj;
      }
      if (obj.kind === D.V.OBJECT && obj.objId) {
        const cell = D.overlayGet(state.heap, obj.objId);
        const mv = D.cellMeta(cell, instr.propName);
        if (mv !== undefined) return mv;
      }
      return D.concrete(undefined, undefined, loc);
    }
    // Private member read (`obj.#x`): lives exclusively in the disjoint
    // `privates` compartment and never falls through to string fields/prototypes.
    if (instr.propKind === 'private') {
      if (obj.kind === D.V.OBJECT && obj.objId) {
        const cell = D.overlayGet(state.heap, obj.objId);
        const pv = D.cellMapGet(cell, 'privates', instr.propName);
        if (pv !== undefined) return pv;
      }
      return D.concrete(undefined, undefined, loc);
    }
    // Symbol-keyed property read (`obj[Symbol.iterator]`, `obj[sym]`): lives
    // exclusively in the disjoint `symbols` / `protoSymbols` compartments.
    if (instr.propKind === 'symbol') {
      if (obj.kind === D.V.OBJECT && obj.objId) {
        const cell = D.overlayGetStruct(state.heap, obj.objId);
        const protoCells = classPrototypeCells(state, cell);
        if (protoCells.length > 0 && D.cellMapGet(cell, 'symbols', instr.propName) === undefined) {
          for (let pi = 0; pi < protoCells.length; pi++) {
            const pv = D.cellMapGet(protoCells[pi], 'symbols', instr.propName);
            if (pv !== undefined) return pv;
          }
        }
        const ownSym = D.cellMapGet(cell, 'symbols', instr.propName);
        if (ownSym !== undefined) return ownSym;
        const viaClassBody = classBodyMember(state, obj.objId, instr.propName, 'protoSymbols');
        if (viaClassBody !== undefined) return viaClassBody;
        let endsAtNullProto = !!(cell && cell.nullProto && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype');
        const symProtos = cell ? D.cellProtos(cell) : [];
        let symAcc = null;
        if (cell && !endsAtNullProto && symProtos.length > 0) {
          const protoHit = lookupInProtoChain(state, symProtos, instr.propName, 'symbols', ctx, loc);
          if (protoHit.found) {
            if (!protoHit.anyMissedBuiltin && !cell.protoUnknown) return protoHit.value;
            symAcc = protoHit.value;
          }
          if (protoHit.endsAtNull && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype') endsAtNullProto = true;
        }
        if (cell && cell.protoUnknown) {
          const po = D.cellMeta(cell, 'protoOpaque');
          if (po && po.kind !== D.V.BOTTOM) {
            for (const pv of D.disjunctVariants(po)) {
              if (!pv || pv.kind === D.V.BOTTOM) continue;
              if (pv.kind === D.V.CONCRETE && pv.value === null) {
                const u = D.concrete(undefined, undefined, loc);
                symAcc = symAcc ? D.join(symAcc, u, ctx.typeDB) : u;
                continue;
              }
              const poSym = propLookupForVariant(ctx, state, pv, instr, loc);
              if (poSym && poSym.kind !== D.V.BOTTOM) symAcc = symAcc ? D.join(symAcc, poSym, ctx.typeDB) : poSym;
            }
          } else {
            return D.opaque([], null, loc);
          }
        }
        const db = ctx.typeDB;
        const isClassCell = !!(cell && cell.kind === 'Class');
        const builtinType = isClassCell ? 'Function'
          : ((cell && cell.builtinBase) ? cell.builtinBase
            : (((cell && cell.kind === 'Array') || obj.typeName === 'Array') ? 'Array'
              : ((obj.typeName && dbType(db, obj.typeName)) ? obj.typeName
                : ((cell && cell.kind && cell.kind !== 'object' && dbType(db, cell.kind)) ? cell.kind : 'Object'))));
        if (!endsAtNullProto) {
          const userDef = lookupUserBuiltinProto(ctx, state, builtinType, instr.propName, 'symbols', loc);
          if (userDef !== undefined) return symAcc ? D.join(symAcc, userDef, db) : userDef;
        }
        const isBuiltinProtoObj = typeof obj.objId === 'string' &&
          obj.objId.startsWith('builtin:') && obj.objId.endsWith('.prototype');
        const protoOwnerName = isBuiltinProtoObj
          ? obj.objId.slice('builtin:'.length, -'.prototype'.length)
          : null;
        const symAbsKey = '\x01sym:' + instr.propName;
        const protoTargetId = isBuiltinProtoObj
          ? obj.objId
          : (builtinType && builtinType !== 'Object' ? ('builtin:' + builtinType + '.prototype') : null);
        const protoTargetCell = protoTargetId && state.heap ? D.overlayGetStruct(state.heap, protoTargetId) : null;
        const symDefDeleted = !!(protoTargetCell && protoTargetCell.absentOwn && protoTargetCell.absentOwn.has(symAbsKey));
        const symMayDeleted = !symDefDeleted && !!(protoTargetCell && D.cellMeta(protoTargetCell, 'hasDeletedProp'));
        if (instr.propName === 'iterator' && !endsAtNullProto && !symDefDeleted) {
          const iterKey = protoOwnerName ||
            (cell && (cell.kind === 'Array' || cell.kind === 'TypedArray' ||
              cell.kind === 'Map' || cell.kind === 'Set' || cell.kind === 'Generator' ||
              cell.kind === 'Iterator' || cell.kind === 'URLSearchParams' ||
              cell.kind === 'Headers' || cell.kind === 'FormData')
              ? cell.kind
              : ((builtinType === 'Array' || builtinType === 'String') ? builtinType : null));
          const itSpec = iterKey ? builtinIteratorSpec(iterKey, DEFAULT_ITERATOR_METHOD) : null;
          if (itSpec) {
            const it = D.boundMethod(itSpec.ownerType, itSpec.methodName,
              loc, obj.labels, obj.assumptionIds);
            const res = symMayDeleted ? D.join(it, D.concrete(undefined, undefined, loc), db) : it;
            return symAcc ? D.join(symAcc, res, db) : res;
          }
        }
        if (instr.propName === 'asyncIterator' && !endsAtNullProto && !symDefDeleted &&
            (obj.objId === 'builtin:AsyncIterator.prototype' ||
             obj.objId === 'builtin:AsyncGenerator.prototype' ||
             (cell && cell.kind === 'Generator' && cell.typeName === 'AsyncGenerator'))) {
          const ai = D.boundMethod('AsyncIterator', '@@asyncIterator', loc, obj.labels, obj.assumptionIds);
          const res = symMayDeleted ? D.join(ai, D.concrete(undefined, undefined, loc), db) : ai;
          return symAcc ? D.join(symAcc, res, db) : res;
        }
        if (instr.propName === 'matchAll' && !endsAtNullProto && !symDefDeleted &&
            (obj.objId === 'builtin:RegExp.prototype' || (cell && cell.kind === 'RegExp') || builtinType === 'RegExp')) {
          const ma = D.boundMethod('RegExp', '@@matchAll', loc, obj.labels, obj.assumptionIds);
          const res = symMayDeleted ? D.join(ma, D.concrete(undefined, undefined, loc), db) : ma;
          return symAcc ? D.join(symAcc, res, db) : res;
        }
        if (instr.propName === 'toStringTag' && !endsAtNullProto && !symDefDeleted) {
          const tagKey = protoOwnerName ||
            (cell && cell.typeName && hasOwn(BUILTIN_TO_STRING_TAG, cell.typeName) ? cell.typeName :
              (cell && cell.kind && hasOwn(BUILTIN_TO_STRING_TAG, cell.kind) ? cell.kind : builtinType));
          if (tagKey && hasOwn(BUILTIN_TO_STRING_TAG, tagKey)) {
            const tagV = D.concrete(BUILTIN_TO_STRING_TAG[tagKey], 'string', loc);
            const res = symMayDeleted ? D.join(tagV, D.concrete(undefined, undefined, loc), db) : tagV;
            return symAcc ? D.join(symAcc, res, db) : res;
          }
        }
        if (instr.propName === 'toPrimitive' && !endsAtNullProto && !symDefDeleted &&
            obj.objId === 'builtin:Symbol.prototype') {
          const tp = D.boundMethod('Symbol', '@@toPrimitive', loc, obj.labels, obj.assumptionIds);
          const res = symMayDeleted ? D.join(tp, D.concrete(undefined, undefined, loc), db) : tp;
          return symAcc ? D.join(symAcc, res, db) : res;
        }
        if (instr.propName === 'hasInstance' && !endsAtNullProto && !symDefDeleted &&
            obj.objId === 'builtin:Function.prototype') {
          const hi = Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true }));
          const res = symMayDeleted ? D.join(hi, D.concrete(undefined, undefined, loc), db) : hi;
          return symAcc ? D.join(symAcc, res, db) : res;
        }
        if (instr.propName === 'unscopables' && !endsAtNullProto && !symDefDeleted &&
            (obj.objId === 'builtin:Array.prototype' || builtinType === 'Array')) {
          const arrProtoCell = state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
          const arrUnscopOverridden = !!(arrProtoCell && (
            (arrProtoCell.symbols && hasOwn(arrProtoCell.symbols, 'unscopables')) ||
            (arrProtoCell.symbolGetters && hasOwn(arrProtoCell.symbolGetters, 'unscopables')) ||
            D.cellMeta(arrProtoCell, 'anySymbol')
          ));
          const unscopExtra = (!(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) && !arrUnscopOverridden)
            ? { notArray: true, jsonOrProto: true }
            : { notArray: true };
          const unscop = Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Object', loc), unscopExtra));
          const res = symMayDeleted ? D.join(unscop, D.concrete(undefined, undefined, loc), db) : unscop;
          return symAcc ? D.join(symAcc, res, db) : res;
        }
        return symAcc || D.concrete(undefined, undefined, loc);
      }
      if (obj.kind === D.V.CLOSURE && obj.fnCell) {
        const fnHeapCell = D.overlayGetStruct(state.heap, obj.fnCell);
        const ownSym = D.cellMapGet(fnHeapCell, 'symbols', instr.propName);
        if (ownSym !== undefined) return ownSym;
        const customSym = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'symbols', loc);
        if (customSym !== undefined) return customSym;
        const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, 'symbols', loc);
        if (userFn !== undefined) return userFn;
        return D.concrete(undefined, undefined, loc);
      }
      if (obj.kind === D.V.OPAQUE) {
        if (obj.boundCall && obj.fnCell) {
          const fnHeapCell = D.overlayGetStruct(state.heap, obj.fnCell);
          const ownSym = D.cellMapGet(fnHeapCell, 'symbols', instr.propName);
          if (ownSym !== undefined) return ownSym;
          const customSym = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'symbols', loc);
          if (customSym !== undefined) return customSym;
        }
        if (obj.domCell) {
          const domHeapCell = D.overlayGetStruct(state.heap, obj.domCell);
          const domSym = D.cellMapGet(domHeapCell, 'symbols', instr.propName);
          if (domSym !== undefined) return domSym;
        }
        if (obj.typeName) {
          if (obj.typeName.startsWith('Global') && ctx.typeDB && state.heap) {
            const bNameG = TDB.builtinNameOf(ctx.typeDB, obj);
            const gcG = bNameG ? D.overlayGetStruct(state.heap, 'dom:global:' + bNameG) : null;
            const ownGlobalSym = D.cellMapGet(gcG, 'symbols', instr.propName);
            if (ownGlobalSym !== undefined) return ownGlobalSym;
            if (instr.propName === 'toStringTag' && hasOwn(GLOBAL_TO_STRING_TAG, obj.typeName)) {
              if (gcG && gcG.absentOwn && gcG.absentOwn.has('\x01sym:toStringTag')) {
                return D.concrete(undefined, undefined, loc);
              }
              const gTag = D.concrete(GLOBAL_TO_STRING_TAG[obj.typeName], 'string', loc);
              if (gcG && D.cellMeta(gcG, 'hasDeletedProp')) {
                return D.join(gTag, D.concrete(undefined, undefined, loc), ctx.typeDB);
              }
              return gTag;
            }
          }
          const userDef = lookupUserBuiltinProto(ctx, state, obj.typeName, instr.propName, 'symbols', loc);
          if (userDef !== undefined) return userDef;
          if (instr.propName === 'iterator') {
            const itSpec = builtinIteratorSpec(obj.typeName, DEFAULT_ITERATOR_METHOD);
            if (itSpec) {
              return D.boundMethod(itSpec.ownerType, itSpec.methodName, loc, obj.labels, obj.assumptionIds);
            }
          }
          if (instr.propName === 'toStringTag' && hasOwn(BUILTIN_TO_STRING_TAG, obj.typeName)) {
            const bpCell = state.heap ? D.overlayGetStruct(state.heap, 'builtin:' + obj.typeName + '.prototype') : null;
            if (!(bpCell && bpCell.absentOwn && bpCell.absentOwn.has('\x01sym:toStringTag'))) {
              const tagV = D.concrete(BUILTIN_TO_STRING_TAG[obj.typeName], 'string', loc);
              if (bpCell && D.cellMeta(bpCell, 'hasDeletedProp')) {
                return D.join(tagV, D.concrete(undefined, undefined, loc), ctx.typeDB);
              }
              return tagV;
            }
          }
          if (instr.propName === 'species' && BUILTIN_SPECIES_CTORS.has(obj.typeName) &&
              !builtinProtoHasUnknownSymbol(state, 'Function')) {
            const bName = ctx && ctx.typeDB ? TDB.builtinNameOf(ctx.typeDB, obj) : null;
            const gc = (bName && state.heap) ? D.overlayGet(state.heap, 'dom:global:' + bName) : null;
            const gcBad = !!(gc && (D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource') ||
              D.cellMeta(gc, 'hasAccessor') || (gc.symbolGetters && Object.keys(gc.symbolGetters).length > 0)));
            if (!gcBad) {
              const ownG = D.cellMapGet(gc, 'symbols', 'species');
              if (ownG !== undefined) return ownG;
              const userFn = lookupUserBuiltinProto(ctx, state, 'Function', 'species', 'symbols', loc);
              if (userFn !== undefined) return userFn;
              if (gc && gc.absentOwn && gc.absentOwn.has('\x01sym:species')) {
                return D.concrete(undefined, undefined, loc);
              }
              return D.opaque(obj.assumptionIds || [], obj.typeName, loc);
            }
          }
          const closedGlobalCtorInst = obj.typeName === 'GlobalObjectCtor' ? 'Object'
            : obj.typeName === 'GlobalArrayCtor' ? 'Array'
            : obj.typeName === 'GlobalFunctionCtor' ? 'Function'
            : obj.typeName === 'GlobalStringCtor' ? 'String'
            : obj.typeName === 'GlobalNumber' ? 'Number'
            : obj.typeName === 'GlobalBoolean' ? 'Boolean'
            : null;
          if (closedGlobalCtorInst && instr.propName !== 'any' && !builtinProtoHasUnknownSymbol(state, 'Function')) {
            const gc = state.heap ? D.overlayGet(state.heap, 'dom:global:' + closedGlobalCtorInst) : null;
            const gcBad = !!(gc && (D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource') ||
              D.cellMeta(gc, 'hasAccessor') || (gc.symbolGetters && Object.keys(gc.symbolGetters).length > 0)));
            if (!gcBad) {
              const ownG = D.cellMapGet(gc, 'symbols', instr.propName);
              if (ownG !== undefined) return ownG;
              const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, 'symbols', loc);
              if (userFn !== undefined) return userFn;
              if (instr.propName === 'species' && closedGlobalCtorInst === 'Array') {
                if (gc && gc.absentOwn && gc.absentOwn.has('\x01sym:species')) {
                  return D.concrete(undefined, undefined, loc);
                }
                return D.opaque(obj.assumptionIds || [], 'GlobalArrayCtor', loc);
              }
              if (instr.propName === 'hasInstance') {
                return Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true }));
              }
              return D.concrete(undefined, undefined, loc);
            }
          }
          const isSinglePrimOpaque = !(obj.typeNames && obj.typeNames.size > 1) && (
            obj.typeName === 'String' || obj.typeName === 'Number' ||
            obj.typeName === 'Boolean' || obj.typeName === 'BigInt' || obj.typeName === 'Symbol'
          );
          if (isSinglePrimOpaque && instr.propName !== 'any' && !builtinProtoHasUnknownSymbol(state, obj.typeName)) {
            if (obj.typeName === 'Symbol') {
              if (instr.propName === 'toPrimitive') return D.opaque(obj.assumptionIds || [], 'Function', loc);
              if (instr.propName === 'toStringTag') return D.concrete('Symbol', 'string', loc);
            } else if (obj.typeName === 'BigInt' && instr.propName === 'toStringTag') {
              return D.concrete('BigInt', 'string', loc);
            }
            return D.concrete(undefined, undefined, loc);
          }
        }
        const isJsonOrProtoSym = !!(obj.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated));
        const symCleanForProp = instr.propName === 'toStringTag'
          ? !(ctx && ctx.opaque.toStringTagMutated)
          : !(ctx && ctx.opaque.metaMutated);
        if ((obj.jsonDecoded || isJsonOrProtoSym) && symCleanForProp &&
            instr.propName !== 'any' &&
            (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' ||
             obj.typeName === 'String' || obj.typeName === 'Number' || obj.typeName === 'Boolean' ||
             (isJsonOrProtoSym && obj.typeName === 'Function'))) {
          const candTypes = obj.typeName === 'Array' ? ['Array']
            : obj.typeName === 'String' ? ['String']
            : obj.typeName === 'Number' ? ['Number']
            : obj.typeName === 'Boolean' ? ['Boolean']
            : obj.typeName === 'Function' ? ['Function']
            : (obj.typeName === 'Object' || obj.objectOrNull)
              ? (isJsonOrProtoSym
                  ? (obj.notArray ? ['Object', 'Function'] : ['Object', 'Array', 'Function'])
                  : (obj.notArray ? ['Object'] : ['Object', 'Array']))
              : (isJsonOrProtoSym
                  ? (obj.notArray ? ['Object', 'Function', 'String', 'Number', 'Boolean'] : ['Object', 'Array', 'Function', 'String', 'Number', 'Boolean'])
                  : (obj.notArray ? ['Object', 'String', 'Number', 'Boolean'] : ['Object', 'Array', 'String', 'Number', 'Boolean']));
          let bailed = false;
          const results = [];
          for (let ci = 0; ci < candTypes.length; ci++) {
            const jt = candTypes[ci];
            if (builtinProtoHasUnknownSymbol(state, jt)) { bailed = true; break; }
            if (jt === 'Function' && isJsonOrProtoSym && state.heap) {
              const gNames = ['Object', 'Array', 'Function', 'String', 'Number', 'Boolean'];
              for (let gi = 0; gi < gNames.length; gi++) {
                const gc = D.overlayGet(state.heap, 'dom:global:' + gNames[gi]);
                if (!gc) continue;
                if (D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource') ||
                    D.cellMeta(gc, 'hasAccessor') || (gc.symbolGetters && Object.keys(gc.symbolGetters).length > 0)) {
                  bailed = true;
                  break;
                }
                const gSym = D.cellMapGet(gc, 'symbols', instr.propName);
                if (gSym !== undefined) results.push(gSym);
              }
              if (bailed) break;
            }
            const userDef = lookupUserBuiltinProto(ctx, state, jt, instr.propName, 'symbols', loc);
            if (userDef !== undefined) {
              results.push(userDef);
              continue;
            }
            if (instr.propName === 'iterator' && (jt === 'Array' || jt === 'String')) {
              const itSpec = builtinIteratorSpec(jt, DEFAULT_ITERATOR_METHOD);
              results.push(D.boundMethod(itSpec.ownerType, itSpec.methodName, loc, obj.labels, obj.assumptionIds));
            } else if (instr.propName === 'unscopables' && jt === 'Array') {
              const unscopExtra = (!(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)))
                ? { notArray: true, jsonOrProto: true }
                : { notArray: true };
              results.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Object', loc), unscopExtra)));
            } else if (instr.propName === 'hasInstance' && jt === 'Function') {
              results.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
            } else if (instr.propName === 'species' && jt === 'Function') {
              results.push(D.opaque(obj.assumptionIds || [], 'GlobalArrayCtor', loc));
              results.push(D.concrete(undefined, undefined, loc));
            } else {
              results.push(D.concrete(undefined, undefined, loc));
            }
          }
          if (!bailed && results.length > 0) {
            return D.joinMany(results, ctx.typeDB);
          }
        }
        return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
      }
      if (obj.kind === D.V.BOUND_METHOD) {
        const bmKey = boundMethodCellKey(obj);
        const bmCell = bmKey && state.heap ? D.overlayGet(state.heap, bmKey) : null;
        const ownBmSym = D.cellMapGet(bmCell, 'symbols', instr.propName);
        if (ownBmSym !== undefined) return ownBmSym;
        if (bmCell && (D.cellMeta(bmCell, 'anySymbol') || D.cellMeta(bmCell, 'opaqueSource') ||
            (bmCell.symbolGetters && hasOwn(bmCell.symbolGetters, instr.propName)))) {
          return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
        }
        if (builtinProtoHasUnknownSymbol(state, 'Function')) {
          return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
        }
        const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, 'symbols', loc);
        if (userFn !== undefined) return userFn;
        if (instr.propName === 'hasInstance') {
          return Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true }));
        }
        return D.concrete(undefined, undefined, loc);
      }
      const primType = primitiveTypeOfValue(obj);
      if (primType) {
        const userDef = lookupUserBuiltinProto(ctx, state, primType, instr.propName, 'symbols', loc);
        if (userDef !== undefined) return userDef;
        if (instr.propName === 'iterator' && primType === 'String') {
          return D.boundMethod('String', DEFAULT_ITERATOR_METHOD, loc, obj.labels, obj.assumptionIds);
        }
        if (instr.propName === 'matchAll' && primType === 'RegExp') {
          return D.boundMethod('RegExp', '@@matchAll', loc, obj.labels, obj.assumptionIds);
        }
        if (instr.propName === 'toStringTag' && hasOwn(BUILTIN_TO_STRING_TAG, primType)) {
          const bpCell = state.heap ? D.overlayGetStruct(state.heap, 'builtin:' + primType + '.prototype') : null;
          if (!(bpCell && bpCell.absentOwn && bpCell.absentOwn.has('\x01sym:toStringTag'))) {
            const tagV = D.concrete(BUILTIN_TO_STRING_TAG[primType], 'string', loc);
            if (bpCell && D.cellMeta(bpCell, 'hasDeletedProp')) {
              return D.join(tagV, D.concrete(undefined, undefined, loc), ctx.typeDB);
            }
            return tagV;
          }
        }
      }
      return D.concrete(undefined, undefined, loc);
    }
    if (obj.kind === D.V.KEY_LIST) {
      const dt = obj.dynTailKeys;
      const dtLen = dt ? dt.length : 0;
      if (instr.propName === 'length') {
        return D.concrete(obj.keys.length + dtLen, 'number', loc);
      }
      const idx = Number(instr.propName);
      if (Number.isInteger(idx) && idx >= 0 && String(idx) === instr.propName) {
        if (idx < obj.keys.length) return D.concrete(obj.keys[idx], 'string', loc);
        if (idx < obj.keys.length + dtLen) return dt[idx - obj.keys.length];
      }
      return D.concrete(undefined, undefined, loc);
    }
    if (obj.kind === D.V.BOUND_METHOD) {
      const db = ctx.typeDB;
      const bmKey = boundMethodCellKey(obj);
      const ownBound = domCellRead(state, bmKey, instr.propName);
      if (ownBound) return ownBound;
      const bmCell = bmKey && state.heap ? D.overlayGetStruct(state.heap, bmKey) : null;
      const bmDefDeleted = !!(bmCell && bmCell.absentOwn && bmCell.absentOwn.has(instr.propName));
      const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
      if (userFn !== undefined) return userFn;
      if (db && TDB.lookupMethod(db, 'Function', instr.propName)) {
        return D.boundMethod('Function', instr.propName, loc);
      }
      if (bmDefDeleted) {
        if (instr.propName === 'length') return D.concrete(0, 'number', loc);
        if (instr.propName === 'name') return D.concrete('', 'string', loc);
        return D.concrete(undefined, undefined, loc);
      }
      if (instr.propName === 'length' && !bmDefDeleted) {
        let exactBmLen = null;
        if ((obj.methodName === 'next' && typeof obj.ownerType === 'string' && obj.ownerType.endsWith('Iterator')) ||
            (obj.ownerType === 'AsyncIterator' && obj.methodName === '@@asyncIterator') ||
            (obj.ownerType === 'Iterator' && obj.methodName === '@@iterator')) {
          exactBmLen = 0;
        } else if ((obj.ownerType === 'Generator' && obj.methodName === 'next') ||
            (obj.ownerType === 'Symbol' && obj.methodName === '@@toPrimitive') ||
            (obj.ownerType === 'RegExp' && obj.methodName === '@@matchAll')) {
          exactBmLen = 1;
        }
        if (exactBmLen !== null) {
          const lv = D.withFormula(D.concrete(exactBmLen, 'number', loc), SMT.mkConst(exactBmLen));
          if (bmCell && D.cellMeta(bmCell, 'hasDeletedProp')) {
            return D.join(lv, D.concrete(0, 'number', loc), db);
          }
          return lv;
        }
      }
      const fb = functionMemberFallback(ctx, obj, instr.propName, loc);
      if (bmCell && D.cellMeta(bmCell, 'hasDeletedProp') && (instr.propName === 'length' || instr.propName === 'name')) {
        const inh = instr.propName === 'length' ? D.concrete(0, 'number', loc) : D.concrete('', 'string', loc);
        return D.join(fb, inh, db);
      }
      return fb;
    }
    if (obj.kind === D.V.OBJECT) {
      if (!instr.propKind && typeof instr.propName === 'string' &&
          obj.refinedProps && hasOwn(obj.refinedProps, instr.propName) &&
          GEN.refinementLive(ctx, obj.refinedProps)) {
        return obj.refinedProps[instr.propName];
      }
      const cell = (!instr.propKind && typeof instr.propName === 'string')
        ? D.overlayGetField(state.heap, obj.objId, instr.propName)
        : D.overlayGet(state.heap, obj.objId);
      if (cell && !instr.propKind && typeof instr.propName === 'string' &&
          (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray') &&
          /^\d+$/.test(instr.propName)) {
        D.overlayGetField(state.heap, obj.objId, 'length');
      }
      // Fast path (ECMA-262 §10.1.8.1): a definite, non-TypedArray, enumerable
      // own data property shadows every prototype member and needs neither
      // `classPrototypeCells` nor the `lookupAfterOwn` closure allocation.
      if (cell && cell.fields && cell.kind !== 'TypedArray' &&
          !(cell.absentOwn && cell.absentOwn.has(instr.propName)) &&
          !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(instr.propName)) &&
          !(cell.nonEnum && cell.nonEnum.has(instr.propName)) &&
          hasOwn(cell.fields, instr.propName) && cell.fields[instr.propName] !== undefined) {
        return cell.fields[instr.propName];
      }
      if (instr.propName === '__proto__' && (!cell || !hasOwn(cell.fields, '__proto__'))) {
        if (obj.objId === 'builtin:Object.prototype') {
          return D.concrete(null, 'null', loc);
        }
        const protos = cell ? D.cellProtos(cell) : [];
        // §10.1.1 OrdinaryGetPrototypeOf over an unknown/opaque [[Prototype]]:
        // a non-ObjectRef prototype (closure, `Object`, opaque) is kept in
        // `meta.protoOpaque`; without it the prototype is unbounded.
        const unknownProtoVal = () => {
          const po = D.cellMeta(cell, 'protoOpaque');
          if (po && po.kind !== D.V.BOTTOM) return D.withProtoPath(po, ['__proto__']);
          return D.opaque([], null, loc);
        };
        const withOwnDefinedProtoCw = (acc) => {
          if (cell && D.cellMeta(cell, 'definedOwnProto')) {
            const ownCw = D.cellMeta(cell, 'computedWrite');
            const effOwnCw = resolveComputedWriteForProp(cell, ownCw, '__proto__', loc);
            if (effOwnCw && effOwnCw.kind !== D.V.BOTTOM) {
              return acc ? D.join(acc, effOwnCw, ctx.typeDB) : effOwnCw;
            }
          }
          return acc;
        };
        if (protos.length > 0) {
          let pAcc = null;
          for (let pi = 0; pi < protos.length; pi++) {
            const pid = protos[pi];
            if (pid === null) {
              const pVal = D.concrete(null, 'null', loc);
              pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
              continue;
            }
            // ECMA-262 §10.1.8.1 + §B.2.2.1.1: an own `'__proto__'` data
            // property on any prototype in `[[Prototype]]` shadows the
            // inherited `Object.prototype.__proto__` getter.
            const pHit = lookupInProtoChain(state, [pid], '__proto__', 'fields', ctx, loc);
            if (pHit.found && pHit.value && pHit.value.kind !== D.V.BOTTOM) {
              pAcc = pAcc ? D.join(pAcc, pHit.value, ctx.typeDB) : pHit.value;
            }
            if (!pHit.found || pHit.anyMissedBuiltin) {
              const pVal = D.withProtoPath(D.objectRef(pid, protoRefTypeName(state, pid), loc), ['__proto__']);
              pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
            }
          }
          if (cell.protoUnknown) {
            const defP = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']);
            pAcc = pAcc ? D.join(pAcc, defP, ctx.typeDB) : defP;
            pAcc = D.join(pAcc, unknownProtoVal(), ctx.typeDB);
          }
          return withOwnDefinedProtoCw(pAcc);
        }
        if (cell && cell.protoUnknown) {
          const defP = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']);
          return withOwnDefinedProtoCw(D.join(defP, unknownProtoVal(), ctx.typeDB));
        }
        if (typeof obj.objId === 'string' && obj.objId.startsWith('builtin:')) {
          const bp = intrinsicDefaultParentId(ctx.typeDB, obj.objId);
          if (bp === null) return withOwnDefinedProtoCw(D.concrete(null, 'null', loc));
          if (typeof bp === 'string') {
            return withOwnDefinedProtoCw(D.withProtoPath(D.objectRef(bp, bp === 'builtin:Function.prototype' ? 'Function' : 'Object', loc), ['__proto__']));
          }
          return withOwnDefinedProtoCw(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']));
        }
        if (cell) {
          return withOwnDefinedProtoCw(D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), ['__proto__']));
        }
      }
      // A member added to a class's prototype object after the class was
      // declared overrides the class-body method copied onto instances.
      const protoCells = classPrototypeCells(state, cell);
      if (protoCells.length > 0 && !(cell.fields && cell.fields[instr.propName] !== undefined &&
          !(cell.nonEnum && cell.nonEnum.has(instr.propName)))) {
        for (let pi = 0; pi < protoCells.length; pi++) {
          const pf = protoCells[pi].fields;
          if (pf && pf[instr.propName] !== undefined) return pf[instr.propName];
        }
      }
      const propAbsentOwn = !!(cell && cell.absentOwn && cell.absentOwn.has(instr.propName));
      const lookupAfterOwn = (skipOwnNumericSummary, skipAnyForProto) => {
        // `C.prototype` of a class, and class-body members read through it.
        if (cell && cell.kind === 'Class' && instr.propName === 'prototype') {
          return D.objectRef(obj.objId + CLASS_PROTO_SUFFIX, 'Object', loc);
        }
        const viaClassBody = classBodyMember(state, obj.objId, instr.propName, 'protoFields');
        if (viaClassBody !== undefined) return viaClassBody;
        const isNumericPropName = /^\d+$/.test(instr.propName);
        const anyVal = D.cellMeta(cell, 'any');
        // ECMA-262 §10.1.8.1 (OrdinaryGet) + §10.4.5.4 (TypedArray.[[Get]]):
        // Own array/TypedArray numeric elements are consulted BEFORE `[[Prototype]]`.
        // In-bounds dense elements shadow `Object.prototype` completely; TypedArray
        // canonical numeric indices NEVER delegate to `[[Prototype]]`; potentially
        // out-of-bounds plain Array indices join own elements with prototype lookup.
        if (!skipAnyForProto && !propAbsentOwn && cell &&
            (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray') &&
            isNumericPropName && (!skipOwnNumericSummary || !!D.cellMeta(cell, 'widened'))) {
          let taAny = anyVal;
          if (cell.kind === 'TypedArray' &&
              cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
            const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
            const bAny = bc && bc.kind === 'ArrayBuffer' ? D.cellMeta(bc, 'any') : null;
            if (bAny) taAny = taAny ? D.join(taAny, bAny) : bAny;
          }
          if (taAny) {
            const numIdx = Number(instr.propName);
            const lenV = cell.fields ? cell.fields.length : null;
            const definitelyInBounds = !D.cellMeta(cell, 'hasDeletedProp') &&
              !D.cellMeta(cell, 'hasHoles') && (
                (!!instr.keyInBounds && cell.kind === 'Array') ||
                !!(lenV && (
                  (lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' && numIdx < lenV.value) ||
                  (lenV.kind === D.V.INTERVAL && typeof lenV.lo === 'number' && numIdx < lenV.lo)
                ))
              );
            if (definitelyInBounds) return taAny;
            if (cell.kind === 'TypedArray') return D.join(taAny, D.concrete(undefined, undefined, loc));
            const protoFb = lookupAfterOwn(true, true);
            return protoFb && protoFb.kind !== D.V.BOTTOM
              ? D.join(taAny, protoFb, ctx.typeDB)
              : D.join(taAny, D.concrete(undefined, undefined, loc));
          }
        }
        // ECMA-262 §10.4.5.4: numeric index reads on a TypedArray never walk `[[Prototype]]`.
        const skipProtoForTypedArray = !!(cell && cell.kind === 'TypedArray' && isNumericPropName);
        // Walk live `cell.proto` / `cell.protos` prototype DAG (`Object.create(p)`,
        // `new UserCtor()`, `Object.setPrototypeOf(o, p)`) before built-in prototype methods.
        // `builtin:Object.prototype` has `proto: null` (top of the prototype chain),
        // yet its own built-in `Object.prototype.*` methods still resolve via TypeDB.
        let endsAtNullProto = !!(cell && cell.nullProto && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype');
        const fieldProtos = cell ? D.cellProtos(cell) : [];
        let protoFoundVal = null;
        if (cell && !skipProtoForTypedArray && !endsAtNullProto && fieldProtos.length > 0) {
          const protoHit = lookupInProtoChain(state, fieldProtos, instr.propName, 'fields', ctx, loc);
          if (protoHit.found) {
            if (!protoHit.anyMissedBuiltin && !cell.protoUnknown) {
              let combined = protoHit.value;
              if (!propAbsentOwn) {
                const ownCw = D.cellMeta(cell, 'computedWrite');
                if (ownCw && ownCw.kind !== D.V.BOTTOM &&
                    typeof instr.propName === 'string' && instr.propName.length > 0) {
                  const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
                  if (!(omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
                        omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1)) {
                    const effOwnCw = resolveComputedWriteForProp(cell, ownCw, instr.propName, loc);
                    if (effOwnCw) combined = D.join(combined, effOwnCw, ctx.typeDB);
                  }
                }
                const ownOs = D.cellMeta(cell, 'opaqueSource');
                if (ownOs && typeof instr.propName === 'string' && instr.propName.length > 0) {
                  const osVal = propLookupForVariant(ctx, state, ownOs, instr, loc);
                  if (osVal && osVal.kind !== D.V.BOTTOM) {
                    const tos = (ownOs._via && ownOs._via.length > 0) ? attachViaIfFlowCarrier(osVal, ownOs._via) : osVal;
                    combined = D.join(combined, tos, ctx.typeDB);
                  }
                }
              }
              return combined;
            }
            protoFoundVal = protoHit.value;
          }
          if (protoHit.endsAtNull && !cell.protoUnknown && obj.objId !== 'builtin:Object.prototype') endsAtNullProto = true;
        }
        const finishAfterCustomProto = () => {
        // The built-in type whose prototype this object inherits from.
        const db = ctx.typeDB;
        const isClassCell = !!(cell && cell.kind === 'Class');
        const builtinType = isClassCell ? 'Function'
          : ((cell && cell.builtinBase) ? cell.builtinBase
            : (((cell && cell.kind === 'Array') || obj.typeName === 'Array') ? 'Array'
              : ((obj.typeName && dbType(db, obj.typeName)) ? obj.typeName
                : ((cell && cell.kind && cell.kind !== 'object' && dbType(db, cell.kind)) ? cell.kind : 'Object'))));
        if (!skipProtoForTypedArray && !endsAtNullProto) {
          const userDef = lookupUserBuiltinProto(ctx, state, builtinType, instr.propName, undefined, loc);
          if (userDef !== undefined) {
            // Preserve own `computedWrite` / `opaqueSource` alongside inherited
            // `Object.prototype` properties per ECMA-262 §10.1.8.1 (an own write
            // may shadow the polluted prototype property).
            let combined = userDef;
            if (!propAbsentOwn && cell) {
              const ownCw = D.cellMeta(cell, 'computedWrite');
              if (ownCw && ownCw.kind !== D.V.BOTTOM &&
                  typeof instr.propName === 'string' && instr.propName.length > 0) {
                const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
                if (!(omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
                      omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1)) {
                  const effOwnCw = resolveComputedWriteForProp(cell, ownCw, instr.propName, loc);
                  if (effOwnCw) combined = D.join(combined, effOwnCw, db);
                }
              }
              const ownOs = D.cellMeta(cell, 'opaqueSource');
              if (ownOs && typeof instr.propName === 'string' && instr.propName.length > 0) {
                const osVal = propLookupForVariant(ctx, state, ownOs, instr, loc);
                if (osVal && osVal.kind !== D.V.BOTTOM) {
                  const tos = (ownOs._via && ownOs._via.length > 0) ? attachViaIfFlowCarrier(osVal, ownOs._via) : osVal;
                  combined = D.join(combined, tos, db);
                }
              }
            }
            return combined;
          }
        }
        // Static members a class inherits from a built-in parent
        // (`class Q extends Array {}; Q.from(x)`, `class P extends Promise {}; P.resolve(v)`).
        if (isClassCell) {
          const seenCls = new Set([obj.objId]);
          let parent = D.cellMeta(cell, 'parent') || null;
          while (parent && parent.kind === D.V.OBJECT && parent.objId && !seenCls.has(parent.objId)) {
            seenCls.add(parent.objId);
            const pc = D.overlayGet(state.heap, parent.objId);
            parent = D.cellMeta(pc, 'parent') || null;
          }
          if (parent && parent.kind !== D.V.OBJECT && parent.kind !== D.V.BOTTOM &&
              TDB.builtinNameOf(db, parent)) {
            const inherited = propLookupForVariant(ctx, state, parent, instr, loc);
            if (inherited && !inherited.unknownMemberOf &&
                !(inherited.kind === D.V.CONCRETE && inherited.value === undefined)) {
              return inherited;
            }
          }
        }
        // ECMA-262 §22.2.6: RegExp.prototype accessor getters (`source`, `flags`,
        // `global`, `ignoreCase`, `multiline`, `dotAll`, `unicode`, `unicodeSets`,
        // `sticky`, `hasIndices`) read internal slots of stateful RegExp cells
        // before falling back to generic opaque TypeDB `RegExp` properties.
        if (!propAbsentOwn && cell && cell.kind === 'RegExp') {
          const reMeta = D.cellMeta(cell, 'regexVal');
          if (reMeta && reMeta.kind === D.V.CONCRETE && reMeta.value && typeof reMeta.value === 'object') {
            const rpCell = state && state.heap ? D.overlayGet(state.heap, 'builtin:RegExp.prototype') : null;
            const rpTampered = !!(rpCell && (
              (rpCell.fields && hasOwn(rpCell.fields, instr.propName)) ||
              (rpCell.getters && hasOwn(rpCell.getters, instr.propName)) ||
              D.cellMeta(rpCell, 'computedWrite')
            ));
            if (!rpTampered) {
              const reProp = concreteRegExpProp(reMeta, instr.propName, loc);
              if (reProp) return reProp;
            }
          }
        }
        // If the heap object carries a known non-plain TypeDB type
        // (e.g. a host instance subclass), consult the TypeDB before
        // falling back to `undefined`.
        if (db && obj.typeName && obj.typeName !== 'Object' && obj.typeName !== 'Array' &&
            !(obj.objId === 'builtin:String.prototype' && instr.propName === 'length') &&
            !(obj.objId === 'builtin:Function.prototype' && (instr.propName === 'length' || instr.propName === 'name')) &&
            dbType(db, obj.typeName)) {
          const desc = TDB.lookupProp(db, obj.typeName, instr.propName);
          if (desc) {
            const cellDom = cell ? D.cellMeta(cell, 'domCell') : null;
            const cellDomId = (cellDom && cellDom.kind === D.V.CONCRETE && typeof cellDom.value === 'string')
              ? cellDom.value : (obj.domCell || null);
            let hostProxy = D.opaque(obj.assumptionIds || [], obj.typeName, loc, obj.labels);
            if (cellDomId) hostProxy = D.withDomCell(hostProxy, cellDomId);
            return propLookupForVariant(ctx, state, hostProxy, instr, loc);
          }
          const mdesc = TDB.lookupMethod(db, obj.typeName, instr.propName);
          if (mdesc) {
            return D.boundMethod(obj.typeName, instr.propName, loc, obj.labels, obj.assumptionIds);
          }
        }
        if (!propAbsentOwn && cell && D.cellMeta(cell, 'urlParamsBacked') &&
            typeof instr.propName === 'string' && instr.propName.length > 0 &&
            instr.propName !== '__proto__') {
          const paramName = instr.propName;
          const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
          const assumption = ctx.assumptions.raise(
            REASONS.ATTACKER_INPUT,
            'Object.fromEntries(URLSearchParams).' + paramName + ' reads attacker-controlled query parameter',
            loc,
            { affects: paramName, chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(assumption.id);
          recordSourceDelivery(ctx, 'url', 'location-search', assumption.id, paramName);
          const sym = allocSourceSym(
            ctx, 'url', loc, 'URLSearchParams.get:' + paramName, 'String', 'page',
            { delivery: 'location-search', queryParam: paramName, typeName: 'URLSearchParams', prop: 'get' }
          );
          return D.withFormula(D.opaque(chainIds, 'String', loc, ['url']), sym);
        }
        const opaqueSrc = !propAbsentOwn ? D.cellMeta(cell, 'opaqueSource') : null;
        if (opaqueSrc && typeof instr.propName === 'string' && instr.propName.length > 0) {
          const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
          if (omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
              omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1) {
            return D.concrete(undefined, undefined, loc);
          }
          // Unwrap opaqueSource chains iteratively with a visited objId set so
          // loop-merged `{ ...o }` self-cycles never recurse infinitely.
          const seenOpaque = new Set([obj.objId]);
          const opStack = D.disjunctVariants(opaqueSrc).slice().reverse();
          let opJoined = null;
          while (opStack.length > 0) {
            const curSrc = opStack.pop();
            if (!curSrc || curSrc.kind === D.V.BOTTOM) continue;
            if (curSrc.kind === D.V.OBJECT && curSrc.objId) {
              if (seenOpaque.has(curSrc.objId)) continue;
              seenOpaque.add(curSrc.objId);
              const sc = D.overlayGet(state.heap, curSrc.objId);
              const nextOs = D.cellMeta(sc, 'opaqueSource');
              if (nextOs && (!sc || !sc.fields || !hasOwn(sc.fields, instr.propName))) {
                const nv = D.disjunctVariants(nextOs);
                for (let ni = nv.length - 1; ni >= 0; ni--) opStack.push(nv[ni]);
                continue;
              }
            }
            const v = propLookupForVariant(ctx, state, curSrc, instr, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              const tv = (curSrc._via && curSrc._via.length > 0) ? attachViaIfFlowCarrier(v, curSrc._via) : v;
              opJoined = opJoined ? D.join(opJoined, tv) : tv;
            }
          }
          return opJoined || D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
        }
        // Standard prototype method lookup via TypeDB (`Object.prototype.*`,
        // `Array.prototype.*` inheriting from `Object` via `extends`), skipped
        // for null-prototype objects (`Object.create(null)`).
        if (!endsAtNullProto && db) {
          const isArr = !!((cell && cell.kind === 'Array') || obj.typeName === 'Array');
          if (isArr && TDB.lookupMethod(db, 'Array', instr.propName)) {
            const owner = (dbType(db, 'Array') && dbType(db, 'Array').methods &&
              hasOwn(dbType(db, 'Array').methods, instr.propName)) ? 'Array' : 'Object';
            return D.boundMethod(owner, instr.propName, loc, obj.labels, obj.assumptionIds);
          }
          if (TDB.lookupMethod(db, 'Object', instr.propName)) {
            return D.boundMethod('Object', instr.propName, loc, obj.labels, obj.assumptionIds);
          }
          // Members of the built-in base the object inherits from
          // (`class Q extends Array`, class constructors → Function,
          // `class MyEl extends HTMLElement`).
          if (builtinType !== 'Object' && builtinType !== 'Array' && builtinType !== obj.typeName &&
              !(obj.objId === 'builtin:String.prototype' && instr.propName === 'length') &&
              !(obj.objId === 'builtin:Function.prototype' && (instr.propName === 'length' || instr.propName === 'name'))) {
            const bdesc = TDB.lookupProp(db, builtinType, instr.propName);
            if (bdesc) {
              const cellDom = cell ? D.cellMeta(cell, 'domCell') : null;
              const cellDomId = (cellDom && cellDom.kind === D.V.CONCRETE && typeof cellDom.value === 'string')
                ? cellDom.value : (obj.domCell || null);
              if (cellDomId) {
                const hostProxy = D.withDomCell(
                  D.opaque(obj.assumptionIds || [], builtinType, loc, obj.labels),
                  cellDomId
                );
                return propLookupForVariant(ctx, state, hostProxy, instr, loc);
              }
              return D.opaque(obj.assumptionIds || [], bdesc.readType || null, loc, obj.labels);
            }
            if (TDB.lookupMethod(db, builtinType, instr.propName)) {
              return D.boundMethod(builtinType, instr.propName, loc, obj.labels, obj.assumptionIds);
            }
          }
        }
        let absentOwnFallback = null;
        if (!endsAtNullProto && instr.propName === 'constructor') {
          if (obj.objId === 'builtin:Generator.prototype') {
            return D.objectRef('builtin:GeneratorFunction.prototype', 'GeneratorFunction', loc);
          }
          if (obj.objId === 'builtin:AsyncGenerator.prototype') {
            return D.objectRef('builtin:AsyncGeneratorFunction.prototype', 'AsyncGeneratorFunction', loc);
          }
          const selfBuiltinProto = typeof obj.objId === 'string'
            ? /^builtin:([^.]+)\.prototype$/.exec(obj.objId) : null;
          // Instance of a user class: the class object itself.
          if (cell && Array.isArray(cell.classChain) && cell.classChain.length > 0) {
            const clsId = cell.classChain[cell.classChain.length - 1];
            const clsCell = D.overlayGetStruct(state.heap, clsId);
            absentOwnFallback = D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc);
          } else if (selfBuiltinProto) {
            const selfCtor = builtinCtorValue(ctx, selfBuiltinProto[1], loc);
            if (selfCtor) absentOwnFallback = D.withProtoPath(selfCtor, ['constructor']);
          } else if (typeof obj.objId === 'string' && obj.objId.endsWith(':proto')) {
            const ctorDeleted = !!(cell && ((cell.deleted && cell.deleted.has('constructor')) || D.cellMeta(cell, 'hasDeletedProp')));
            if (!ctorDeleted) {
              const imp = cell ? D.cellMeta(cell, 'implicitCtor') : null;
              if (imp && imp.kind !== D.V.BOTTOM) {
                absentOwnFallback = imp;
              } else if (obj.objId.startsWith('O:cls:')) {
                const clsId = obj.objId.slice(0, -6);
                const clsCell = state.heap ? D.overlayGetStruct(state.heap, clsId) : null;
                absentOwnFallback = D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc);
              }
            }
          }
          if (!absentOwnFallback) {
            // Walk the explicit prototype chain per ECMA-262 §10.1.8 + §10.2.5:
            // only a user constructor's `:proto` object (which carries an
            // implicit own `constructor`) or an unknown/opaque prototype yields
            // an untracked constructor; plain objects (`{}`, `Object.create(p)`)
            // inherit the `constructor` of the built-in prototype(s) they reach.
            let hasUserCtorProto = false;
            const reachedBuiltinTypes = new Set();
            const opaqueProtoCtors = [];
            let mayReachDefault = !cell || (D.cellProtoIds(cell).length === 0 && !cell.protoUnknown);
            let mayReachNull = false;
            if (cell) {
              const lookupProtoOpaqueCtor = (poVal) => {
                const visited = instr._protoVisited ? new Set(instr._protoVisited) : new Set();
                visited.add(obj.objId);
                const subInstr = Object.assign({}, instr, { _protoVisited: visited });
                for (const pv of D.disjunctVariants(poVal)) {
                  if (!pv || pv.kind === D.V.BOTTOM) continue;
                  if (pv.kind === D.V.CONCRETE && pv.value === null) { mayReachNull = true; continue; }
                  if (pv.kind === D.V.OBJECT && pv.objId && visited.has(pv.objId)) continue;
                  const poCtor = propLookupForVariant(ctx, state, pv, subInstr, loc);
                  if (poCtor && poCtor.kind !== D.V.BOTTOM) opaqueProtoCtors.push(poCtor);
                }
              };
              if (cell.protoUnknown) {
                const cpo = D.cellMeta(cell, 'protoOpaque');
                if (cpo && cpo.kind !== D.V.BOTTOM) {
                  lookupProtoOpaqueCtor(cpo);
                } else {
                  hasUserCtorProto = true;
                }
              }
              if (!hasUserCtorProto) {
                const pSeen = new Set([obj.objId]);
                const rawProtos = D.cellProtos(cell);
                const pQueue = [];
                for (let pi = 0; pi < rawProtos.length; pi++) {
                  if (rawProtos[pi] === null) mayReachNull = true;
                  else if (typeof rawProtos[pi] === 'string') pQueue.push(rawProtos[pi]);
                }
                for (let pi = 0; pi < pQueue.length; pi++) {
                  const pid = pQueue[pi];
                  if (pSeen.has(pid)) continue;
                  pSeen.add(pid);
                  if (pid.startsWith('builtin:')) {
                    const m = /^builtin:([^.]+)\.prototype$/.exec(pid);
                    if (m) reachedBuiltinTypes.add(m[1]);
                    else hasUserCtorProto = true;
                    continue;
                  }
                  if (pid.endsWith(':proto')) {
                    const pcProto = state.heap ? D.overlayGetField(state.heap, pid, 'constructor') : null;
                    if (pcProto && pcProto.fields && hasOwn(pcProto.fields, 'constructor') &&
                        !(pcProto.maybeAbsentFields && pcProto.maybeAbsentFields.has('constructor'))) {
                      continue;
                    }
                    const ctorDeleted = !!(pcProto && ((pcProto.deleted && pcProto.deleted.has('constructor')) || D.cellMeta(pcProto, 'hasDeletedProp')));
                    if (!ctorDeleted) {
                      const imp = pcProto ? D.cellMeta(pcProto, 'implicitCtor') : null;
                      if (imp && imp.kind !== D.V.BOTTOM) {
                        opaqueProtoCtors.push(imp);
                        if (D.cellMeta(pcProto, 'opaqueSource') || D.cellMeta(pcProto, 'any')) {
                          hasUserCtorProto = true; break;
                        }
                        continue;
                      }
                      if (pid.startsWith('O:cls:')) {
                        const clsId = pid.slice(0, -6);
                        const clsCell = state.heap ? D.overlayGetStruct(state.heap, clsId) : null;
                        opaqueProtoCtors.push(
                          D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc)
                        );
                        continue;
                      }
                      hasUserCtorProto = true; break;
                    }
                    if (!pcProto) { reachedBuiltinTypes.add('Object'); continue; }
                  }
                  const pc = state.heap ? D.overlayGetField(state.heap, pid, 'constructor') : null;
                  if (!pc) {
                    hasUserCtorProto = true; break;
                  }
                  if (pc.fields && hasOwn(pc.fields, 'constructor') &&
                      !(pc.maybeAbsentFields && pc.maybeAbsentFields.has('constructor'))) {
                    // ECMA-262 §10.1.8.1: a definite own `constructor` on `pc`
                    // was already returned by `lookupInProtoChain` and stops
                    // further delegation along this prototype branch.
                    continue;
                  }
                  // On Array/TypedArray/Arguments cells, `meta.any` tracks only
                  // numeric index elements, never string property `"constructor"`.
                  const isArrLikeProto = pc.kind === 'Array' || pc.kind === 'TypedArray' || pc.kind === 'Arguments';
                  const pcOs = D.cellMeta(pc, 'opaqueSource');
                  if (pcOs && pcOs.kind !== D.V.BOTTOM) {
                    lookupProtoOpaqueCtor(pcOs);
                  }
                  const pcAny = !isArrLikeProto ? D.cellMeta(pc, 'any') : null;
                  if (pcAny && pcAny.kind !== D.V.BOTTOM) {
                    opaqueProtoCtors.push(pcAny);
                  }
                  if (Array.isArray(pc.classChain) && pc.classChain.length > 0) {
                    const clsId = pc.classChain[pc.classChain.length - 1];
                    const clsCell = D.overlayGetStruct(state.heap, clsId);
                    opaqueProtoCtors.push(
                      D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc)
                    );
                    continue;
                  }
                  if (pc.protoUnknown) {
                    const pcpo = D.cellMeta(pc, 'protoOpaque');
                    if (pcpo && pcpo.kind !== D.V.BOTTOM) {
                      lookupProtoOpaqueCtor(pcpo);
                    } else {
                      hasUserCtorProto = true; break;
                    }
                  }
                  const nextRaw = D.cellProtos(pc);
                  if (nextRaw.length === 0) {
                    if (pc.nullProto) {
                      mayReachNull = true;
                    } else if (!pc.protoUnknown) {
                      // ECMA-262 §10.1.8.1: a prototype cell without explicit
                      // `protos` delegates to its own intrinsic prototype (e.g.
                      // `Array.prototype` for an Array cell), not the receiver's.
                      const pcBuiltin = (pc.kind === 'Class' || pc.kind === 'Function') ? 'Function'
                        : (pc.builtinBase ? pc.builtinBase
                          : (pc.kind === 'Array' ? 'Array'
                            : ((pc.kind && pc.kind !== 'object' && db && dbType(db, pc.kind)) ? pc.kind : 'Object')));
                      reachedBuiltinTypes.add(pcBuiltin);
                    }
                  } else {
                    for (let npi = 0; npi < nextRaw.length; npi++) {
                      const np = nextRaw[npi];
                      if (np === null) mayReachNull = true;
                      else if (typeof np === 'string' && !pSeen.has(np)) pQueue.push(np);
                    }
                  }
                }
              }
            }
            if (hasUserCtorProto) {
              absentOwnFallback = unknownBuiltinMember(obj, builtinType, instr.propName, loc);
            } else {
              if (mayReachDefault || (reachedBuiltinTypes.size === 0 && opaqueProtoCtors.length === 0 && !mayReachNull)) {
                reachedBuiltinTypes.add(builtinType);
              }
              const ctorParts = opaqueProtoCtors.slice();
              for (const bt of reachedBuiltinTypes) {
                const cv = builtinCtorValue(ctx, bt, loc);
                if (cv) ctorParts.push(D.withProtoPath(cv, ['constructor']));
                else ctorParts.push(unknownBuiltinMember(obj, bt, instr.propName, loc));
                const bp = state && state.heap ? D.overlayGetStruct(state.heap, builtinProtoId(bt)) : null;
                const bpCw = bp ? resolveComputedWriteForProp(bp, D.cellMeta(bp, 'computedWrite'), 'constructor', loc) : null;
                if (bpCw && bpCw.kind !== D.V.BOTTOM) {
                  ctorParts.push(tagProtoPollutionRead(ctx, bpCw, builtinProtoId(bt), 'constructor', loc));
                }
              }
              if (mayReachNull) ctorParts.push(D.concrete(undefined, undefined, loc));
              absentOwnFallback = ctorParts.length > 0
                ? D.joinMany(ctorParts, db)
                : unknownBuiltinMember(obj, builtinType, instr.propName, loc);
            }
          }
        }
        // ECMA-262 §23.1.3 / §22.1.3 / §20.2.3: intrinsic own data properties on
        // `%Array.prototype%` (an Array exotic object with own non-configurable
        // `length: 0`, §10.4.2.4), `%String.prototype%` (a String exotic object
        // with non-writable, non-configurable `length: 0`), and
        // `%Function.prototype%` (built-in function with configurable `length: 0`,
        // `name: ""`).
        if (obj.objId === 'builtin:String.prototype' && instr.propName === 'length') {
          return D.concrete(0, 'number', loc);
        }
        if (obj.objId === 'builtin:Array.prototype' && instr.propName === 'length') {
          const cwLen = (!propAbsentOwn && cell) ? D.cellMeta(cell, 'computedWrite') : null;
          const cwMayHitLen = !!(cwLen && cwLen.kind !== D.V.BOTTOM &&
            cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), 'length'));
          const hasMutatedElems = !!(cwMayHitLen || (cell && (
            D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
            (cell.fields && Object.keys(cell.fields).some(k => /^\d+$/.test(k)))
          )));
          return hasMutatedElems
            ? D.interval(0, 0xFFFFFFFF, loc, cwMayHitLen ? cwLen.labels : undefined, true)
            : D.concrete(0, 'number', loc);
        }
        if (obj.objId === 'builtin:Function.prototype' && !propAbsentOwn) {
          const hasDel = !!(cell && D.cellMeta(cell, 'hasDeletedProp'));
          if (instr.propName === 'length') {
            absentOwnFallback = hasDel
              ? D.join(D.concrete(0, 'number', loc), D.concrete(undefined, undefined, loc))
              : D.concrete(0, 'number', loc);
          } else if (instr.propName === 'name') {
            absentOwnFallback = hasDel
              ? D.join(D.concrete('', 'string', loc), D.concrete(undefined, undefined, loc))
              : D.concrete('', 'string', loc);
          }
        }
        const isTrackedPlainCell = !!(cell &&
          (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array' ||
           cell.kind === 'Boolean' || cell.kind === 'Number' ||
           (cell.kind === 'String' && !/^\d+$/.test(instr.propName))) &&
          !cell.isDomCell && !cell.builtinBase &&
          !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'urlParamsBacked') &&
          (((cell.kind === 'Array' || cell.kind === 'String') && !/^\d+$/.test(instr.propName)) || !D.cellMeta(cell, 'widened')));
        const computedW = (!propAbsentOwn && cell) ? D.cellMeta(cell, 'computedWrite') : null;
        if (computedW && computedW.kind !== D.V.BOTTOM &&
            typeof instr.propName === 'string' && instr.propName.length > 0) {
          const omitVal = !D.cellMeta(cell, 'protoOpaque') ? D.cellMeta(cell, 'restOmit') : null;
          if (!(omitVal && omitVal.kind === D.V.CONCRETE && typeof omitVal.value === 'string' &&
                omitVal.value.indexOf('\0' + instr.propName + '\0') !== -1)) {
            const effCw = resolveComputedWriteForProp(cell, computedW, instr.propName, loc);
            if (effCw) {
              let cwOut = D.join(effCw, absentOwnFallback || D.concrete(undefined, undefined, loc));
              if (!isTrackedPlainCell && obj.labels && obj.labels.size > 0 && instr.propName !== 'constructor') {
                cwOut = D.join(cwOut, D.opaque(obj.assumptionIds || [], null, loc, obj.labels));
              }
              return cwOut;
            }
          }
        }
        // ECMA-262 §10.1.8: when no own `constructor` or matching computedWrite
        // exists on a heap cell, `.constructor` resolves strictly via its
        // `[[Prototype]]` chain (`absentOwnFallback`), even when the ObjectRef
        // itself carries taint labels (e.g. `new Array(taintedLen)` or recursive
        // summary materialization).
        if (absentOwnFallback) return absentOwnFallback;
        // Boxed primitive wrappers (`Object(prim)` / `new String/Number/Boolean`)
        // carry taint on the wrapper for their boxed primitive value, never on
        // arbitrary absent properties.
        if (cell && (cell.kind === 'String' || cell.kind === 'Number' || cell.kind === 'Boolean')) {
          if (!propAbsentOwn && cell.kind === 'String' && /^\d+$/.test(instr.propName)) {
            const bp = D.cellMeta(cell, 'primitiveValue');
            if (bp && bp.kind === D.V.CONCRETE && typeof bp.value === 'string') {
              const idx = Number(instr.propName);
              return idx < bp.value.length
                ? D.concrete(bp.value[idx], 'string', loc, bp.labels)
                : D.concrete(undefined, undefined, loc);
            }
            const anyStr = D.cellMeta(cell, 'any');
            if (anyStr && anyStr.kind !== D.V.BOTTOM) {
              return D.join(anyStr, D.concrete(undefined, undefined, loc));
            }
            if (bp && bp.kind !== D.V.BOTTOM) {
              return D.join(
                D.opaque(bp.assumptionIds || [], 'String', loc, bp.labels),
                D.concrete(undefined, undefined, loc)
              );
            }
          }
          return D.concrete(undefined, undefined, loc);
        }
        // An element index of an array / typed array. When the array's
        // length is exact, a missing index is a hole. When it is not (the
        // array was built in a loop, filtered by an undecidable predicate,
        // widened), the elements are only known as a set: any index may
        // hold any of them. When looking up the absent fallback of an
        // explicitly modelled own index on a non-widened array (e.g.
        // symbolic `split`), absence falls through to `undefined` rather
        // than smearing unrelated indices into this slot.
        if (!propAbsentOwn && cell && cell.builtinBase === 'String' && /^\d+$/.test(instr.propName)) {
          const bp = D.cellMeta(cell, 'primitiveValue');
          if (bp && bp.kind === D.V.CONCRETE && typeof bp.value === 'string') {
            const idx = Number(instr.propName);
            return idx < bp.value.length
              ? D.concrete(bp.value[idx], 'string', loc, bp.labels)
              : D.concrete(undefined, undefined, loc);
          }
          if (bp && bp.kind !== D.V.BOTTOM) {
            return D.join(
              D.opaque(bp.assumptionIds || [], 'String', loc, bp.labels),
              D.concrete(undefined, undefined, loc)
            );
          }
        }
        if (!propAbsentOwn && cell && (cell.kind === 'Array' || cell.kind === 'TypedArray') && /^\d+$/.test(instr.propName)) {
          const lenV = cell.fields ? cell.fields.length : null;
          const exactLen = !!(lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number');
          const isWidened = !!D.cellMeta(cell, 'widened');
          if (!skipAnyForProto && cell.fields && (!exactLen || isWidened)) {
            let any = (!skipOwnNumericSummary || isWidened) ? (anyVal || null) : null;
            if (!skipOwnNumericSummary || isWidened) {
              for (const k in cell.fields) {
                if (/^\d+$/.test(k)) any = any ? D.join(any, cell.fields[k]) : cell.fields[k];
              }
            }
            if (any) {
              if (obj.labels && obj.labels.size > 0) any = D.withLabels(any, obj.labels);
              return D.join(any, D.concrete(undefined, undefined, loc));
            }
          }
          if (obj.labels && obj.labels.size > 0) {
            return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
          }
          return D.concrete(undefined, undefined, loc);
        }
        if (cell && cell.kind === 'Array' && !/^\d+$/.test(instr.propName) &&
            isClosedShapeCell(ctx, state, obj, cell, instr.propName)) {
          return D.concrete(undefined, undefined, loc);
        }
        if (!isTrackedPlainCell && obj.labels && obj.labels.size > 0) {
          return D.opaque(obj.assumptionIds || [], null, loc, obj.labels);
        }
        if (endsAtNullProto) return D.concrete(undefined, undefined, loc);
        // ECMA-262 §27.5.2 / §27.6.2: intrinsic `.prototype` links on
        // `%GeneratorFunction.prototype%` and `%AsyncGeneratorFunction.prototype%`
        // (and `%GeneratorPrototype%` / `%AsyncGeneratorPrototype%` methods).
        if (obj.objId === 'builtin:GeneratorFunction.prototype' && instr.propName === 'prototype') {
          return D.objectRef('builtin:Generator.prototype', 'Object', loc);
        }
        if (obj.objId === 'builtin:AsyncGeneratorFunction.prototype' && instr.propName === 'prototype') {
          return D.objectRef('builtin:AsyncGenerator.prototype', 'Object', loc);
        }
        if ((obj.objId === 'builtin:Generator.prototype' || obj.objId === 'builtin:AsyncGenerator.prototype') &&
            (instr.propName === 'next' || instr.propName === 'return' || instr.propName === 'throw')) {
          return D.boundMethod('Generator', instr.propName, loc, obj.labels, obj.assumptionIds);
        }
        // No cell at all: an object the engine never saw initialised
        // (an empty prototype object, a lazily created function cell).
        if (!cell) return D.concrete(undefined, undefined, loc);
        if (isClassCell || isClosedShapeCell(ctx, state, obj, cell, instr.propName)) {
          return D.concrete(undefined, undefined, loc);
        }
        // ECMA-262 §10.1.8.1 (OrdinaryGet): when a plain ordinary Object/Array
        // cell fails `isClosedShapeCell` only because its [[Prototype]] chain
        // includes a bounded `protoOpaque` (e.g. `Object.create(Object.getPrototypeOf(x))`)
        // or a standard built-in prototype (`String.prototype`, `Number.prototype`,
        // `Boolean.prototype`, `Array.prototype`, `Function.prototype`, `Object.prototype`),
        // resolve the property directly against those prototypes so taint labels,
        // `jsonDecoded`/`jsonOrProto` closure, and absent-property `undefined`
        // are preserved rather than widening to an untagged `unknownBuiltinMember`.
        const isPlainObjOrArr = (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') &&
          !cell.builtinBase &&
          !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'urlParamsBacked') &&
          (cell.kind === 'Array' || !D.cellMeta(cell, 'any')) &&
          (!obj.typeName || obj.typeName === 'Object' || (cell.kind === 'Array' && obj.typeName === 'Array') || !dbType(db, obj.typeName)) &&
          (!cell.typeName || cell.typeName === 'Object' || (cell.kind === 'Array' && cell.typeName === 'Array') || !dbType(db, cell.typeName));
        if (isPlainObjOrArr && !(instr._protoVisited && instr._protoVisited.has(obj.objId))) {
          const visitedSet = instr._protoVisited ? new Set(instr._protoVisited) : new Set();
          visitedSet.add(obj.objId);
          const subInstr = Object.assign({}, instr, { _protoVisited: visitedSet });
          const protoParts = [];
          const pSeen = new Set([obj.objId]);
          const pWork = [];
          let allProtoClosed = true;
          let anyNullOrClosedMiss = false;
          const enqueueProtos = (c) => {
            if (c.protoUnknown) {
              const po = D.cellMeta(c, 'protoOpaque');
              if (!po || po.kind === D.V.BOTTOM) { allProtoClosed = false; return; }
              const pvs = D.disjunctVariants(po);
              for (let pi = 0; pi < pvs.length; pi++) {
                const pv = pvs[pi];
                if (!pv || pv.kind === D.V.BOTTOM) continue;
                if (pv.kind === D.V.CONCRETE && (pv.value === null || pv.value === undefined)) {
                  anyNullOrClosedMiss = true;
                  continue;
                }
                if (pv.kind === D.V.OBJECT && pv.objId && visitedSet.has(pv.objId)) continue;
                const pvRes = propLookupForVariant(ctx, state, pv, subInstr, loc);
                if (pvRes && pvRes.kind !== D.V.BOTTOM) protoParts.push(pvRes);
              }
            }
            const ps = D.cellProtos(c);
            if (ps.length === 0) {
              if (c.nullProto) anyNullOrClosedMiss = true;
              else if (!c.protoUnknown) pWork.push(c.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
              return;
            }
            for (let pi = 0; pi < ps.length; pi++) {
              const np = ps[pi];
              if (np === null) anyNullOrClosedMiss = true;
              else if (typeof np === 'string' && !pSeen.has(np)) { pSeen.add(np); pWork.push(np); }
            }
          };
          enqueueProtos(cell);
          while (allProtoClosed && pWork.length > 0) {
            const pid = pWork.pop();
            if (pid.startsWith('builtin:')) {
              const bpName = pid.endsWith('.prototype') ? pid.slice('builtin:'.length, -'.prototype'.length) : null;
              if (!bpName || !dbType(db, bpName)) { allProtoClosed = false; break; }
              if (visitedSet.has(pid)) continue;
              visitedSet.add(pid);
              const bpRes = propLookupForVariant(ctx, state, D.objectRef(pid, bpName, loc), subInstr, loc);
              if (bpRes && bpRes.kind !== D.V.BOTTOM) protoParts.push(bpRes);
              continue;
            }
            const pc = D.overlayGetStruct(state.heap, pid);
            if (!pc) { anyNullOrClosedMiss = true; continue; }
            if (pc.builtinBase || D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'urlParamsBacked') ||
                (pc.kind !== 'Array' && D.cellMeta(pc, 'any'))) {
              allProtoClosed = false;
              break;
            }
            if (pc.kind !== 'Object' && pc.kind !== 'object' && pc.kind !== 'Array') {
              allProtoClosed = false;
              break;
            }
            enqueueProtos(pc);
          }
          if (allProtoClosed) {
            if (anyNullOrClosedMiss || protoParts.length === 0) {
              protoParts.push(D.concrete(undefined, undefined, loc));
            }
            return protoParts.length === 1 ? protoParts[0] : D.joinMany(protoParts, db);
          }
        }
        // A built-in instance (Map, Date, Error, DOM object …) or an
        // object with a built-in base: the name has no model, which is
        // not the same as the property being absent.
        return unknownBuiltinMember(obj, builtinType, instr.propName, loc);
        };
        const afterCustom = finishAfterCustomProto();
        return protoFoundVal ? D.join(protoFoundVal, afterCustom, ctx.typeDB) : afterCustom;
      };
      if (!propAbsentOwn && cell && cell.fields && cell.fields[instr.propName] !== undefined) {
        let fv = cell.fields[instr.propName];
        if (cell.kind === 'TypedArray' && /^\d+$/.test(instr.propName) &&
            cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
          const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
          if (bc && bc.kind === 'ArrayBuffer') {
            const bAny = D.cellMeta(bc, 'any');
            const bWriter = D.cellMeta(bc, 'writer');
            const exclusiveSelf = !!(bWriter && bWriter.kind === D.V.CONCRETE && bWriter.value === obj.objId);
            if (!exclusiveSelf && bAny && bAny.labels && bAny.labels.size > 0) {
              fv = D.join(fv, bAny);
            }
          }
        }
        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(instr.propName)) {
          if (instr.keyInBounds && cell.kind === 'Array' &&
              /^\d+$/.test(instr.propName) &&
              !D.cellMeta(cell, 'hasDeletedProp') && !D.cellMeta(cell, 'hasHoles')) {
            const anyV = D.cellMeta(cell, 'any');
            return anyV && anyV.kind !== D.V.BOTTOM ? D.join(fv, anyV, ctx.typeDB) : fv;
          }
          const fb = lookupAfterOwn(true);
          return fb && fb.kind !== D.V.BOTTOM ? D.join(fv, fb, ctx.typeDB) : fv;
        }
        return fv;
      }
      return lookupAfterOwn(false);
    }
    if (obj.kind === D.V.OPAQUE) {
      return lookupOpaqueProp(ctx, state, obj, instr, loc);
    }
    // Property access on a primitive: model autoboxing via the
    // TypeDB's wrapper type when available.
    const primType = primitiveTypeOfValue(obj);
    if (primType) {
      if (obj.kind === D.V.CONCRETE && typeof obj.value === 'string') {
        if (instr.propName === 'length') {
          let lv = D.concrete(obj.value.length, 'number', loc, obj.labels);
          if (obj.assumptionIds && obj.assumptionIds.length > 0) lv = D.withAssumptionIds(lv, obj.assumptionIds);
          if (obj.execMatchPrefix && Array.isArray(obj.execMatchPrefix.oneOfPairs) &&
              obj.execMatchPrefix.oneOfPairs.length > 0) {
            lv = Object.freeze(Object.assign({}, lv, { execMatchPrefix: obj.execMatchPrefix }));
          }
          return lv;
        }
        const idx = Number(instr.propName);
        if (Number.isInteger(idx) && idx >= 0 && String(idx) === instr.propName) {
          return idx < obj.value.length
            ? D.concrete(obj.value[idx], 'string', loc, obj.labels)
            : D.concrete(undefined, undefined, loc);
        }
      }
      if (obj.kind === D.V.ONE_OF && primType === 'String' && Array.isArray(obj.values) && obj.values.length > 0) {
        if (instr.propName === 'length') {
          const parts = [];
          for (let i = 0; i < obj.values.length; i++) {
            const sv = obj.values[i];
            if (typeof sv !== 'string') continue;
            let cv = D.concrete(sv.length, 'number', loc, obj.labels);
            if (obj.assumptionIds && obj.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, obj.assumptionIds);
            parts.push(cv);
          }
          if (parts.length > 0) {
            let lv = D.joinMany(parts, ctx.typeDB);
            if (obj.execMatchPrefix && Array.isArray(obj.execMatchPrefix.oneOfPairs) &&
                obj.execMatchPrefix.oneOfPairs.length > 0 &&
                (lv.kind === D.V.CONCRETE || lv.kind === D.V.ONE_OF || lv.kind === D.V.INTERVAL)) {
              lv = Object.freeze(Object.assign({}, lv, { execMatchPrefix: obj.execMatchPrefix }));
            }
            return lv;
          }
        } else {
          const idx = Number(instr.propName);
          if (Number.isInteger(idx) && idx >= 0 && String(idx) === instr.propName) {
            const parts = [];
            for (let i = 0; i < obj.values.length; i++) {
              const sv = obj.values[i];
              if (typeof sv !== 'string') continue;
              let cv = idx < sv.length
                ? D.concrete(sv[idx], 'string', loc, obj.labels)
                : D.concrete(undefined, undefined, loc);
              if (obj.assumptionIds && obj.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, obj.assumptionIds);
              parts.push(cv);
            }
            if (parts.length > 0) return D.joinMany(parts, ctx.typeDB);
          }
        }
      }
      if (obj.kind === D.V.CONCRETE && primType === 'RegExp') {
        const reProp = concreteRegExpProp(obj, instr.propName, loc);
        if (reProp) return reProp;
      }
      const userDef = lookupUserBuiltinProto(ctx, state, primType, instr.propName, undefined, loc);
      if (userDef !== undefined) {
        if (primType === 'String' && /^\d+$/.test(instr.propName)) {
          return D.join(unknownBuiltinMember(obj, primType, instr.propName, loc), userDef, ctx.typeDB);
        }
        return userDef;
      }
      const db = ctx.typeDB;
      if (db) {
        const desc = TDB.lookupProp(db, primType, instr.propName);
        if (desc) {
          return D.opaque(obj.assumptionIds || [], desc.readType || null, loc,
            obj.labels);
        }
        const mdesc = TDB.lookupMethod(db, primType, instr.propName);
        if (mdesc) {
          return D.boundMethod(primType, instr.propName, loc, obj.labels, obj.assumptionIds);
        }
      }
      if (instr.propName === '__proto__') {
        const op = state && state.heap ? D.overlayGetField(state.heap, 'builtin:Object.prototype', '__proto__') : null;
        const ownP = state && state.heap ? D.overlayGetField(state.heap, 'builtin:' + primType + '.prototype', '__proto__') : null;
        const protoGetterSafe = !(op && (
          D.cellMeta(op, 'definedOwnProto') ||
          D.cellMeta(op, 'opaqueSource') || D.cellMeta(op, 'hasAccessor') ||
          (op.fields && hasOwn(op.fields, '__proto__')) ||
          (op.getters && hasOwn(op.getters, '__proto__'))
        )) && !(ownP && (
          D.cellMeta(ownP, 'definedOwnProto') || D.cellMeta(ownP, 'opaqueSource') ||
          D.cellMeta(ownP, 'hasAccessor') ||
          (ownP.fields && hasOwn(ownP.fields, '__proto__')) ||
          (ownP.getters && hasOwn(ownP.getters, '__proto__'))
        ));
        if (protoGetterSafe) {
          if (op && op.deleted && op.deleted.has('__proto__')) {
            return D.concrete(undefined, undefined, loc);
          }
          const protoRef = D.withProtoPath(D.objectRef('builtin:' + primType + '.prototype', primType, loc), ['__proto__']);
          if (op && D.cellMeta(op, 'hasDeletedProp')) {
            return D.join(protoRef, D.concrete(undefined, undefined, loc), db);
          }
          return protoRef;
        }
      }
      if (instr.propName === 'constructor') {
        const ctorVal = builtinCtorValue(ctx, primType, loc);
        if (ctorVal) return D.withProtoPath(ctorVal, ['constructor']);
      }
      const knownSet = KNOWN_PRIM_PROTO_PROPS[primType];
      if (knownSet && !knownSet.has(instr.propName) && !builtinProtoHasOpaqueMeta(state, primType)) {
        const isStrIdx = primType === 'String' && /^\d+$/.test(instr.propName);
        if (!isStrIdx) {
          return D.concrete(undefined, undefined, loc);
        }
      }
      // No model for this name on a built-in prototype: NOT `undefined`.
      return unknownBuiltinMember(obj, primType, instr.propName, loc);
    }
    if (obj.kind === D.V.CONCRETE) {
      // `null` / `undefined` receivers never get here (applyGetProp
      // raises the TypeError); any other concrete has a wrapper type.
      return D.concrete(undefined, undefined, loc);
    }
    // Function-as-object own property lookup (`fn.prop`, `jQuery.ajax`,
    // `fn.prototype`, etc.) via the closure's lazy heap cell `fnCell`.
    if (obj.kind === D.V.CLOSURE && obj.fnCell) {
      const fnHeapCell = D.overlayGetField(state.heap, obj.fnCell, instr.propName);
      if (fnHeapCell && fnHeapCell.fields && fnHeapCell.fields[instr.propName] !== undefined) {
        return fnHeapCell.fields[instr.propName];
      }
      const fnCw = fnHeapCell ? D.cellMeta(fnHeapCell, 'computedWrite') : null;
      const fnCwMatch = (fnHeapCell && instr.propName !== '__proto__' && instr.propName !== 'prototype')
        ? resolveComputedWriteForProp(fnHeapCell, fnCw, instr.propName, loc)
        : null;
      if (instr.propName === '__proto__') {
        const customProto = lookupFnCellCustomProto(ctx, state, fnHeapCell, '__proto__', 'fields', loc);
        if (customProto !== undefined) return customProto;
        const defP = closureDefaultProtoId(ctx, obj);
        return D.withProtoPath(D.objectRef(defP, defP === 'builtin:Function.prototype' ? 'Function' : 'Object', loc), ['__proto__']);
      }
      if (instr.propName === 'prototype') {
        const fn = obj.functionId && ctx && ctx.module ? getFunctionById(ctx.module, obj.functionId) : null;
        if (fn && fn.isAsync && !fn.isGenerator) {
          return D.concrete(undefined, undefined, loc);
        }
        // Every constructible / generator JS function has an own `.prototype` object.
        const protoId = obj.fnCell + ':proto';
        const protoType = (fn && fn.isGenerator)
          ? (fn.isAsync ? 'AsyncGeneratorProto' : 'GeneratorProto')
          : 'Object';
        return D.objectRef(protoId, protoType, loc);
      }
      if (instr.propName === 'length') {
        const deleted = fnHeapCell && fnHeapCell.meta && fnHeapCell.meta.restOmit &&
          fnHeapCell.meta.restOmit.kind === D.V.CONCRETE && typeof fnHeapCell.meta.restOmit.value === 'string' &&
          fnHeapCell.meta.restOmit.value.split('\0').includes('length');
        if (!deleted) {
          const fn = obj.functionId && ctx && ctx.module ? getFunctionById(ctx.module, obj.functionId) : null;
          if (fn && Array.isArray(fn.paramNodes)) {
            let expected = 0;
            for (let pi = 0; pi < fn.paramNodes.length; pi++) {
              const pn = fn.paramNodes[pi];
              if (!pn || pn.type === 'AssignmentPattern' || pn.type === 'RestElement') break;
              expected++;
            }
            return D.withFormula(D.concrete(expected, 'number', loc), SMT.mkConst(expected));
          }
        }
      }
      if (instr.propName === 'name') {
        const deleted = fnHeapCell && fnHeapCell.meta && fnHeapCell.meta.restOmit &&
          fnHeapCell.meta.restOmit.kind === D.V.CONCRETE && typeof fnHeapCell.meta.restOmit.value === 'string' &&
          fnHeapCell.meta.restOmit.value.split('\0').includes('name');
        if (!deleted) {
          const fn = obj.functionId && ctx && ctx.module ? getFunctionById(ctx.module, obj.functionId) : null;
          if (fn && typeof fn.name === 'string' && fn.name.length > 0 && fn.name !== '<top>') {
            return D.withFormula(D.concrete(fn.name, 'string', loc), SMT.mkConst(fn.name));
          }
        }
      }
      const customVal = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
      if (customVal !== undefined) {
        return fnCwMatch ? D.join(fnCwMatch, customVal, ctx.typeDB) : customVal;
      }
      const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
      if (userFn !== undefined) return fnCwMatch ? D.join(fnCwMatch, userFn, ctx.typeDB) : userFn;
      const db = ctx.typeDB;
      if (db && TDB.lookupMethod(db, 'Function', instr.propName)) {
        const bm = D.boundMethod('Function', instr.propName, loc);
        return fnCwMatch ? D.join(fnCwMatch, bm, db) : bm;
      }
      const fb = functionMemberFallback(ctx, obj, instr.propName, loc);
      return fnCwMatch ? D.join(fnCwMatch, fb, db) : fb;
    }
    if (obj.kind === D.V.ONE_OF && Array.isArray(obj.values) && obj.values.length > 0) {
      const parts = [];
      for (let i = 0; i < obj.values.length; i++) {
        const val = obj.values[i];
        if (val === null || val === undefined) continue;
        let cv = D.concrete(val, typeof val, loc, obj.labels);
        if (obj.assumptionIds && obj.assumptionIds.length > 0) {
          cv = D.withAssumptionIds(cv, obj.assumptionIds);
        }
        const r = propLookupForVariant(ctx, state, cv, instr, loc);
        if (r && r.kind !== D.V.BOTTOM) parts.push(r);
      }
      return parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom();
    }
    // Top: opaque result.
    const a = ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'property access on ' + obj.kind + ' value not yet modeled',
      loc,
      { affects: instr.propName }
    );
    return D.opaque([a.id], null, loc, obj.labels);
  }

  return {
    PROMISE_METHODS,
    applyGetProp,
    closureDefaultProtoId,
    lookupFnCellCustomProto,
    lookupInProtoChain,
    propLookupForVariant,
  };
}

module.exports = Object.freeze({
  createGetProp,
});
