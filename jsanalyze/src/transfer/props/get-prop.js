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
const TF = require('../../taint-facts.js');
const { applySmtCallOp } = require('../operators.js');
const { builtinCtorDefaultParent } = require('../primitives.js');
const {
  CLOSED_ERROR_OPAQUE_TYPES,
  FN_PROTO_KEYS,
  KNOWN_BUILTIN_CTOR_PROPS,
  KNOWN_ERROR_PROTO_SET,
  KNOWN_JSON_PROTO_PROPS,
  KNOWN_PRIM_PROTO_PROPS,
  PRIMITIVE_OPAQUE_TYPES,
  boundMethodCellKey,
  builtinProtoHasOpaqueMeta,
  builtinProtoHasUnknown,
  builtinProtoHasUnknownSymbol,
  cellSpecialCwForProp,
  cwKeyCouldMatchProp,
  globalVarAliasGap,
  protoRefTypeName,
  readOpaqueWriteSummary,
  uniqueTagForElementType,
} = require('./helpers.js');
const {
  nextJsonDepthForRead,
  protoCellStaysInJsonClosure,
} = require('./json-closure.js');
const { tagProtoPollutionRead } = require('./proto-provenance.js');

function createGetProp(deps, hooks) {
  const {
    CLASS_PROTO_SUFFIX, DEFAULT_ITERATOR_METHOD, accessorClosures, allocChildSym, allocSourceSym, classBodyMember, classProtoParentId, classPrototypeCells, dbRoot, dbType, domCellKey, domCellRead, domStateFallbackRead, formulaForValue, getFunctionById, hasOwn, instrLoc, intrinsicDefaultParentId, invokeAccessor, invokeCalleeValue, isClosedShapeCell, isTrackedDomSubtreeCell, iteratedElementTypeForValue, markDefiniteThrow, markMayThrow, parentScopeFromSym, readTypeToSort, receiverNullishThrowKind, recordSourceDelivery, resolveProxyChain, sourceLabelToReason, staticDomAttrsForId, unwrapPromiseValue
  } = deps;
  const {
    attachViaIfFlowCarrier, builtinCtorValue, builtinInstanceTypeOfCtor, builtinProtoId, concreteRegExpProp, dynamicProtoChainIds, functionMemberFallback, lookupUserBuiltinProto, primitiveTypeOfValue, protoOpaqueReadValue, resolveDynRef, resolveDynRefWithDefs, unknownBuiltinMember
  } = hooks;

  const PROMISE_METHODS = new Set(['then', 'catch', 'finally']);

  // Narrow a heap cell's `meta.computedWrite` for a concrete `propName` when
  // `cell.cwCopiedFrom` proves every dynamic write to `cell` was a correlated
  // copy `dst[k] = src[k]` from a plain source snapshot.
  function resolveComputedWriteForProp(cell, cw, propName, loc) {
    if (!cw || cw.kind === D.V.BOTTOM) return null;
    if (typeof propName !== 'string' || propName.length === 0) return null;
    const specCw = cellSpecialCwForProp(cell, propName);
    let effCw = cw;
    if (specCw) {
      if (!specCw.value) return null;
      effCw = specCw.value;
    } else if (!cwKeyCouldMatchProp(D.cellMeta(cell, 'computedWriteKey'), propName)) {
      return null;
    }
    const cf = cell && cell.cwCopiedFrom;
    if (cf && cf.fields) {
      if (hasOwn(cf.fields, propName)) {
        const sv = cf.fields[propName];
        if (!sv || sv.kind === D.V.BOTTOM) return null;
        const maybeAbs = !!(cf.maybeAbsentFields && cf.maybeAbsentFields.has(propName));
        if (!maybeAbs || cf.keyOwnOnly) return sv;
        if (cf.nullProto || D.OBJECT_PROTO_KEYS.indexOf(propName) === -1) {
          return D.join(sv, D.concrete(undefined, undefined, loc));
        }
        return effCw;
      }
      if (cf.keyOwnOnly) return null;
      if (cf.nullProto || D.OBJECT_PROTO_KEYS.indexOf(propName) === -1) {
        return D.concrete(undefined, undefined, loc);
      }
    }
    return effCw;
  }

  async function applyGetProp(ctx, state, instr) {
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
          let joined = null;
          let curSt = state;
          for (const fnVal of gClosures) {
            const r = await invokeAccessor(ctx, curSt, fnVal, thisVal, [], loc);
            curSt = r.state;
            joined = joined ? D.join(joined, r.value) : r.value;
          }
          return D.setReg(curSt, instr.dest, joined || D.concrete(undefined, undefined, loc));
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
            const r = await invokeAccessor(ctx, state, matGetter, thisValForSuper, [], loc);
            return D.setReg(r.state, instr.dest, r.value);
          }
          const matMember = D.cellMapGet(matProto, instValMap, instr.propName);
          if (matMember !== undefined) {
            return D.setReg(state, instr.dest, matMember);
          }
        }
        if (cell) {
          const protoGetter = D.cellMapGet(cell, protoGetMap, instr.propName);
          if (protoGetter !== undefined) {
            const r = await invokeAccessor(ctx, state, protoGetter, thisValForSuper, [], loc);
            return D.setReg(r.state, instr.dest, r.value);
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
          let joined = null;
          let curSt = state;
          for (const fnVal of gClosures) {
            const r = await invokeAccessor(ctx, curSt, fnVal, thisValForSuper, [], loc);
            curSt = r.state;
            joined = joined ? D.join(joined, r.value) : r.value;
          }
          return D.setReg(curSt, instr.dest, joined || D.concrete(undefined, undefined, loc));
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
        ctx.walk.entryDynIdxHit = true;
      }
      if (dynHit && ctx.opaque.metaMutated && dynHit.coveredObjIds &&
          (dynHit.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
           dynHit.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) {
        dynHit = null;
      }
      if (dynHit && dynHit.val && dynHit.val.kind !== D.V.BOTTOM) {
        return D.setReg(state, instr.dest, dynHit.val);
      }
    }
    // Accessor / Proxy path: only taken when some receiver variant
    // has a getter for this name or is a Proxy cell, so the plain
    // data-property path below is bit-for-bit what it always was.
    const rawVariants = D.disjunctVariants(obj);
    const nonNullishVariants = (obj && obj.kind === D.V.DISJUNCT)
      ? rawVariants.filter(v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)))
      : rawVariants;
    const variants = nonNullishVariants.length > 0 ? nonNullishVariants : rawVariants;
    let hasSpecial = false;
    for (const v of variants) {
      if (accessorClosures(state, v, 'get', instr.propName, propNs).length > 0) {
        hasSpecial = true;
        break;
      }
      if (propNs !== 'private' && v && v.kind === D.V.OBJECT && v.objId) {
        const vc = (propNs !== 'symbol' && typeof instr.propName === 'string')
          ? D.overlayGetField(state.heap, v.objId, instr.propName)
          : D.overlayGetStruct(state.heap, v.objId);
        if (vc && vc.kind === 'Proxy') {
          hasSpecial = true;
          break;
        }
      }
    }
    if (hasSpecial) {
      let joined = null;
      let newState = state;
      let anyRevokedDefThrow = false;
      let anyVariantSucceeded = false;
      for (const variant of variants) {
        const vc = (variant && variant.kind === D.V.OBJECT && variant.objId)
          ? D.overlayGet(newState.heap, variant.objId)
          : null;
        if (propNs !== 'private' && vc && vc.kind === 'Proxy') {
          const chain = resolveProxyChain(newState, variant, 'get');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            if (variants.length === 1) {
              newState = markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
              return D.setReg(newState, instr.dest, D.bottom());
            }
            anyRevokedDefThrow = true;
            newState = markMayThrow(newState);
            continue;
          }
          anyVariantSucceeded = true;
          if (chain.revoked) newState = markMayThrow(newState);
          for (const tr of chain.traps) {
            const trapKey = propNs === 'symbol'
              ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: instr.propName }))
              : D.concrete(instr.propName, 'string', loc);
            const r = await invokeCalleeValue(
              ctx, newState, instr, tr.trap, tr.handler,
              [tr.target, trapKey, tr.proxy], loc
            );
            newState = r.state;
            if (r.value && r.value.kind !== D.V.BOTTOM) {
              joined = joined ? D.join(joined, r.value) : r.value;
            }
          }
          for (const tv of chain.targets) {
            const tGetters = accessorClosures(newState, tv, 'get', instr.propName, propNs);
            if (tGetters.length > 0) {
              for (const g of tGetters) {
                const r = await invokeAccessor(ctx, newState, g, tv, [], loc);
                newState = r.state;
                const v = r.value || D.concrete(undefined, undefined, loc);
                if (v && v.kind !== D.V.BOTTOM) {
                  const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                  joined = joined ? D.join(joined, rv) : rv;
                }
              }
              if (tGetters.mayMiss) {
                const v = propLookupForVariant(ctx, newState, tv, instr, loc);
                if (v && v.kind !== D.V.BOTTOM) {
                  const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                  joined = joined ? D.join(joined, rv) : rv;
                }
              }
            } else {
              const v = propLookupForVariant(ctx, newState, tv, instr, loc);
              if (v && v.kind !== D.V.BOTTOM) {
                const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
                joined = joined ? D.join(joined, rv) : rv;
              }
            }
          }
          continue;
        }
        anyVariantSucceeded = true;
        const getters = accessorClosures(newState, variant, 'get', instr.propName, propNs);
        if (getters.length > 0) {
          for (const getter of getters) {
            const r = await invokeAccessor(ctx, newState, getter, variant, [], loc);
            newState = r.state;
            const v = r.value || D.concrete(undefined, undefined, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
              joined = joined ? D.join(joined, rv) : rv;
            }
          }
          if (getters.mayMiss) {
            const v = propLookupForVariant(ctx, newState, variant, instr, loc);
            if (v && v.kind !== D.V.BOTTOM) {
              const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
              joined = joined ? D.join(joined, rv) : rv;
            }
          }
        } else {
          const v = propLookupForVariant(ctx, newState, variant, instr, loc);
          if (v && v.kind !== D.V.BOTTOM) {
            const rv = (variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
            joined = joined ? D.join(joined, rv) : rv;
          }
        }
      }
      if (!anyVariantSucceeded && anyRevokedDefThrow) {
        newState = markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(newState, instr.dest, D.bottom());
      }
      return D.setReg(newState, instr.dest, joined || D.bottom());
    }
    if (obj && obj.kind === D.V.DISJUNCT && variants.length !== rawVariants.length) {
      const vals = [];
      for (let i = 0; i < variants.length; i++) {
        const vv = variants[i];
        const v = propLookupForVariant(ctx, state, vv, instr, loc);
        if (v && v.kind !== D.V.BOTTOM) {
          vals.push((vv && vv._via && vv._via.length > 0) ? attachViaIfFlowCarrier(v, vv._via) : v);
        }
      }
      const joined = vals.length === 0 ? D.bottom() : (vals.length === 1 ? vals[0] : D.joinMany(vals, ctx ? ctx.typeDB : null));
      return D.setReg(state, instr.dest, joined);
    }
    const result = D.disjunctMap(obj, (variant) => {
      const v = propLookupForVariant(ctx, state, variant, instr, loc);
      return (variant && variant._via && variant._via.length > 0) ? attachViaIfFlowCarrier(v, variant._via) : v;
    });
    return D.setReg(state, instr.dest, result);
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
    if (anyFound) {
      const val = anyMissedNull && foundVal
        ? D.join(foundVal, D.concrete(undefined, undefined, loc), db)
        : foundVal;
      return { found: true, value: val, endsAtNull: allEndAtNull, anyMissedNull, anyMissedBuiltin };
    }
    return { found: false, endsAtNull: allEndAtNull, anyMissedNull, anyMissedBuiltin };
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
    if (obj.kind === D.V.OPAQUE && obj.typeNames && obj.typeNames.size > 1) {
      const parts = [];
      for (const tn of obj.typeNames) {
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
        if (instr.propName === 'iterator' && !endsAtNullProto &&
            (obj.objId === 'builtin:Array.prototype' || obj.objId === 'builtin:String.prototype' ||
             (cell && (cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray' ||
              cell.kind === 'Map' || cell.kind === 'Set' || cell.kind === 'Generator' ||
              cell.kind === 'Iterator' || cell.kind === 'URLSearchParams' ||
              cell.kind === 'Headers' || cell.kind === 'FormData' || builtinType === 'Array')))) {
          const itBase = obj.objId === 'builtin:String.prototype' ? 'String'
            : (obj.objId === 'builtin:Array.prototype' || builtinType === 'Object' ? 'Array' : builtinType);
          const it = D.boundMethod(itBase, DEFAULT_ITERATOR_METHOD,
            loc, obj.labels, obj.assumptionIds);
          return symAcc ? D.join(symAcc, it, db) : it;
        }
        if (instr.propName === 'hasInstance' && !endsAtNullProto &&
            obj.objId === 'builtin:Function.prototype') {
          const hi = Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true }));
          return symAcc ? D.join(symAcc, hi, db) : hi;
        }
        if (instr.propName === 'unscopables' && !endsAtNullProto &&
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
          return symAcc ? D.join(symAcc, unscop, db) : unscop;
        }
        return symAcc || D.concrete(undefined, undefined, loc);
      }
      if (obj.kind === D.V.CLOSURE && obj.fnCell) {
        const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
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
          const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
          const ownSym = D.cellMapGet(fnHeapCell, 'symbols', instr.propName);
          if (ownSym !== undefined) return ownSym;
          const customSym = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'symbols', loc);
          if (customSym !== undefined) return customSym;
        }
        if (obj.domCell) {
          const domHeapCell = D.overlayGet(state.heap, obj.domCell);
          const domSym = D.cellMapGet(domHeapCell, 'symbols', instr.propName);
          if (domSym !== undefined) return domSym;
        }
        if (obj.typeName) {
          const userDef = lookupUserBuiltinProto(ctx, state, obj.typeName, instr.propName, 'symbols', loc);
          if (userDef !== undefined) return userDef;
          if (instr.propName === 'iterator' &&
              (obj.typeName === 'URLSearchParams' || obj.typeName === 'Headers' ||
               obj.typeName === 'FormData' || obj.typeName === 'Array' ||
               obj.typeName === 'Set' || obj.typeName === 'Map' || obj.typeName === 'String')) {
            return D.boundMethod(obj.typeName, DEFAULT_ITERATOR_METHOD, loc, obj.labels, obj.assumptionIds);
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
              results.push(D.boundMethod(jt, DEFAULT_ITERATOR_METHOD, loc, obj.labels, obj.assumptionIds));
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
      }
      return D.concrete(undefined, undefined, loc);
    }
    if (obj.kind === D.V.KEY_LIST) {
      if (instr.propName === 'length') {
        return D.concrete(obj.keys.length, 'number', loc);
      }
      const idx = Number(instr.propName);
      if (Number.isInteger(idx) && idx >= 0 && idx < obj.keys.length && String(idx) === instr.propName) {
        return D.concrete(obj.keys[idx], 'string', loc);
      }
      return D.concrete(undefined, undefined, loc);
    }
    if (obj.kind === D.V.BOUND_METHOD) {
      const db = ctx.typeDB;
      const ownBound = domCellRead(state, boundMethodCellKey(obj), instr.propName);
      if (ownBound) return ownBound;
      const userFn = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
      if (userFn !== undefined) return userFn;
      if (db && TDB.lookupMethod(db, 'Function', instr.propName)) {
        return D.boundMethod('Function', instr.propName, loc);
      }
      return functionMemberFallback(ctx, obj, instr.propName, loc);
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
        // If the heap object carries a known non-plain TypeDB type
        // (e.g. a host instance subclass), consult the TypeDB before
        // falling back to `undefined`.
        if (db && obj.typeName && obj.typeName !== 'Object' && obj.typeName !== 'Array' &&
            !(obj.objId === 'builtin:String.prototype' && instr.propName === 'length') &&
            !(obj.objId === 'builtin:Function.prototype' && (instr.propName === 'length' || instr.propName === 'name')) &&
            dbType(db, obj.typeName)) {
          const desc = TDB.lookupProp(db, obj.typeName, instr.propName);
          if (desc) {
            return propLookupForVariant(ctx, state,
              D.opaque(obj.assumptionIds || [], obj.typeName, loc, obj.labels), instr, loc);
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
          // (`class Q extends Array`, class constructors → Function).
          if (builtinType !== 'Object' && builtinType !== 'Array' && builtinType !== obj.typeName &&
              !(obj.objId === 'builtin:String.prototype' && instr.propName === 'length') &&
              !(obj.objId === 'builtin:Function.prototype' && (instr.propName === 'length' || instr.propName === 'name'))) {
            const bdesc = TDB.lookupProp(db, builtinType, instr.propName);
            if (bdesc) {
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
            const clsCell = D.overlayGet(state.heap, clsId);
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
                const clsCell = state.heap ? D.overlayGet(state.heap, clsId) : null;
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
                    const pcProto = state.heap ? D.overlayGet(state.heap, pid) : null;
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
                        const clsCell = state.heap ? D.overlayGet(state.heap, clsId) : null;
                        opaqueProtoCtors.push(
                          D.objectRef(clsId, 'class:' + ((clsCell && clsCell.typeName) || 'anon'), loc)
                        );
                        continue;
                      }
                      hasUserCtorProto = true; break;
                    }
                    if (!pcProto) { reachedBuiltinTypes.add('Object'); continue; }
                  }
                  const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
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
                  if (D.cellMeta(pc, 'opaqueSource') || (!isArrLikeProto && D.cellMeta(pc, 'any'))) {
                    hasUserCtorProto = true; break;
                  }
                  if (Array.isArray(pc.classChain) && pc.classChain.length > 0) {
                    const clsId = pc.classChain[pc.classChain.length - 1];
                    const clsCell = D.overlayGet(state.heap, clsId);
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
                const bp = state && state.heap ? D.overlayGet(state.heap, builtinProtoId(bt)) : null;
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
          (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') &&
          !cell.isDomCell && !cell.builtinBase &&
          !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'urlParamsBacked') &&
          !D.cellMeta(cell, 'widened'));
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
          if (cell.fields && (!exactLen || isWidened)) {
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
          (!obj.typeName || obj.typeName === 'Object' || (cell.kind === 'Array' && obj.typeName === 'Array')) &&
          (!cell.typeName || cell.typeName === 'Object' || (cell.kind === 'Array' && cell.typeName === 'Array'));
        if (isPlainObjOrArr && !(instr._protoVisited && instr._protoVisited.has(obj.objId))) {
          const STD_BP_TYPE = {
            'builtin:Object.prototype': 'Object',
            'builtin:Array.prototype': 'Array',
            'builtin:Function.prototype': 'Function',
            'builtin:String.prototype': 'String',
            'builtin:Number.prototype': 'Number',
            'builtin:Boolean.prototype': 'Boolean',
          };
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
              if (!hasOwn(STD_BP_TYPE, pid)) { allProtoClosed = false; break; }
              if (visitedSet.has(pid)) continue;
              visitedSet.add(pid);
              const bpRes = propLookupForVariant(ctx, state, D.objectRef(pid, STD_BP_TYPE[pid], loc), subInstr, loc);
              if (bpRes && bpRes.kind !== D.V.BOTTOM) protoParts.push(bpRes);
              continue;
            }
            const pc = D.overlayGet(state.heap, pid);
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
      const db = ctx.typeDB;
      if (obj.typeName === 'Symbol' && instr.propName === 'description' &&
          obj.symbolName && obj.symbolName !== 'any') {
        const descStr = obj.symbolName.startsWith('for:')
          ? obj.symbolName.slice(4)
          : ('Symbol.' + obj.symbolName);
        let dv = D.withFormula(D.concrete(descStr, 'string', loc, obj.labels), SMT.mkConst(descStr));
        if (obj.assumptionIds && obj.assumptionIds.length > 0) dv = D.withAssumptionIds(dv, obj.assumptionIds);
        return dv;
      }
      if (obj.boundCall && obj.fnCell) {
        const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
        if (fnHeapCell && fnHeapCell.fields && fnHeapCell.fields[instr.propName] !== undefined) {
          return fnHeapCell.fields[instr.propName];
        }
        if (fnHeapCell) {
          const cw = D.cellMeta(fnHeapCell, 'computedWrite');
          const effCw = resolveComputedWriteForProp(fnHeapCell, cw, instr.propName, loc);
          if (effCw) {
            const customP = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
            return D.join(effCw, customP !== undefined ? customP : D.concrete(undefined, undefined, loc), db);
          }
          const customP = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
          if (customP !== undefined) return customP;
        }
      }
      // DOM state channel: a value analyzed code wrote through
      // this same access path wins over the opaque read. The
      // stored value carries its own labels and formula, so taint
      // and symbolic reasoning flow through the DOM unbroken.
      const tracked = domCellRead(state, obj.domCell, instr.propName);
      if (tracked) return tracked;
      if (!obj.domCell && ctx && ctx.tamper.builtinProtoTouched && db && obj.typeName) {
        const tdG = dbType(db, obj.typeName);
        if (tdG && typeof tdG.builtinName === 'string') {
          const gTracked = domCellRead(state, 'dom:global:' + tdG.builtinName, instr.propName);
          if (gTracked) return gTracked;
        }
      }
      const aliasGap = globalVarAliasGap(ctx, obj, instr.propName, loc, false);
      if (aliasGap) return D.opaque([aliasGap.id], null, loc, obj.labels);
      if (obj.refinedProps && hasOwn(obj.refinedProps, instr.propName) &&
          GEN.refinementLive(ctx, obj.refinedProps)) {
        return obj.refinedProps[instr.propName];
      }
      const viaDom = domStateFallbackRead(ctx, state, obj, instr.propName, loc);
      if (viaDom) return viaDom;
      const buildElemTypesValue = (chainIds, sym) => {
        if (!obj.elemTypes || obj.typeName !== 'Array') return null;
        const parts = obj.elemTypes.split('|');
        const nextJd = nextJsonDepthForRead(ctx, state, obj, !!instr.isOwnKey);
        const outVars = [];
        for (let pi = 0; pi < parts.length; pi++) {
          let v = D.opaque(chainIds, parts[pi], loc, obj.labels);
          if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated))) {
            v = Object.freeze(Object.assign({}, v, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
          } else if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
            v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
          }
          if (sym && parts[pi] === 'String') v = D.withFormula(v, sym);
          outVars.push(v);
        }
        return outVars.length === 1 ? outVars[0] : D.disjunct(outVars, loc);
      };
      const opaqueOwnFallback = (ownOnly) => {
        const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
        const isArrNumProp = obj.typeName === 'Array' && /^\d+$/.test(instr.propName);
        const canPropagateJsonOrProto = () => !!(
          (obj.jsonDecoded || obj.jsonOrProto) &&
          !(ctx && ctx.opaque.jsonOrProtoMutated) &&
          instr.propKind !== 'symbol' &&
          (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function') &&
          protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
          (obj.typeName ? true : (
            protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
            protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
            protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)))
        );
        const isOwnOrNonProto = !!(ownOnly || instr.isOwnKey || !KNOWN_JSON_PROTO_PROPS.has(instr.propName));
        if (obj.formula && obj.formula.symName &&
            obj.labels && obj.labels.size > 0) {
          const parentName = obj.formula.symName;
          const scope = parentScopeFromSym(ctx, parentName);
          const childName = parentName + '.' + instr.propName;
          const childMeta = obj.jsonDecoded ? { jsonEncoded: true } : undefined;
          const childSym = allocChildSym(ctx, childName, parentName, instr.propName, scope, childMeta);
          if (isArrNumProp && obj.elemTypes) {
            const etv = buildElemTypesValue(chainIds, childSym);
            if (etv) return etv;
          }
          let v = D.opaque(chainIds, null, loc, obj.labels);
          if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
              isOwnOrNonProto) {
            const nextJd = nextJsonDepthForRead(ctx, state, obj, !!(ownOnly || instr.isOwnKey));
            v = Object.freeze(Object.assign({}, v, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
          } else if (canPropagateJsonOrProto()) {
            v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
          }
          return D.withFormula(v, childSym);
        }
        if (isArrNumProp && obj.elemTypes) {
          const etv = buildElemTypesValue(chainIds, null);
          if (etv) return etv;
        }
        if (obj.formula) {
          const a = ctx.assumptions.raise(
            REASONS.UNSOLVABLE_MATH,
            'property `' + instr.propName + '` on ' +
            (obj.typeName || 'opaque') + ' not in TypeDB; ' +
            'receiver formula cannot be propagated',
            loc,
            { chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(a.id);
        }
        if (isArrNumProp && obj.innerType) {
          return D.opaque(chainIds, obj.innerType, loc, obj.labels);
        }
        let out = D.opaque(chainIds, null, loc, obj.labels);
        if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
            isOwnOrNonProto) {
          const nextJd = nextJsonDepthForRead(ctx, state, obj, !!(ownOnly || instr.isOwnKey));
          out = Object.freeze(Object.assign({}, out, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
        } else if (canPropagateJsonOrProto()) {
          out = Object.freeze(Object.assign({}, out, { jsonOrProto: true }));
        }
        return out;
      };
      if (db && obj.typeName) {
        if (instr.propName === '__proto__') {
          const tdG = dbType(db, obj.typeName);
          const gCellKey = (tdG && typeof tdG.builtinName === 'string') ? ('dom:global:' + tdG.builtinName) : null;
          const gc = gCellKey && state && state.heap ? D.overlayGet(state.heap, gCellKey) : null;
          if (gc) {
            const gProtos = D.cellProtos(gc);
            const gPo = D.cellMeta(gc, 'protoOpaque');
            if (gProtos.length > 0 || gc.protoUnknown) {
              let gAcc = null;
              for (let gi = 0; gi < gProtos.length; gi++) {
                const pv = gProtos[gi] === null
                  ? D.concrete(null, 'null', loc)
                  : D.withProtoPath(D.objectRef(gProtos[gi], protoRefTypeName(state, gProtos[gi]), loc), ['__proto__']);
                gAcc = gAcc ? D.join(gAcc, pv, db) : pv;
              }
              if (gc.protoUnknown) {
                const unkP = (gPo && gPo.kind !== D.V.BOTTOM)
                  ? D.withProtoPath(gPo, ['__proto__'])
                  : D.opaque([], null, loc);
                gAcc = gAcc ? D.join(gAcc, unkP, db) : unkP;
              }
              return gAcc;
            }
          }
          const ctorParent = builtinCtorDefaultParent(db, obj.typeName);
          if (ctorParent) {
            const pVal = ctorParent.kind === 'opaque'
              ? D.opaque([], ctorParent.typeName, loc)
              : D.objectRef(ctorParent.objId, ctorParent.typeName, loc);
            return D.withProtoPath(pVal, ['__proto__']);
          }
        }
        if (instr.propName === 'prototype') {
          // `X.prototype` of a built-in constructor is a real heap object
          // analysed code can extend (`String.prototype.fmt = …`).
          const tdP = dbType(db, obj.typeName);
          if (tdP && tdP.noPrototype) {
            return D.concrete(undefined, undefined, loc);
          }
          const instType = builtinInstanceTypeOfCtor(db, obj);
          if (instType) {
            const viaCtor = !!((obj._protoPath && obj._protoPath.indexOf('constructor') !== -1) ||
              obj.implicitProtoKey === 'constructor');
            const ref = D.objectRef(builtinProtoId(instType), instType, loc);
            return D.withProtoPath(ref, [viaCtor ? 'constructor.prototype' : (instType + '.prototype')]);
          }
        }
        // ECMA-262 §10.4.2.4 (Array) & §10.4.3.5 (String): `length` is an own
        // non-configurable data property on every Array/String exotic object
        // and can never inherit from Array.prototype/String.prototype/Object.prototype.
        const isOwnNonConfigLength = instr.propName === 'length' && !obj.domCell &&
          (obj.typeName === 'Array' || obj.typeName === 'String');
        // ECMA-262 §10.1.8.1 (OrdinaryGet): own properties always take
        // precedence over [[Prototype]]. Proven own keys (`Object.keys(o)`)
        // never consult built-in prototypes; Opaque receivers that may hold
        // arbitrary own properties (JSON.parse results, generic Objects,
        // indexed Strings/Arrays, or tainted non-primitive objects) must join
        // their own-property fallback with any inherited prototype value.
        const userDef = (instr.isOwnKey || isOwnNonConfigLength)
          ? undefined
          : lookupUserBuiltinProto(ctx, state, obj.typeName, instr.propName, undefined, loc);
        const makeStrIdxChar = () => {
          let ch = D.opaque(obj.assumptionIds ? obj.assumptionIds.slice() : [], 'String', loc, obj.labels);
          if (obj.labels && obj.labels.size > 0) {
            const subF = TF.propagate('substring', TF.factsOfValue(obj));
            if (subF) ch = D.withSanitizedFor(ch, subF);
          }
          return Object.freeze(Object.assign({}, ch, {
            strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
          }));
        };
        const strIdxCheck = obj.typeName === 'String' && /^(0|[1-9]\d*)$/.test(instr.propName)
          ? Number(instr.propName) : -1;
        if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
          const sp = obj.strPattern;
          const defIn = !!(sp && ((typeof sp.exactLength === 'number' && strIdxCheck < sp.exactLength) ||
            (typeof sp.minLength === 'number' && strIdxCheck < sp.minLength)));
          const defOut = !!(sp && ((typeof sp.exactLength === 'number' && strIdxCheck >= sp.exactLength) ||
            (typeof sp.maxLength === 'number' && strIdxCheck >= sp.maxLength)));
          if (defIn) return makeStrIdxChar();
          if (defOut) {
            if (userDef !== undefined) return userDef;
            if (!builtinProtoHasOpaqueMeta(state, 'String')) {
              return D.concrete(undefined, undefined, loc);
            }
          }
          if (!defOut && userDef !== undefined) {
            return D.join(makeStrIdxChar(), userDef, db);
          }
        }
        if (userDef !== undefined) {
          const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
          const isPrimOpaque = PRIMITIVE_OPAQUE_TYPES.has(obj.typeName);
          const isJsonArrNonIdx = !!(obj.typeName === 'Array' &&
            (obj.jsonDecoded || (obj.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) &&
            !(ctx && ctx.opaque.arrayNonIdxMutated) && !/^\d+$/.test(instr.propName));
          const mayHaveUnknownOwn = !isJsonArrNonIdx && !!(
            isStrIdx ||
            (obj.jsonDecoded && !isPrimOpaque) ||
            obj.typeName === 'Object' ||
            (obj.typeName === 'Array' && (/^\d+$/.test(instr.propName) || (obj.labels && obj.labels.size > 0))) ||
            (obj.labels && obj.labels.size > 0 && !isPrimOpaque)
          );
          if (!mayHaveUnknownOwn) return userDef;
          return D.join(opaqueOwnFallback(true), userDef, db);
        }
        if (obj.domEmpty) {
          if (instr.propName === 'length') return D.concrete(0, 'number', loc);
          if (/^\d+$/.test(instr.propName)) return D.concrete(undefined, undefined, loc);
        }
        // WHATWG DOM §4.9: static HTML attributes for unique-id elements whose
        // attributes have not been dynamically mutated in `state.heap`.
        if (obj.domCell && obj.typeName === 'NamedNodeMap') {
          const am = /^dom:getElementById\(([^()]+)\)\.attributes$/.exec(obj.domCell);
          if (am) {
            const staticAttrs = staticDomAttrsForId(ctx, state, am[1]);
            if (staticAttrs) {
              if (instr.propName === 'length') return D.concrete(staticAttrs.length, 'number', loc);
              if (/^(?:0|[1-9]\d*)$/.test(instr.propName)) {
                const idx = Number(instr.propName);
                if (idx < staticAttrs.length) {
                  return D.withDomCell(
                    D.opaque(obj.assumptionIds || [], 'Attr', loc, obj.labels),
                    obj.domCell + '[' + idx + ']'
                  );
                }
                return D.concrete(undefined, undefined, loc);
              }
            }
          }
        } else if (obj.domCell && obj.typeName === 'Attr') {
          const am = /^dom:getElementById\(([^()]+)\)\.attributes\[(\d+)\]$/.exec(obj.domCell);
          if (am) {
            const staticAttrs = staticDomAttrsForId(ctx, state, am[1]);
            const idx = Number(am[2]);
            if (staticAttrs && idx < staticAttrs.length) {
              if (instr.propName === 'name' || instr.propName === 'localName') {
                return D.concrete(staticAttrs[idx].name, 'string', loc);
              }
              if (instr.propName === 'value') {
                return D.concrete(staticAttrs[idx].value, 'string', loc);
              }
              if (instr.propName === 'specified') {
                return D.concrete(true, 'boolean', loc);
              }
            }
          }
        }
        // Standard DOM Node/Element metadata derivable directly from the TypeDB
        // inheritance chain and `db.tagMap` (e.g. `HTMLButtonElement.nodeType === 1`,
        // `HTMLButtonElement.nodeName === 'BUTTON'`, `Document.nodeType === 9`).
        // Evaluated before generic TypeDB prop fallback so concrete tag/nodeType
        // values take precedence over `Node.nodeType: Number` / `Element.tagName: String`.
        if (instr.propName === 'nodeType' || instr.propName === 'nodeName' ||
            instr.propName === 'tagName' || instr.propName === 'localName') {
          let curT = obj.typeName;
          let isElement = false;
          let isDocument = false;
          const seenT = new Set();
          while (curT && !seenT.has(curT)) {
            seenT.add(curT);
            if (curT === 'Element') { isElement = true; break; }
            if (curT === 'Document') { isDocument = true; break; }
            const td = dbType(db, curT);
            curT = td && td.extends ? td.extends : null;
          }
          if (instr.propName === 'nodeType') {
            if (isElement) return D.concrete(1, 'number', loc);
            if (isDocument) return D.concrete(9, 'number', loc);
            if (obj.typeName === 'DocumentFragment' || obj.typeName === 'ShadowRoot') return D.concrete(11, 'number', loc);
            if (obj.typeName === 'Text' || obj.domSelfTag === '#text') return D.concrete(3, 'number', loc);
            if (obj.typeName === 'Comment' || obj.domSelfTag === '#comment') return D.concrete(8, 'number', loc);
            if (obj.typeName === 'Attr') return D.concrete(2, 'number', loc);
          } else if (obj.typeName === 'DocumentFragment' || obj.typeName === 'ShadowRoot') {
            if (instr.propName === 'nodeName') return D.concrete('#document-fragment', 'string', loc);
            return D.concrete(undefined, undefined, loc);
          } else if (obj.typeName === 'Text' || obj.domSelfTag === '#text') {
            if (instr.propName === 'nodeName') return D.concrete('#text', 'string', loc);
            return D.concrete(undefined, undefined, loc);
          } else if (obj.typeName === 'Comment' || obj.domSelfTag === '#comment') {
            if (instr.propName === 'nodeName') return D.concrete('#comment', 'string', loc);
            return D.concrete(undefined, undefined, loc);
          } else if (isElement) {
            let uniqueTag = (obj.domSelfTag && obj.domSelfTag.charCodeAt(0) !== 35)
              ? obj.domSelfTag
              : uniqueTagForElementType(db, obj.typeName);
            if (!uniqueTag && obj.domCell && ctx.htmlDomIndex && ctx.htmlDomIndex.byId) {
              const m = /^dom:(?:[A-Za-z]*\.?)?getElementById\(([^()]+)\)$/.exec(obj.domCell);
              if (m) {
                const tags = ctx.htmlDomIndex.byId.get(m[1]);
                if (tags && tags.size === 1) uniqueTag = tags.values().next().value;
              }
            }
            if (uniqueTag) {
              const s = instr.propName === 'localName' ? uniqueTag : uniqueTag.toUpperCase();
              return D.concrete(s, 'string', loc);
            }
            if (obj.domHtml) {
              return Object.freeze(Object.assign({},
                D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels),
                { domHtml: obj.domHtml }));
            }
          } else if (isDocument) {
            if (instr.propName === 'nodeName') return D.concrete('#document', 'string', loc);
            if (instr.propName === 'tagName' || instr.propName === 'localName') return D.concrete(undefined, undefined, loc);
          } else if (instr.propName === 'nodeName' && obj.domHtml) {
            return Object.freeze(Object.assign({},
              D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels),
              { domHtml: obj.domHtml }));
          }
        }
        const desc = TDB.lookupProp(db, obj.typeName, instr.propName);
        if (desc) {
          // A sub-object of a tracked element (`el.dataset`) is
          // itself tracked, keyed by the receiver's cell plus the
          // property name.
          const isDocSingleton = desc.domIdentity === 'singleton' && obj.typeName === 'Document';
          const derivedCell = (desc.domIdentity && (!isDocSingleton || obj.domCell === 'dom:global:document'))
            ? domCellKey(desc.domIdentity, obj.typeName, instr.propName,
                null, obj.domCell)
            : null;
          if (derivedCell) {
            let dv = D.withDomCell(
              D.opaque(obj.assumptionIds || [], desc.readType || null, loc,
                obj.labels),
              derivedCell);
            if (isDocSingleton && obj.domCell === 'dom:global:document' &&
                ctx.htmlDomIndex && ctx.htmlDomIndex.isHtmlDocument) {
              // WHATWG HTML §3.1.1 / §3.2.1: in an HTML document,
              // documentElement is <html>, head is <head>, and body is
              // <body> unless the document uses <frameset>.
              let singletonTag = null;
              if (instr.propName === 'documentElement') singletonTag = 'html';
              else if (instr.propName === 'head') singletonTag = 'head';
              else if (instr.propName === 'body' && !ctx.htmlDomIndex.hasFrameset) singletonTag = 'body';
              if (singletonTag) {
                dv = Object.freeze(Object.assign({}, dv, { domSelfTag: singletonTag }));
              }
            }
            if (desc.nullable === true) dv = D.disjunct([dv, D.concrete(null, 'null', loc)], loc);
            return dv;
          }
          if (isDocSingleton && typeof obj.domCell === 'string' && obj.domCell.startsWith('celdoc:')) {
            let dv = D.withDomCell(
              D.opaque(obj.assumptionIds || [], desc.readType || null, loc, obj.labels),
              'celchild:detached'
            );
            if (desc.nullable === true) dv = D.disjunct([dv, D.concrete(null, 'null', loc)], loc);
            return dv;
          }
          const resultType = desc.readType || null;
          const existingLabels = obj.labels || D.EMPTY_LABELS;
          let resultLabels = existingLabels;
          const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
          let resultFormula = null;
          if (desc.source) {
            const reason = sourceLabelToReason(desc.source);
            const assumption = ctx.assumptions.raise(
              reason,
              'read `' + instr.propName + '` from ' + obj.typeName +
                ' (TypeDB source: ' + desc.source + ')',
              loc,
              {
                affects: instr.propName,
                chain: chainIds.length > 0 ? chainIds : undefined,
              }
            );
            const merged = new Set(existingLabels);
            merged.add(desc.source);
            resultLabels = D.freezeSet(merged);
            chainIds.push(assumption.id);
            // Allocate an SMT symbol for this source read. The
            // discriminator combines the receiver type and prop
            // name; `location.hash` and `location.search` get
            // distinct syms. Scope decides whether two reads of
            // THE SAME property share a sym:
            //
            //   'page' (default): YES — `location.hash` is a
            //     stable per-page value, so correlation is sound.
            //   'call':           NO — `MessageEvent.data` is
            //     per-invocation, so each syntactic read site
            //     gets its own sym (two message handlers reading
            //     event.data must be independent in Z3 — they
            //     receive different postMessages).
            //
            // The source scope can be declared on the type itself
            // (`sourceScope` on the type descriptor) or on the
            // property descriptor. Property-level overrides the
            // type-level default.
            const typeDesc = dbType(db, obj.typeName);
            const scope = (desc.sourceScope != null ? desc.sourceScope :
              (typeDesc && typeDesc.sourceScope != null ? typeDesc.sourceScope : 'page'));
            let inheritedCookieKey = null;
            if (desc.delivery === 'cookie' && obj.formula && obj.formula.symName &&
                ctx.symbols.table[obj.formula.symName] &&
                ctx.symbols.table[obj.formula.symName].cookieKey) {
              inheritedCookieKey = ctx.symbols.table[obj.formula.symName].cookieKey;
            }
            const propDisc = obj.typeName + '.' + instr.propName +
              (inheritedCookieKey ? ':' + inheritedCookieKey : '');
            const propSymMeta = {
              delivery: desc.delivery || null,
              typeName: obj.typeName, prop: instr.propName,
              receiverIds: obj.assumptionIds || null,
            };
            if (inheritedCookieKey) propSymMeta.cookieKey = inheritedCookieKey;
            resultFormula = allocSourceSym(ctx, desc.source, loc,
              propDisc,
              readTypeToSort(desc.readType), scope,
              propSymMeta);
            // Record the delivery declared on this specific
            // descriptor so flow emission can attribute the
            // correct delivery mechanism to the source. For
            // Location.hash this is 'location-fragment'; for
            // MessageEvent.data it is 'postMessage:data'.
            if (desc.delivery) {
              recordSourceDelivery(ctx, desc.source, desc.delivery, assumption.id, null,
                inheritedCookieKey ? { cookieKey: inheritedCookieKey } : null);
            }
          }
          // Derived-formula propagation for non-source props (e.g.
          // `.length` on a String). When the prop descriptor names
          // an `smtOp` AND the receiver carries a formula, build a
          // formula for the read's result so `str.length > N` style
          // path conditions stay symbolic. When the op is
          // unmodelled and the receiver had a formula, raise
          // unsolvable-math so the precision drop is visible.
          if (!resultFormula && desc.smtOp) {
            const recvFormula = formulaForValue(ctx, obj, loc);
            if (recvFormula) {
              const derived = applySmtCallOp(desc.smtOp, recvFormula, []);
              if (derived) {
                resultFormula = derived;
              } else {
                const opLabel = desc.smtOp.indexOf('unmodelled:') === 0
                  ? desc.smtOp.slice('unmodelled:'.length)
                  : desc.smtOp;
                const a = ctx.assumptions.raise(
                  REASONS.UNSOLVABLE_MATH,
                  'SMT model for property `' + instr.propName +
                  '` (op: ' + opLabel + ') not yet implemented; ' +
                  'downstream PoC synthesis loses precision here',
                  loc,
                  { chain: chainIds.length > 0 ? chainIds : undefined }
                );
                chainIds.push(a.id);
              }
            }
          }
          let v = D.opaque(chainIds, resultType, loc, resultLabels);
          if (resultType === 'Symbol' && TDB.builtinNameOf(db, obj) === 'Symbol') {
            v = Object.freeze(Object.assign({}, v, { symbolName: instr.propName }));
          }
          if (desc.innerType) {
            v = Object.freeze(Object.assign({}, v, { innerType: desc.innerType }));
          }
          if ((resultType === 'Number' || resultType === 'Boolean' || resultType === 'BigInt') &&
              v.labels && v.labels.size > 0) {
            v = D.withSanitizedFor(v, TF.NUM_ATOM);
          } else if (!desc.source && obj.sanitizedFor && v.labels && v.labels.size > 0) {
            v = D.withSanitizedFor(v, obj.sanitizedFor);
          }
          if (desc.source === 'url' && desc.delivery === 'location-href' &&
              (instr.propName === 'href' || instr.propName === 'origin' ||
               instr.propName === 'URL' || instr.propName === 'documentURI' ||
               instr.propName === 'baseURI') &&
              v.labels && v.labels.size > 0) {
            v = D.withSanitizedFor(v, TF.closeAtom([TF.U_PREFIX + 'W']));
          }
          if (resultFormula) v = D.withFormula(v, resultFormula);
          if (instr.propName === 'childNodes' || instr.propName === 'children' ||
              instr.propName === 'firstChild' || instr.propName === 'lastChild' ||
              instr.propName === 'firstElementChild' || instr.propName === 'lastElementChild') {
            let subDh = null;
            let detachedChildCell = null;
            if (obj.domCell) {
              if (isTrackedDomSubtreeCell(obj.domCell)) {
                const tc = D.overlayGet(state.heap, obj.domCell);
                const sub = tc && tc.meta ? tc.meta.domSubtreeHtml : null;
                if (sub && sub.domHtml) subDh = sub.domHtml;
                if (!(tc && tc.meta && (tc.meta.hasForeignChild || tc.meta.attachedToDoc))) {
                  detachedChildCell = 'celchild:' + obj.domCell;
                }
              } else if (obj.domCell.startsWith('celchild:')) {
                const rootId = obj.domCell.startsWith('celchild:cel:')
                  ? obj.domCell.slice('celchild:'.length)
                  : obj.domCell;
                const rtc = D.overlayGet(state.heap, rootId);
                if (!(rtc && rtc.meta && (rtc.meta.hasForeignChild || rtc.meta.attachedToDoc))) {
                  detachedChildCell = obj.domCell;
                }
              }
            } else if (obj.domHtml) {
              subDh = obj.domHtml;
            } else if (obj.domSelfTag === '#text' || obj.domSelfTag === '#comment') {
              subDh = D.EMPTY_DOM_HTML;
            }
            if (subDh) {
              v = Object.freeze(Object.assign({}, v, { domHtml: subDh }));
            }
            if (detachedChildCell) {
              v = D.withDomCell(v, detachedChildCell);
            }
          }
          if (instr.propName === 'attributes' && resultType === 'NamedNodeMap' && obj.domCell &&
              /^dom:getElementById\([^()]+\)$/.test(obj.domCell)) {
            return D.withDomCell(v, obj.domCell + '.attributes');
          }
          if ((instr.propName === 'style' && resultType === 'CSSStyleDeclaration') ||
              (instr.propName === 'classList' && resultType === 'DOMTokenList')) {
            if (obj.domCell) {
              return D.withDomCell(v, obj.domCell + '.' + instr.propName);
            }
          }
          if (obj.domCell === 'dom:global:document' && instr.propName === 'defaultView') {
            return D.withDomCell(D.opaque(chainIds, 'Window', loc, resultLabels), 'dom:global:window');
          }
          if (obj.domCell === 'dom:global:window' && instr.propName === 'document' && resultType === 'Document') {
            return D.withDomCell(v, 'dom:global:document');
          }
          if (instr.propName === 'ownerDocument' && resultType === 'Document') {
            if (obj.typeName === 'Document' || D.typeChainIncludes(db, obj.typeName, 'Document')) {
              return D.concrete(null, 'null', loc);
            }
            if (obj.domCell &&
                (obj.domCell === 'dom:Document.body' || obj.domCell === 'dom:Document.head' ||
                 obj.domCell === 'dom:Document.documentElement' ||
                 obj.domCell.startsWith('dom:getElementById(') ||
                 obj.domCell.startsWith('dom:querySelector(') ||
                 (obj.domCell.startsWith('cel:') && !obj.domCell.startsWith('cel:ext:')) ||
                 (obj.domCell.startsWith('celchild:cel:') && !obj.domCell.startsWith('celchild:cel:ext:')))) {
              return D.withDomCell(v, 'dom:global:document');
            }
          }
          if (desc.nullable === true) {
            v = D.disjunct([v, D.concrete(null, 'null', loc)], loc);
          }
          return v;
        }
        // Method lookup: preserve the resolved (ownerType, methodName)
        // on the returned value so computed calls (`window["eval"](h)`,
        // `document["write"](h)`) and detached aliases (`var w = document.write; w(h)`)
        // still resolve to their TypeDB method descriptor at call time.
        const mdesc = TDB.lookupMethod(db, obj.typeName, instr.propName);
        if (mdesc) {
          const td = dbType(db, obj.typeName);
          const nsName = (td && typeof td.builtinName === 'string') ? td.builtinName : null;
          return D.boundMethod(obj.typeName, instr.propName, loc, obj.labels, obj.assumptionIds, nsName);
        }
        // WHATWG DOM §4.4: `Node` is an abstract interface whose concrete
        // instances include `Element` (unless `domSelfTag` proves `#text`,
        // `#comment`, or `#document-fragment`). Looking up an `Element`
        // method on an untyped `Node` yields `Element.prototype[m]` when the
        // node is an `Element` or `undefined` on non-Element `Node` subtypes.
        if (obj.typeName === 'Node' &&
            obj.domSelfTag !== '#text' && obj.domSelfTag !== '#comment' &&
            obj.domSelfTag !== '#document-fragment' &&
            !builtinProtoHasOpaqueMeta(state, 'Node') &&
            !builtinProtoHasOpaqueMeta(state, 'Element') &&
            !builtinProtoHasOpaqueMeta(state, 'Object')) {
          const elMdesc = TDB.lookupMethod(db, 'Element', instr.propName);
          if (elMdesc) {
            const parts = [
              D.boundMethod('Element', instr.propName, loc, obj.labels, obj.assumptionIds, null),
              D.concrete(undefined, undefined, loc),
            ];
            const elUserDef = lookupUserBuiltinProto(ctx, state, 'Element', instr.propName, undefined, loc);
            if (elUserDef !== undefined) parts.push(elUserDef);
            const nodeUw = readOpaqueWriteSummary(
              ctx, state, 'dom:__untracked_writes__', 'Node',
              D.concrete(instr.propName, 'string', loc), null
            );
            if (nodeUw && nodeUw.kind !== D.V.BOTTOM) parts.push(nodeUw);
            return D.disjunct(parts, loc, db);
          }
        }
        // ECMA-262 §9.3.1 / HTML Window: every global root binding (e.g.
        // TypeError, BigInt, Float64Array, URL, parseInt) is an own property
        // of the global object (`window` / `globalThis` / `self`).
        if (obj.typeName === 'Window' && typeof instr.propName === 'string') {
          const rootType = dbRoot(db, instr.propName);
          if (rootType && dbType(db, rootType)) {
            if (rootType === 'Window') {
              return D.withDomCell(D.opaque(obj.assumptionIds || [], 'Window', loc, obj.labels), 'dom:global:window');
            }
            if (rootType === 'Document' && instr.propName === 'document' && obj.domCell === 'dom:global:window') {
              return D.withDomCell(D.opaque(obj.assumptionIds || [], 'Document', loc, obj.labels), 'dom:global:document');
            }
            return D.opaque(obj.assumptionIds || [], rootType, loc, obj.labels);
          }
          // WHATWG HTML Window: Node.js / core-js-only runtime globals (`process`,
          // `Buffer`, `require`, `__core-js_shared__`) are not defined on browser
          // `Window` unless assigned by analyzed code (checked via `domCellRead`
          // above), declared in a custom TypeDB, exposed via a DOM `id`/`name`,
          // or potentially installed by an unloaded external script/module.
          if (instr.propName === 'process' || instr.propName === 'Buffer' ||
              instr.propName === 'require' || instr.propName === '__core-js_shared__') {
            const winCell = state && state.heap ? D.overlayGet(state.heap, 'dom:global:window') : null;
            const winUnknown = !!(winCell && (D.cellMeta(winCell, 'any') || D.cellMeta(winCell, 'widened') ||
              D.cellMeta(winCell, 'computedWrite') || D.cellMeta(winCell, 'opaqueSource')));
            const domIdx = ctx.htmlDomIndex;
            const domHasNamed = !!(domIdx && (
              domIdx.hasUnloadedExternalScripts ||
              (domIdx.byId && domIdx.byId.has(instr.propName)) ||
              (domIdx.byName && domIdx.byName.has(instr.propName))
            ));
            const hasUnloadedExt = !!(ctx.externalScripts &&
              ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
            if (!winUnknown && !domHasNamed && !hasUnloadedExt && !builtinProtoHasUnknown(state, 'Window')) {
              return D.concrete(undefined, undefined, loc);
            }
          }
        }
        // Callable TypeDB globals (`Object`, `Array`, `String`, `XMLHttpRequest`, etc.)
        // inherit `Function.prototype` methods (`call`, `apply`, `bind`, `toString`).
        const tdCallable = dbType(db, obj.typeName);
        if (tdCallable && (tdCallable.call || tdCallable.construct || tdCallable.prototypeName) && TDB.lookupMethod(db, 'Function', instr.propName)) {
          return D.boundMethod('Function', instr.propName, loc);
        }
        if (obj.typeName === 'HTMLCollection' && instr.propName !== 'length' &&
            instr.propName !== 'constructor' && instr.propName !== 'toString' &&
            instr.propName !== '__proto__') {
          if (obj.domEmpty) return D.concrete(undefined, undefined, loc);
          const elemType = iteratedElementTypeForValue(ctx, obj);
          if (elemType) {
            let ev = D.opaque(obj.assumptionIds || [], elemType, loc, obj.labels);
            if (obj.domHtml) ev = Object.freeze(Object.assign({}, ev, { domHtml: obj.domHtml }));
            return ev;
          }
        }
        // Standard WHATWG DOM Living Standard invariants on Document:
        // a Document is always the root of its node tree (never has a parent
        // node/element or ownerDocument).
        if (obj.typeName === 'Document' &&
            (instr.propName === 'parentNode' || instr.propName === 'parentElement' || instr.propName === 'ownerDocument')) {
          return D.concrete(null, 'null', loc);
        }
        // WHATWG DOM Living Standard (§4.4/§4.9/§4.11):
        // - `DocumentFragment` / `ShadowRoot` do not define `getElementsByTagName*`
        //   or `getElementsByClassName`.
        // - `Text` / `Comment` (`CharacterData`) define no DOM query methods.
        // - An abstract `Node` (`firstChild`, `lastChild`) is either an `Element`
        //   (inheriting `Element.prototype`'s query methods) or a non-Element node
        //   where those properties are `undefined`.
        if (!builtinProtoHasUnknown(state, obj.typeName)) {
          if ((obj.typeName === 'DocumentFragment' || obj.typeName === 'ShadowRoot') &&
              (instr.propName === 'getElementsByTagName' || instr.propName === 'getElementsByTagNameNS' ||
               instr.propName === 'getElementsByClassName')) {
            return D.concrete(undefined, undefined, loc);
          }
          if ((obj.typeName === 'Text' || obj.typeName === 'Comment' ||
               obj.domSelfTag === '#text' || obj.domSelfTag === '#comment') &&
              (instr.propName === 'getElementsByTagName' || instr.propName === 'getElementsByTagNameNS' ||
               instr.propName === 'getElementsByClassName' || instr.propName === 'querySelectorAll' ||
               instr.propName === 'querySelector')) {
            return D.concrete(undefined, undefined, loc);
          }
          // HTML Living Standard §7.2: `.window` and `.document` are defined on
          // `Window`, not on DOM collection/node interfaces (unless added as an
          // expando or on the prototype chain, checked via `domCellRead`,
          // `lookupUserBuiltinProto`, and `readOpaqueWriteSummary`).
          // WHATWG DOM §4.2.10: `.nodeType` is defined on `Node` (and `Document`),
          // not on DOM collection interfaces (`NodeList`, `HTMLCollection`, etc.).
          const isDomCollection = obj.typeName === 'NodeList' || obj.typeName === 'HTMLCollection' ||
            obj.typeName === 'FileList' || obj.typeName === 'StyleSheetList' ||
            obj.typeName === 'DOMTokenList' || obj.typeName === 'NamedNodeMap';
          if (((instr.propName === 'window' || instr.propName === 'document') &&
               (isDomCollection || obj.typeName === 'Document' ||
                D.typeChainIncludes(db, obj.typeName, 'Document') ||
                D.typeChainIncludes(db, obj.typeName, 'Node'))) ||
              (instr.propName === 'nodeType' && isDomCollection)) {
            const winWrite = readOpaqueWriteSummary(
              ctx, state, 'dom:__untracked_writes__', obj.typeName,
              D.concrete(instr.propName, 'string', loc), null
            );
            if (!winWrite || winWrite.kind === D.V.BOTTOM) {
              return D.concrete(undefined, undefined, loc);
            }
          }
        }
        if (instr.propName === '__proto__' &&
            (KNOWN_PRIM_PROTO_PROPS[obj.typeName] ||
             (obj.typeName === 'Function' && obj.jsonOrProto && !(ctx && ctx.opaque.metaMutated)))) {
          const op = state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
          const ownP = state && state.heap ? D.overlayGet(state.heap, 'builtin:' + obj.typeName + '.prototype') : null;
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
            const protoRef = D.withProtoPath(D.objectRef('builtin:' + obj.typeName + '.prototype', obj.typeName, loc), ['__proto__']);
            if (op && D.cellMeta(op, 'hasDeletedProp')) {
              return D.join(protoRef, D.concrete(undefined, undefined, loc), db);
            }
            return protoRef;
          }
        }
        if (instr.propName === 'constructor' &&
            (KNOWN_PRIM_PROTO_PROPS[obj.typeName] || obj.typeName === 'Function')) {
          const ownP = state && state.heap ? D.overlayGet(state.heap, 'builtin:' + obj.typeName + '.prototype') : null;
          const ownPOpaque = !!(ownP && (D.cellMeta(ownP, 'any') || D.cellMeta(ownP, 'widened') ||
            D.cellMeta(ownP, 'opaqueSource') || D.cellMeta(ownP, 'hasAccessor') ||
            (ownP.getters && Object.keys(ownP.getters).length > 0) ||
            (ownP.deleted && ownP.deleted.has('constructor'))));
          if (!ownPOpaque) {
            const ctorVal = builtinCtorValue(ctx, obj.typeName, loc);
            if (ctorVal) {
              const ownCw = ownP ? resolveComputedWriteForProp(ownP, D.cellMeta(ownP, 'computedWrite'), 'constructor', loc) : null;
              if (ownCw && ownCw.kind !== D.V.BOTTOM) {
                const tagged = tagProtoPollutionRead(ctx, ownCw, 'builtin:' + obj.typeName + '.prototype', 'constructor', loc);
                return D.join(tagged, ctorVal, db);
              }
              return ctorVal;
            }
          }
        }
        // ECMA-262 §25.5.1 + §23.1.3.1: JSON.parse arrays (and Array.prototype)
        // have no non-standard own `constructor`, and `Array.prototype.constructor`
        // shadows `Object.prototype.constructor`.
        if (instr.propName === 'constructor' && obj.typeName === 'Array' &&
            (obj.jsonDecoded || (obj.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arrayNonIdxMutated))) {
          const ac = state && state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
          const arrProtoUnknown = !!(ac && (D.cellMeta(ac, 'any') || D.cellMeta(ac, 'widened') ||
            D.cellMeta(ac, 'opaqueSource') || D.cellMeta(ac, 'hasAccessor') ||
            (ac.getters && Object.keys(ac.getters).length > 0) ||
            (ac.deleted && ac.deleted.has('constructor'))));
          if (!arrProtoUnknown) {
            const ctorVal = builtinCtorValue(ctx, 'Array', loc);
            if (ctorVal) {
              const arrCw = ac ? resolveComputedWriteForProp(ac, D.cellMeta(ac, 'computedWrite'), 'constructor', loc) : null;
              if (arrCw && arrCw.kind !== D.V.BOTTOM) {
                const tagged = tagProtoPollutionRead(ctx, arrCw, 'builtin:Array.prototype', 'constructor', loc);
                return D.join(tagged, ctorVal, db);
              }
              return ctorVal;
            }
          }
        }
        const knownOpaquePrim = KNOWN_PRIM_PROTO_PROPS[obj.typeName] ||
          (CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) ? KNOWN_ERROR_PROTO_SET : null);
        if (knownOpaquePrim && !knownOpaquePrim.has(instr.propName) &&
            !builtinProtoHasOpaqueMeta(state, obj.typeName) &&
            !(CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) && builtinProtoHasOpaqueMeta(state, 'Error'))) {
          if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
            return D.join(makeStrIdxChar(), D.concrete(undefined, undefined, loc), db);
          }
          const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
          if (!isStrIdx) {
            return D.concrete(undefined, undefined, loc);
          }
        }
        if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
          return D.join(makeStrIdxChar(), opaqueOwnFallback(), db);
        }
        const knownCtorProps = KNOWN_BUILTIN_CTOR_PROPS[obj.typeName];
        if (knownCtorProps) {
          const tdCtor = dbType(db, obj.typeName);
          const globalCellKey = (tdCtor && typeof tdCtor.builtinName === 'string')
            ? ('dom:global:' + tdCtor.builtinName) : null;
          const globalCellVal = globalCellKey ? domCellRead(state, globalCellKey, instr.propName) : null;
          if (globalCellVal) return globalCellVal;
          const gc = globalCellKey && state.heap ? D.overlayGet(state.heap, globalCellKey) : null;
          const gcHasOpaqueMeta = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
            D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasAccessor') ||
            (gc.getters && Object.keys(gc.getters).length > 0)));
          const gcCw = gc ? resolveComputedWriteForProp(gc, D.cellMeta(gc, 'computedWrite'), instr.propName, loc) : null;
          const gcCwMatch = !!(gcCw && gcCw.kind !== D.V.BOTTOM);
          if (!gcHasOpaqueMeta && !builtinProtoHasOpaqueMeta(state, 'Function')) {
            const fnProtoHit = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
            if (!knownCtorProps.has(instr.propName)) {
              let outV = fnProtoHit !== undefined ? fnProtoHit : D.concrete(undefined, undefined, loc);
              if (gcCwMatch) outV = D.join(gcCw, outV, db);
              return outV;
            }
            if (instr.propName === 'constructor') {
              let baseCtor = fnProtoHit !== undefined ? fnProtoHit : builtinCtorValue(ctx, 'Function', loc);
              const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
              const fpCw = fpc ? resolveComputedWriteForProp(fpc, D.cellMeta(fpc, 'computedWrite'), 'constructor', loc) : null;
              if (fpCw && fpCw.kind !== D.V.BOTTOM) {
                const tFpCw = tagProtoPollutionRead(ctx, fpCw, 'builtin:Function.prototype', 'constructor', loc);
                baseCtor = baseCtor ? D.join(tFpCw, baseCtor, db) : tFpCw;
              }
              if (baseCtor) return gcCwMatch ? D.join(gcCw, baseCtor, db) : baseCtor;
            }
            if (instr.propName === 'name' && tdCtor && typeof tdCtor.builtinName === 'string') {
              const baseName = D.concrete(tdCtor.builtinName, 'string', loc);
              return gcCwMatch ? D.join(gcCw, baseName, db) : baseName;
            }
            if (instr.propName === 'length') {
              const baseLen = D.opaque([], 'Number', loc);
              return gcCwMatch ? D.join(gcCw, baseLen, db) : baseLen;
            }
          }
        }
        // ECMA-262 §10.3 / §20.2.4: built-in non-constructor methods (`O:Function:JP`)
        // have only own `name` (String) and `length` (Number), `[[Prototype]] === Function.prototype`,
        // and no `.prototype` property; any absent property resolves through
        // `Function.prototype` / `Object.prototype` and `dom:__untracked_writes__['Function']`.
        if (obj.jsonOrProto && obj.typeName === 'Function' && !obj.domCell &&
            !(obj.typeNames && obj.typeNames.size > 1) &&
            !(ctx && ctx.opaque.metaMutated) &&
            !builtinProtoHasOpaqueMeta(state, 'Function')) {
          const propKeyVal = D.concrete(instr.propName, 'string', loc);
          const untrackedW = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Function', propKeyVal, null);
          const fnProtoHit = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
          const fnL = obj.labels;
          let outV = null;
          if (instr.propName === 'name') {
            outV = D.opaque(obj.assumptionIds || [], 'String', loc, fnL);
          } else if (instr.propName === 'length') {
            outV = D.interval(0, Infinity, loc, fnL, true);
          } else if (instr.propName === 'constructor') {
            outV = fnProtoHit !== undefined ? fnProtoHit : builtinCtorValue(ctx, 'Function', loc);
            if (outV && fnL && fnL.size > 0) outV = D.withLabels(outV, fnL);
          } else if (instr.propName === 'prototype' || !FN_PROTO_KEYS.includes(instr.propName)) {
            outV = fnProtoHit !== undefined ? fnProtoHit : D.concrete(undefined, undefined, loc, fnL);
          } else {
            outV = fnProtoHit !== undefined
              ? fnProtoHit
              : Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc, fnL), { jsonOrProto: true }));
          }
          const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
          const fpCw = fpc ? D.cellMeta(fpc, 'computedWrite') : null;
          if (fpCw && fpCw.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(D.cellMeta(fpc, 'computedWriteKey'), instr.propName)) {
            const tFpCw = tagProtoPollutionRead(ctx, fpCw, 'builtin:Function.prototype', instr.propName, loc);
            outV = outV ? D.join(tFpCw, outV, db) : tFpCw;
          }
          if (untrackedW && untrackedW.kind !== D.V.BOTTOM) {
            outV = outV ? D.join(untrackedW, outV, db) : untrackedW;
          }
          if (outV) return outV;
        }
      }
      // No TypeDB info. If the receiver has a source formula AND
      // a source label, model this as a symbolic object-field
      // read: mint a CHILD SMT symbol representing the specific
      // property. Path conditions like `ev.data.action === 'run'`
      // and exploits like `ev.data.payload === 'alert(1)'` become
      // directly solvable; Z3's witness supplies each field's
      // value, and the PoC consumer reconstructs the object
      // shape from the parent-child relation recorded on ctx.
      //
      // This is the right model for opaque attacker-controlled
      // objects (postMessage payloads, storage values, network
      // responses). The parent sym's scope (page vs call) is
      // inherited by the child — two message handlers' children
      // of `ev.data.foo` stay independent.
      //
      // When the receiver has a formula but NO source label
      // (e.g. a typed-object value that happens to carry an SMT
      // sym from some other op), we fall back to the
      // unsolvable-math announcement — we don't know enough to
      // reason about its shape.
      // ECMA-262 §25.5.1: an untyped or `Object`-tagged `jsonDecoded` value
      // may be a JSON String, Array, plain Object, Number, Boolean, or null.
      // When reading a known prototype property (e.g. `e.split`, `e.trim`,
      // `e.flat`, `e.hasOwnProperty`), materialize the matching built-in
      // prototype methods alongside the non-callable own JSON property value
      // instead of dropping `jsonDecoded` and falling through to opaque-call.
      if (db && (obj.jsonDecoded || (obj.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated) &&
            (obj.typeName === 'Object' || obj.typeName === 'Array' || obj.objectOrNull))) &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
          !instr.isOwnKey && (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array') &&
          KNOWN_JSON_PROTO_PROPS.has(instr.propName) &&
          instr.propName !== 'length') {
        const candTypes = obj.typeName === 'Array'
          ? ['Array']
          : ((obj.typeName === 'Object' || obj.objectOrNull)
            ? (obj.notArray ? ['Object'] : ['Object', 'Array'])
            : (obj.notArray ? ['String', 'Object', 'Number', 'Boolean'] : ['String', 'Array', 'Object', 'Number', 'Boolean']));
        const protoSafeForProp = (pid) => {
          const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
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
        const protoMembers = [];
        let bailed = !protoSafeForProp('builtin:Object.prototype');
        const ocObjProto = !bailed && state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        const collectProtoCwForProp = (pid, pc) => {
          if (!pc) return;
          const anyV = D.cellMeta(pc, 'any');
          if (anyV && anyV.kind !== D.V.BOTTOM) {
            protoMembers.push(tagProtoPollutionRead(ctx, anyV, pid, instr.propName, loc));
          }
          const cw = D.cellMeta(pc, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const skipProtoCw = instr.propName === '__proto__' && !D.cellMeta(pc, 'definedOwnProto');
            if (!skipProtoCw) {
              const effCw = resolveComputedWriteForProp(pc, cw, instr.propName, loc);
              if (effCw) {
                protoMembers.push(tagProtoPollutionRead(ctx, effCw, pid, instr.propName, loc));
              }
            }
          }
        };
        let objProtoCwCollected = false;
        const collectObjProtoCwOnce = () => {
          if (objProtoCwCollected || !ocObjProto) return;
          objProtoCwCollected = true;
          collectProtoCwForProp('builtin:Object.prototype', ocObjProto);
        };
        const isDeletedOnProto = (pc, prop) => !!(pc && ((pc.deleted && pc.deleted.has(prop)) || D.cellMeta(pc, 'hasDeletedProp')));
        const builtinProtoNativeObj = (jt) => {
          if (jt === 'Array') return Array.prototype;
          if (jt === 'String') return String.prototype;
          if (jt === 'Number') return Number.prototype;
          if (jt === 'Boolean') return Boolean.prototype;
          return null;
        };
        for (let ci = 0; !bailed && ci < candTypes.length; ci++) {
          const jt = candTypes[ci];
          const pid = builtinProtoId(jt);
          if (pid !== 'builtin:Object.prototype' && !protoSafeForProp(pid)) {
            bailed = true;
            break;
          }
          const pCell = state && state.heap ? D.overlayGet(state.heap, pid) : null;
          if (pid === 'builtin:Object.prototype') {
            collectObjProtoCwOnce();
          } else {
            if (pCell) collectProtoCwForProp(pid, pCell);
            const ownOnSubProto = !!(
              (pCell && pCell.fields && hasOwn(pCell.fields, instr.propName)) ||
              (!isDeletedOnProto(pCell, instr.propName) && (
                instr.propName === 'constructor' ||
                (builtinProtoNativeObj(jt) && hasOwn(builtinProtoNativeObj(jt), instr.propName))
              ))
            );
            if (!ownOnSubProto) collectObjProtoCwOnce();
          }
          if (pCell && pCell.fields && hasOwn(pCell.fields, instr.propName)) {
            protoMembers.push(tagProtoPollutionRead(ctx, pCell.fields[instr.propName], pid, instr.propName, loc));
            continue;
          }
          if (instr.propName === '__proto__') {
            if (ocObjProto && ocObjProto.fields && hasOwn(ocObjProto.fields, '__proto__')) {
              protoMembers.push(tagProtoPollutionRead(ctx, ocObjProto.fields['__proto__'], 'builtin:Object.prototype', '__proto__', loc));
              continue;
            }
            if (ocObjProto && ocObjProto.deleted && ocObjProto.deleted.has('__proto__')) {
              protoMembers.push(D.concrete(undefined, undefined, loc));
              continue;
            }
            if (ocObjProto && D.cellMeta(ocObjProto, 'hasDeletedProp')) {
              protoMembers.push(D.concrete(undefined, undefined, loc));
            }
            protoMembers.push(D.withProtoPath(D.objectRef(pid, jt, loc), ['__proto__']));
            continue;
          }
          if (instr.propName === 'constructor') {
            const defDelCtor = !!(pCell && pCell.deleted && pCell.deleted.has('constructor'));
            if (isDeletedOnProto(pCell, 'constructor')) {
              if (jt !== 'Object') {
                collectObjProtoCwOnce();
                if (ocObjProto && ocObjProto.fields && hasOwn(ocObjProto.fields, 'constructor')) {
                  protoMembers.push(tagProtoPollutionRead(ctx, ocObjProto.fields['constructor'], 'builtin:Object.prototype', 'constructor', loc));
                } else if (isDeletedOnProto(ocObjProto, 'constructor')) {
                  protoMembers.push(D.concrete(undefined, undefined, loc));
                  if (!(ocObjProto && ocObjProto.deleted && ocObjProto.deleted.has('constructor'))) {
                    const objCtor = builtinCtorValue(ctx, 'Object', loc);
                    if (objCtor) protoMembers.push(D.withProtoPath(objCtor, ['constructor']));
                  }
                } else {
                  const objCtor = builtinCtorValue(ctx, 'Object', loc);
                  if (objCtor) protoMembers.push(D.withProtoPath(objCtor, ['constructor']));
                }
              } else {
                protoMembers.push(D.concrete(undefined, undefined, loc));
              }
              if (defDelCtor) continue;
            }
            const ctorVal = builtinCtorValue(ctx, jt, loc);
            if (ctorVal) protoMembers.push(D.withProtoPath(ctorVal, ['constructor']));
            continue;
          }
          const td = dbType(db, jt);
          if (td && td.methods && hasOwn(td.methods, instr.propName)) {
            protoMembers.push(D.boundMethod(jt, instr.propName, loc, obj.labels, obj.assumptionIds));
            continue;
          }
          const isUnmodelledPrimMethod =
            (jt !== 'Object' && jt !== 'Array' &&
             KNOWN_PRIM_PROTO_PROPS[jt] && KNOWN_PRIM_PROTO_PROPS[jt].has(instr.propName) &&
             !D.OBJECT_PROTO_KEYS.includes(instr.propName) &&
             !(td && td.props && hasOwn(td.props, instr.propName))) ||
            (jt === 'Array' && hasOwn(Array.prototype, instr.propName) &&
             !D.OBJECT_PROTO_KEYS.includes(instr.propName) &&
             !(td && td.props && hasOwn(td.props, instr.propName)));
          if (isUnmodelledPrimMethod) {
            protoMembers.push(unknownBuiltinMember(obj, jt, instr.propName, loc));
          }
        }
        if (!bailed) {
          const isJsonArrNonIdx = !!(obj.typeName === 'Array' &&
            !(ctx && ctx.opaque.arrayNonIdxMutated) && !/^\d+$/.test(instr.propName));
          if (isJsonArrNonIdx) {
            return protoMembers.length > 0
              ? D.joinMany(protoMembers, db)
              : D.concrete(undefined, undefined, loc);
          }
          let ownVal = opaqueOwnFallback();
          if (ownVal && ownVal.kind === D.V.OPAQUE && !ownVal.jsonDecoded &&
              !(ctx && ctx.opaque.jsonPropMutated)) {
            const nextJd = nextJsonDepthForRead(ctx, state, obj, true);
            const copy = Object.assign({}, ownVal, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true });
            if (hasOwn(copy, 'jsonOrProto')) delete copy.jsonOrProto;
            ownVal = Object.freeze(copy);
          }
          return protoMembers.length > 0 ? D.joinMany([ownVal, ...protoMembers], db) : ownVal;
        }
      }
      if (obj.jsonDecoded && obj.typeName === 'Array' &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.arrayNonIdxMutated)) &&
          !/^\d+$/.test(instr.propName) && instr.propName !== 'length' &&
          !KNOWN_JSON_PROTO_PROPS.has(instr.propName) &&
          !hasOwn(Array.prototype, instr.propName) &&
          !hasOwn(Object.prototype, instr.propName) &&
          !builtinProtoHasOpaqueMeta(state, 'Array')) {
        return D.concrete(undefined, undefined, loc);
      }
      return opaqueOwnFallback();
    }
    // Property access on a primitive: model autoboxing via the
    // TypeDB's wrapper type when available.
    const primType = primitiveTypeOfValue(obj);
    if (primType) {
      if (obj.kind === D.V.CONCRETE && typeof obj.value === 'string') {
        if (instr.propName === 'length') {
          return D.concrete(obj.value.length, 'number', loc, obj.labels);
        }
        const idx = Number(instr.propName);
        if (Number.isInteger(idx) && idx >= 0 && String(idx) === instr.propName) {
          return idx < obj.value.length
            ? D.concrete(obj.value[idx], 'string', loc, obj.labels)
            : D.concrete(undefined, undefined, loc);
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
        const op = state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        const ownP = state && state.heap ? D.overlayGet(state.heap, 'builtin:' + primType + '.prototype') : null;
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
      const fnHeapCell = D.overlayGet(state.heap, obj.fnCell);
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
        return D.objectRef(protoId, 'Object', loc);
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
