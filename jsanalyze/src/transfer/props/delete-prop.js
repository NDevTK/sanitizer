// transfer/props/delete-prop.js — property and computed-index deletion
// transfer functions (including Proxy deleteProperty traps & dataset cleanup).
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const TDB = require('../../typedb.js');
const { profilerRecordPrecisionEvent } = require('../../pipeline/context.js');
const {
  GLOBAL_NON_WRITABLE_CONSTANTS,
  boundMethodCellKey,
  isDefinitelyNullishVariant,
  strPatternOfKey,
  strPatternsCouldOverlap,
} = require('./helpers.js');

function createDeleteProp(deps, hooks) {
  const {
    coerceObjectToPrimitive, domCellDeleteDatasetKey, hasOwn, instrLoc, invokeCalleeValue, markDefiniteThrow, markDomAttrsDirty, markMayThrow, receiverNullishThrowKind, replaceHeapCell, resolveProxyChain
  } = deps;
  const { toProxyTrapKey } = hooks;

  function addAbsentOwnKey(cell, absKey) {
    if (cell && cell.absentOwn && cell.absentOwn.has(absKey)) return cell;
    const nextAo = new Set(cell && cell.absentOwn ? cell.absentOwn : null);
    nextAo.add(absKey);
    return Object.freeze(Object.assign({}, cell, { absentOwn: D.freezeSet(nextAo) }));
  }

  function deletePropFromObjectCellResult(state, objVal, propName, weak, loc, propKind) {
    if (!objVal || objVal.kind !== D.V.OBJECT || objVal.objId == null) {
      return { state, result: D.opaque([], 'Boolean', loc), failed: false };
    }
    const isSym = propKind === 'symbol';
    const isBuiltinProto = typeof objVal.objId === 'string' && objVal.objId.startsWith('builtin:');
    const absKey = isSym ? ('\x01sym:' + propName) : propName;
    const isUserCtorProto = typeof objVal.objId === 'string' &&
      objVal.objId.endsWith(':proto') &&
      (objVal.objId.startsWith('O:fn:') || objVal.objId.startsWith('O:cls:'));
    const cell = D.overlayGet(state.heap, objVal.objId);
    if (!cell) {
      if (isUserCtorProto && !isSym && propName === 'constructor') {
        const baseProto = Object.freeze({
          kind: 'object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Object',
          origin: loc,
        });
        const nextProto = D.cellWithMeta(baseProto, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
        return { state: replaceHeapCell(state, objVal.objId, nextProto, false), result: D.concrete(true, 'boolean', loc), failed: false };
      }
      if (isBuiltinProto) {
        const baseProto = Object.freeze({
          kind: 'Object',
          fields: Object.freeze(Object.create(null)),
          typeName: objVal.typeName || null,
          origin: null,
        });
        let nextProto = D.cellWithMeta(baseProto, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
        if (!weak && propName !== 'any') nextProto = addAbsentOwnKey(nextProto, absKey);
        return { state: replaceHeapCell(state, objVal.objId, nextProto, false), result: D.concrete(true, 'boolean', loc), failed: false };
      }
      return { state, result: D.opaque([], 'Boolean', loc), failed: false };
    }
    const dataMap = isSym ? 'symbols' : 'fields';
    const getMap = isSym ? 'symbolGetters' : 'getters';
    const setMap = isSym ? 'symbolSetters' : 'setters';
    const hasData = !!(cell[dataMap] && hasOwn(cell[dataMap], propName));
    const hasGet = !!(cell[getMap] && hasOwn(cell[getMap], propName));
    const hasSet = !!(cell[setMap] && hasOwn(cell[setMap], propName));
    const hasImplicitCtor = isUserCtorProto && !isSym && propName === 'constructor' &&
      !D.cellMeta(cell, 'hasDeletedProp');
    const isNonConfig = !!(cell.frozen || cell.sealed ||
      (!isSym && cell.nonConfig && cell.nonConfig.has(propName)) ||
      (!isSym && cell.kind === 'Array' && propName === 'length'));
    if (isNonConfig) {
      if (hasData || hasGet || hasSet || hasImplicitCtor) {
        return { state, result: D.concrete(false, 'boolean', loc), failed: true };
      }
      return { state, result: D.concrete(true, 'boolean', loc), failed: false };
    }
    const appendRestOmit = (c) => {
      if (weak || isSym) return c;
      D.noteAuxMetaRead(state.heap, objVal.objId, D.AUX_META_IS_SUMMARY);
      if (c.isSummary ||
          !(D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'computedWrite'))) {
        return c;
      }
      const prevOmit = D.cellMeta(c, 'restOmit');
      const token = '\0' + propName + '\0';
      const nextOmitStr = (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string')
        ? (prevOmit.value.indexOf(token) !== -1 ? prevOmit.value : prevOmit.value + propName + '\0')
        : token;
      return D.cellWithMeta(c, 'restOmit', D.concrete(nextOmitStr, 'string', loc));
    };
    if (!hasData && !hasGet && !hasSet) {
      const omitted = appendRestOmit(cell);
      if (omitted !== cell || hasImplicitCtor || isBuiltinProto) {
        let nextC = omitted;
        if (!D.cellMeta(nextC, 'hasDeletedProp')) {
          nextC = D.cellWithMeta(nextC, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
        }
        if (isBuiltinProto && !weak && propName !== 'any') {
          nextC = addAbsentOwnKey(nextC, absKey);
        }
        return { state: replaceHeapCell(state, objVal.objId, nextC, false), result: D.concrete(true, 'boolean', loc), failed: false };
      }
      return { state, result: D.concrete(true, 'boolean', loc), failed: false };
    }
    const patch = Object.create(null);
    if (weak) {
      if (!hasData) return { state, result: D.concrete(true, 'boolean', loc), failed: false };
      patch[dataMap] = { [propName]: D.join(cell[dataMap][propName], D.concrete(undefined, undefined, loc)) };
    } else {
      if (hasData) patch[dataMap] = { [propName]: undefined };
      if (hasGet) patch[getMap] = { [propName]: undefined };
      if (hasSet) patch[setMap] = { [propName]: undefined };
    }
    let nextCell = D.cellPatchMaps(cell, patch);
    if (!weak && isSym && cell.nonEnumSymbols && cell.nonEnumSymbols.has(propName)) {
      const nextObj = Object.assign({}, nextCell);
      const s = new Set(cell.nonEnumSymbols); s.delete(propName);
      if (s.size > 0) nextObj.nonEnumSymbols = D.freezeSet(s); else delete nextObj.nonEnumSymbols;
      nextCell = Object.freeze(nextObj);
    }
    if (!weak && !isSym && ((cell.nonEnum && cell.nonEnum.has(propName)) ||
        (cell.nonWritable && cell.nonWritable.has(propName)))) {
      const nextObj = Object.assign({}, nextCell);
      if (cell.nonEnum && cell.nonEnum.has(propName)) {
        const s = new Set(cell.nonEnum); s.delete(propName);
        if (s.size > 0) nextObj.nonEnum = D.freezeSet(s); else delete nextObj.nonEnum;
      }
      if (cell.nonWritable && cell.nonWritable.has(propName)) {
        const s = new Set(cell.nonWritable); s.delete(propName);
        if (s.size > 0) nextObj.nonWritable = D.freezeSet(s); else delete nextObj.nonWritable;
      }
      nextCell = Object.freeze(nextObj);
    }
    if (!isSym) {
      nextCell = appendRestOmit(nextCell);
      if (D.cellMeta(nextCell, 'splitSource') || D.cellMeta(nextCell, 'splitSep')) {
        nextCell = D.cellDeleteMeta(nextCell, 'splitSource', 'splitSep');
      }
      if (!D.cellMeta(nextCell, 'hasDeletedProp')) {
        nextCell = D.cellWithMeta(nextCell, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
      }
    } else if (isBuiltinProto && !D.cellMeta(nextCell, 'hasDeletedProp')) {
      nextCell = D.cellWithMeta(nextCell, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
    }
    if (isBuiltinProto && !weak && propName !== 'any') {
      nextCell = addAbsentOwnKey(nextCell, absKey);
    }
    if (nextCell.denseBounded || nextCell.denseUpToLength) {
      const stripped = Object.assign({}, nextCell);
      delete stripped.denseBounded;
      delete stripped.denseUpToLength;
      nextCell = Object.freeze(stripped);
    }
    return { state: replaceHeapCell(state, objVal.objId, nextCell, false), result: D.concrete(true, 'boolean', loc), failed: false };
  }

  function deletePropFromObjectCell(state, objVal, propName, weak, loc, propKind) {
    return deletePropFromObjectCellResult(state, objVal, propName, weak, loc, propKind).state;
  }

  function deletePropWithProxy(ctx, state, instr, objVal, propName, weak, loc, propKind, keyVal) {
    if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId) {
      return { state, result: D.opaque([], 'Boolean', loc) };
    }
    const cell = D.overlayGet(state.heap, objVal.objId);
    if (cell && cell.kind === 'Proxy') {
      return (async () => {
        const chain = resolveProxyChain(state, objVal, 'deleteProperty');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          if (!weak) {
            return { state: markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc), result: D.bottom() };
          }
          return { state: markMayThrow(state), result: D.bottom() };
        }
        if (chain.revoked) state = markMayThrow(state);
        const multi = weak || (chain.traps.length + chain.targets.length > 1);
        let accRes = null;
        const savedInstrThrew = ctx.step.instrThrew;
        const preDefinite = D.isDefiniteThrow(state);
        let anyNormal = false;
        let anyThrew = false;
        let thrownErr = null;
        let finalized = false;
        try {
          for (const tr of chain.traps) {
            const trapKey = propKind === 'symbol'
              ? (keyVal || Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propName })))
              : D.concrete(propName, 'string', loc);
            ctx.step.instrThrew = false;
            const r = await invokeCalleeValue(
              ctx, state, instr, tr.trap, tr.handler,
              [tr.target, trapKey], loc
            );
            const tDefThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(r.state)));
            ctx.step.instrThrew = false;
            if (tDefThrew) {
              anyThrew = true;
              const pt = D.pendingThrown(r.state);
              if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
              state = D.setMayThrow(D.setDefiniteThrow(r.state, preDefinite), true);
            } else {
              anyNormal = true;
              state = r.state;
              const trBool = D.truthiness(r.value);
              const resV = trBool === null
                ? D.opaque([], 'Boolean', loc)
                : D.concrete(trBool, 'boolean', loc);
              if (trBool !== true) state = markMayThrow(state);
              accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
            }
          }
          for (const tgt of chain.targets) {
            anyNormal = true;
            const dr = deletePropFromObjectCellResult(state, tgt, propName, multi, loc, propKind);
            state = dr.state;
            if (dr.failed) state = markMayThrow(state);
            accRes = accRes ? D.join(accRes, dr.result, ctx.typeDB) : dr.result;
          }
          finalized = true;
          if (anyThrew && !anyNormal && !weak) {
            ctx.step.instrThrew = savedInstrThrew;
            return { state: markDefiniteThrow(ctx, state, thrownErr || D.pendingThrown(state) || D.opaque([], 'TypeError', loc), loc), result: D.bottom() };
          }
          ctx.step.instrThrew = savedInstrThrew;
          if (anyThrew) state = D.setMayThrow(D.setDefiniteThrow(state, preDefinite), true);
          return { state, result: accRes || D.opaque([], 'Boolean', loc) };
        } finally {
          if (!finalized) ctx.step.instrThrew = savedInstrThrew;
        }
      })();
    }
    if (typeof objVal.objId === 'string' && objVal.objId.startsWith('builtin:')) {
      if (ctx) {
        if (!ctx.tamper.builtinProtoTouched && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, objVal, propName, 'delete-prop');
        }
        ctx.tamper.builtinProtoTouched = true;
      }
      const baseCell = cell || Object.freeze({
        kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: null, origin: null,
      });
      if (!D.cellMeta(baseCell, 'hasDeletedProp')) {
        state = replaceHeapCell(state, objVal.objId, D.cellWithMeta(baseCell, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
      }
    }
    const dr = deletePropFromObjectCellResult(state, objVal, propName, weak, loc, propKind);
    let nextState = dr.state;
    if (propKind !== 'symbol') {
      nextState = domCellDeleteSingletonKeys(ctx, nextState, objVal.objId, { prefix: propName, suffix: propName });
    }
    if (dr.failed) nextState = markMayThrow(nextState);
    return { state: nextState, result: dr.result };
  }

  function domCellDeleteSingletonKeys(ctx, state, domCell, delPat) {
    const dcell = D.overlayGet(state.heap, domCell);
    if (!dcell || !dcell.meta) return state;
    const delKeys = [];
    for (const mk in dcell.meta) {
      if (!mk.startsWith('sk:')) continue;
      const sid = mk.slice(3);
      const pat = ctx.alloc.singletonKeyPatterns.get(sid) || null;
      if (!delPat || strPatternsCouldOverlap(pat, delPat)) delKeys.push(mk);
    }
    if (delKeys.length === 0) return state;
    return replaceHeapCell(state, domCell, D.cellDeleteMeta(dcell, ...delKeys), false);
  }

  function hasProxyVariant(ctx, state, variants) {
    if (!ctx || !ctx.tamper || !ctx.tamper.hasProxy) return false;
    for (let i = 0; i < variants.length; i++) {
      const v = variants[i];
      if (v && v.kind === D.V.OBJECT && v.objId) {
        const vc = D.overlayGetRaw(state.heap, v.objId);
        if (vc && vc.kind === 'Proxy') return true;
      }
    }
    return false;
  }

  function deleteGlobalOrBoundCell(ctx, state, v, propNames, isSymKey, weak, loc) {
    if (!ctx || !v) return null;
    let cellId = null;
    let isGlobal = false;
    let globalTypeName = null;
    if (v.kind === D.V.BOUND_METHOD) {
      cellId = boundMethodCellKey(v);
    } else if (v.kind === D.V.OPAQUE && !v.domCell && typeof v.typeName === 'string' &&
        v.typeName.startsWith('Global') && ctx.typeDB) {
      const bName = TDB.builtinNameOf(ctx.typeDB, v);
      if (bName) {
        cellId = 'dom:global:' + bName;
        isGlobal = true;
        globalTypeName = v.typeName;
      }
    }
    if (!cellId) return null;
    if (ctx.tamper) ctx.tamper.builtinProtoTouched = true;
    const baseCell = D.overlayGet(state.heap, cellId) || Object.freeze({
      kind: 'Object',
      fields: Object.freeze(Object.create(null)),
      typeName: isGlobal ? globalTypeName : 'Function',
      origin: null,
    });
    if (!propNames) {
      let nextCell = baseCell;
      if (!D.cellMeta(nextCell, 'hasDeletedProp')) {
        nextCell = D.cellWithMeta(nextCell, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
      }
      return { state: replaceHeapCell(state, cellId, nextCell, false), result: D.opaque([], 'Boolean', loc) };
    }
    const td = (isGlobal && ctx.typeDB && ctx.typeDB.types) ? ctx.typeDB.types[globalTypeName] : null;
    const hasNonConfigProto = !!(td && !td.noPrototype && (td.construct || td.prototypeName));
    const nonConfigConsts = isGlobal ? GLOBAL_NON_WRITABLE_CONSTANTS[globalTypeName] : null;
    let nextState = state;
    let curCell = baseCell;
    let accRes = null;
    const dataMap = isSymKey ? 'symbols' : 'fields';
    const getMap = isSymKey ? 'symbolGetters' : 'getters';
    const setMap = isSymKey ? 'symbolSetters' : 'setters';
    for (let pi = 0; pi < propNames.length; pi++) {
      const pn = propNames[pi];
      if (!isSymKey && isGlobal &&
          ((pn === 'prototype' && hasNonConfigProto) || (nonConfigConsts && nonConfigConsts.has(pn)))) {
        nextState = markMayThrow(nextState);
        const fRes = D.concrete(false, 'boolean', loc);
        accRes = accRes ? D.join(accRes, fRes, ctx.typeDB) : fRes;
        continue;
      }
      if (curCell.frozen || curCell.sealed || (!isSymKey && curCell.nonConfig && curCell.nonConfig.has(pn))) {
        nextState = markMayThrow(nextState);
        const fRes = D.concrete(false, 'boolean', loc);
        accRes = accRes ? D.join(accRes, fRes, ctx.typeDB) : fRes;
        continue;
      }
      const hasData = !!(curCell[dataMap] && hasOwn(curCell[dataMap], pn));
      const hasGet = !!(curCell[getMap] && hasOwn(curCell[getMap], pn));
      const hasSet = !!(curCell[setMap] && hasOwn(curCell[setMap], pn));
      if (hasData || hasGet || hasSet) {
        const patch = Object.create(null);
        if (weak) {
          if (hasData) patch[dataMap] = { [pn]: D.join(curCell[dataMap][pn], D.concrete(undefined, undefined, loc)) };
        } else {
          if (hasData) patch[dataMap] = { [pn]: undefined };
          if (hasGet) patch[getMap] = { [pn]: undefined };
          if (hasSet) patch[setMap] = { [pn]: undefined };
        }
        if (Object.keys(patch).length > 0) curCell = D.cellPatchMaps(curCell, patch);
      }
      if (!D.cellMeta(curCell, 'hasDeletedProp')) {
        curCell = D.cellWithMeta(curCell, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
      }
      if (!weak && pn !== 'any') {
        const absKey = isSymKey ? ('\x01sym:' + pn) : pn;
        curCell = addAbsentOwnKey(curCell, absKey);
      }
      const tRes = D.concrete(true, 'boolean', loc);
      accRes = accRes ? D.join(accRes, tRes, ctx.typeDB) : tRes;
    }
    if (curCell !== baseCell || !D.overlayGet(nextState.heap, cellId)) {
      nextState = replaceHeapCell(nextState, cellId, curCell, false);
    }
    return { state: nextState, result: accRes || D.opaque([], 'Boolean', loc) };
  }

  function applyDeleteProp(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = D.getReg(state, instr.object);
    if (!obj) return instr.dest != null ? D.setReg(state, instr.dest, D.opaque([], 'Boolean', loc)) : state;
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      const st = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return instr.dest != null ? D.setReg(st, instr.dest, D.bottom()) : st;
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    const variants = D.disjunctVariants(obj);
    const weak = variants.length > 1;
    const runVariantSync = (v, nextState, accRes) => {
      if (v && v.kind === D.V.OPAQUE && v.domCell && instr.propKind !== 'symbol') {
        if (v.typeName === 'DOMStringMap') {
          nextState = domCellDeleteDatasetKey(nextState, v.domCell, instr.propName, weak, loc, ctx.typeDB);
          nextState = markDomAttrsDirty(nextState, v, instr.propName, false);
          accRes = accRes ? D.join(accRes, D.concrete(true, 'boolean', loc), ctx.typeDB) : D.concrete(true, 'boolean', loc);
        } else {
          nextState = domCellDeleteSingletonKeys(ctx, nextState, v.domCell, { prefix: instr.propName, suffix: instr.propName });
          const resV = D.opaque([], 'Boolean', loc);
          accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
        }
      } else if (v && v.kind !== D.V.BOTTOM && !isDefinitelyNullishVariant(v)) {
        const gbRes = deleteGlobalOrBoundCell(ctx, nextState, v, [instr.propName], instr.propKind === 'symbol', weak, loc);
        if (gbRes) {
          nextState = gbRes.state;
        }
        if (ctx && instr.propKind !== 'symbol' &&
            (v.kind === D.V.TOP || v.kind === D.V.BOUND_METHOD || (v.kind === D.V.OPAQUE && !v.domCell &&
              (v.jsonDecoded || v.jsonOrProto || !v.typeName || v.typeName === 'Object' || v.typeName === 'Array' ||
               v.typeName === 'Function' || (typeof v.typeName === 'string' && v.typeName.startsWith('Global')))))) {
          if (!ctx.opaque.jsonPropDeleted && ctx.profiler) {
            profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropDeleted', loc, v, instr.propName, 'delete-prop');
          }
          ctx.opaque.jsonPropDeleted = true;
          ctx.opaque.jsonPropDeletedEpoch = (ctx.opaque.jsonPropDeletedEpoch || 0) + 1;
          nextState = D.stripKeyFreshFromState(nextState, true);
          if ((v.kind === D.V.TOP || (!v.notArray && (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array'))) &&
              /^(?:0|[1-9]\d*)$/.test(instr.propName) && Number(instr.propName) < 4294967295) {
            ctx.opaque.arraySparseMutated = true;
          }
        }
        const resV = gbRes ? gbRes.result : D.opaque([], 'Boolean', loc);
        accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
      }
      return { state: nextState, accRes };
    };
    if (hasProxyVariant(ctx, state, variants)) {
      return (async () => {
        let nextState = state;
        let accRes = null;
        for (const v of variants) {
          if (v && v.kind === D.V.OBJECT) {
            const r = await deletePropWithProxy(ctx, nextState, instr, v, instr.propName, weak, loc, instr.propKind);
            nextState = r.state;
            accRes = accRes ? D.join(accRes, r.result, ctx.typeDB) : r.result;
          } else {
            const sr = runVariantSync(v, nextState, accRes);
            nextState = sr.state;
            accRes = sr.accRes;
          }
        }
        if (instr.dest != null) {
          nextState = D.setReg(nextState, instr.dest, accRes || D.concrete(true, 'boolean', loc));
        }
        return nextState;
      })();
    }
    let nextState = state;
    let accRes = null;
    for (const v of variants) {
      if (v && v.kind === D.V.OBJECT) {
        const r = deletePropWithProxy(ctx, nextState, instr, v, instr.propName, weak, loc, instr.propKind);
        nextState = r.state;
        accRes = accRes ? D.join(accRes, r.result, ctx.typeDB) : r.result;
      } else {
        const sr = runVariantSync(v, nextState, accRes);
        nextState = sr.state;
        accRes = sr.accRes;
      }
    }
    if (instr.dest != null) {
      nextState = D.setReg(nextState, instr.dest, accRes || D.concrete(true, 'boolean', loc));
    }
    return nextState;
  }

  function applyDeleteIndexPostCoerce(ctx, state, instr, obj, key, loc) {
    const isSymKey = !!(key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
    let propNames = null;
    if (isSymKey) {
      propNames = [key.symbolName || 'any'];
    } else if (key.kind === D.V.CONCRETE) {
      propNames = [String(key.value)];
    } else if (key.kind === D.V.ONE_OF && key.values && key.values.length > 0) {
      propNames = key.values.map(v => String(v));
    } else if (key.kind === D.V.DISJUNCT && Array.isArray(key.variants) && key.variants.length > 0) {
      const names = [];
      const seen = new Set();
      let allFinite = true;
      for (let ki = 0; ki < key.variants.length; ki++) {
        const kv = key.variants[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.CONCRETE && typeof kv.value !== 'symbol' &&
            (kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function'))) {
          const s = String(kv.value);
          if (!seen.has(s)) { seen.add(s); names.push(s); }
        } else if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0 &&
            kv.values.every(x => typeof x !== 'symbol' && (x === null || (typeof x !== 'object' && typeof x !== 'function')))) {
          for (let vi = 0; vi < kv.values.length; vi++) {
            const s = String(kv.values[vi]);
            if (!seen.has(s)) { seen.add(s); names.push(s); }
          }
        } else {
          allFinite = false;
          break;
        }
      }
      if (allFinite && names.length > 0) propNames = names;
    }
    const variants = D.disjunctVariants(obj);
    const hasProxy = hasProxyVariant(ctx, state, variants);
    if (!propNames) {
      const runNonProxyUnknownKey = (v, nextState) => {
        if (v && v.kind === D.V.OBJECT && v.objId) {
          const vc = D.overlayGet(nextState.heap, v.objId);
          if (vc && (vc.frozen || vc.sealed || vc.nonConfig)) {
            nextState = markMayThrow(nextState);
          } else if (typeof v.objId === 'string' && v.objId.startsWith('builtin:')) {
            if (ctx) {
              if (!ctx.tamper.builtinProtoTouched && ctx.profiler) {
                profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, v, key, 'delete-index');
              }
              ctx.tamper.builtinProtoTouched = true;
            }
            const baseVc = vc || Object.freeze({
              kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: null, origin: null,
            });
            if (!D.cellMeta(baseVc, 'hasDeletedProp')) {
              nextState = replaceHeapCell(nextState, v.objId, D.cellWithMeta(baseVc, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
            }
          } else if (vc && !isSymKey) {
            let nextVc = vc;
            if (D.cellMeta(nextVc, 'splitSource') || D.cellMeta(nextVc, 'splitSep')) {
              nextVc = D.cellDeleteMeta(nextVc, 'splitSource', 'splitSep');
            }
            if (!D.cellMeta(nextVc, 'hasDeletedProp')) {
              nextVc = D.cellWithMeta(nextVc, 'hasDeletedProp', D.concrete(true, 'boolean', loc));
            }
            if (nextVc !== vc) {
              nextState = replaceHeapCell(nextState, v.objId, nextVc, false);
            }
            nextState = domCellDeleteSingletonKeys(ctx, nextState, v.objId, strPatternOfKey(key));
          } else if (!vc && !isSymKey && typeof v.objId === 'string' &&
              v.objId.endsWith(':proto') && (v.objId.startsWith('O:fn:') || v.objId.startsWith('O:cls:'))) {
            const baseProto = Object.freeze({
              kind: 'object',
              fields: Object.freeze(Object.create(null)),
              typeName: 'Object',
              origin: loc,
            });
            nextState = replaceHeapCell(nextState, v.objId, D.cellWithMeta(baseProto, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
          }
        } else if (!isSymKey && v && v.kind === D.V.OPAQUE && v.domCell) {
          nextState = domCellDeleteSingletonKeys(ctx, nextState, v.domCell, strPatternOfKey(key));
          if (v.typeName === 'DOMStringMap') {
            nextState = markDomAttrsDirty(nextState, v, null, false);
          }
        } else if (v && v.kind !== D.V.BOTTOM) {
          const gbRes = deleteGlobalOrBoundCell(ctx, nextState, v, null, isSymKey, true, loc);
          if (gbRes) nextState = gbRes.state;
          if (ctx && !isSymKey &&
              (v.kind === D.V.TOP || v.kind === D.V.BOUND_METHOD || (v.kind === D.V.OPAQUE && !v.domCell &&
                (v.jsonDecoded || v.jsonOrProto || !v.typeName || v.typeName === 'Object' || v.typeName === 'Array' ||
                 v.typeName === 'Function' || (typeof v.typeName === 'string' && v.typeName.startsWith('Global')))))) {
            if (!ctx.opaque.jsonPropDeleted && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropDeleted', loc, v, key, 'delete-index');
            }
            ctx.opaque.jsonPropDeleted = true;
            ctx.opaque.jsonPropDeletedEpoch = (ctx.opaque.jsonPropDeletedEpoch || 0) + 1;
            nextState = D.stripKeyFreshFromState(nextState, true);
            if (v.kind === D.V.TOP || (!v.notArray && (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array'))) {
              ctx.opaque.arraySparseMutated = true;
            }
          }
        }
        return nextState;
      };
      if (hasProxy) {
        return (async () => {
          let nextState = state;
          let accRes = null;
          const savedInstrThrew = ctx.step.instrThrew;
          const preDefinite = D.isDefiniteThrow(nextState);
          let anyNormal = false;
          let anyThrew = false;
          let thrownErr = null;
          let finalized = false;
          try {
            for (const v of variants) {
              if (v && v.kind === D.V.OBJECT && v.objId) {
                const vc = D.overlayGet(nextState.heap, v.objId);
                if (vc && vc.kind === 'Proxy') {
                  const chain = resolveProxyChain(nextState, v, 'deleteProperty');
                  if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                    anyThrew = true;
                    const te = D.opaque([], 'TypeError', loc);
                    thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
                    nextState = markMayThrow(nextState);
                    continue;
                  }
                  if (chain.revoked) nextState = markMayThrow(nextState);
                  const trapKey = toProxyTrapKey(ctx, nextState, key, loc);
                  for (const tr of chain.traps) {
                    ctx.step.instrThrew = false;
                    const r = await invokeCalleeValue(ctx, nextState, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
                    const tDefThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(r.state)));
                    ctx.step.instrThrew = false;
                    if (tDefThrew) {
                      anyThrew = true;
                      const pt = D.pendingThrown(r.state);
                      if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
                      nextState = D.setMayThrow(D.setDefiniteThrow(r.state, preDefinite), true);
                      continue;
                    }
                    anyNormal = true;
                    nextState = r.state;
                    if (!r.value || r.value.kind === D.V.BOTTOM) continue;
                    const trBool = D.truthiness(r.value);
                    const resV = trBool === null ? D.opaque([], 'Boolean', loc) : D.concrete(trBool, 'boolean', loc);
                    if (trBool !== true) nextState = markMayThrow(nextState);
                    accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
                  }
                  if (chain.targets.length > 0) anyNormal = true;
                  continue;
                }
              }
              anyNormal = true;
              nextState = runNonProxyUnknownKey(v, nextState);
            }
            finalized = true;
            if (anyThrew && !anyNormal) {
              ctx.step.instrThrew = savedInstrThrew;
              const st = markDefiniteThrow(ctx, nextState, thrownErr || D.pendingThrown(nextState) || D.opaque([], 'TypeError', loc), loc);
              return instr.dest != null ? D.setReg(st, instr.dest, D.bottom()) : st;
            }
            ctx.step.instrThrew = savedInstrThrew;
            if (anyThrew) nextState = D.setMayThrow(D.setDefiniteThrow(nextState, preDefinite), true);
            if (instr.dest != null) {
              nextState = D.setReg(nextState, instr.dest, accRes || D.opaque([], 'Boolean', loc));
            }
            return nextState;
          } finally {
            if (!finalized) ctx.step.instrThrew = savedInstrThrew;
          }
        })();
      }
      let nextState = state;
      for (const v of variants) {
        nextState = runNonProxyUnknownKey(v, nextState);
      }
      if (instr.dest != null) {
        nextState = D.setReg(nextState, instr.dest, D.opaque([], 'Boolean', loc));
      }
      return nextState;
    }
    const weak = variants.length > 1 || propNames.length > 1 || (isSymKey && !key.symbolName);
    const runKnownNonObj = (v, nextState, accRes) => {
      if (!isSymKey && v && v.kind === D.V.OPAQUE && v.domCell) {
        if (v.typeName === 'DOMStringMap') {
          for (const pn of propNames) {
            nextState = domCellDeleteDatasetKey(nextState, v.domCell, pn, weak, loc, ctx.typeDB);
          }
          nextState = markDomAttrsDirty(nextState, v, null, false);
          accRes = accRes ? D.join(accRes, D.concrete(true, 'boolean', loc), ctx.typeDB) : D.concrete(true, 'boolean', loc);
        } else {
          for (const pn of propNames) {
            nextState = domCellDeleteSingletonKeys(ctx, nextState, v.domCell, { prefix: pn, suffix: pn });
          }
          const resV = D.opaque([], 'Boolean', loc);
          accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
        }
      } else if (v && v.kind !== D.V.BOTTOM &&
          !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))) {
        const gbRes = deleteGlobalOrBoundCell(ctx, nextState, v, propNames, isSymKey, weak, loc);
        if (gbRes) {
          nextState = gbRes.state;
        }
        if (ctx && !isSymKey &&
            (v.kind === D.V.TOP || v.kind === D.V.BOUND_METHOD || (v.kind === D.V.OPAQUE && !v.domCell &&
              (v.jsonDecoded || v.jsonOrProto || !v.typeName || v.typeName === 'Object' || v.typeName === 'Array' ||
               v.typeName === 'Function' || (typeof v.typeName === 'string' && v.typeName.startsWith('Global')))))) {
          if (!ctx.opaque.jsonPropDeleted && ctx.profiler) {
            profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropDeleted', loc, v, key, 'delete-index-known');
          }
          ctx.opaque.jsonPropDeleted = true;
          ctx.opaque.jsonPropDeletedEpoch = (ctx.opaque.jsonPropDeletedEpoch || 0) + 1;
          nextState = D.stripKeyFreshFromState(nextState, true);
          if ((v.kind === D.V.TOP || (!v.notArray && (!v.typeName || v.typeName === 'Object' || v.typeName === 'Array'))) &&
              propNames.some(pn => /^(?:0|[1-9]\d*)$/.test(pn) && Number(pn) < 4294967295)) {
            ctx.opaque.arraySparseMutated = true;
          }
        }
        const resV = gbRes ? gbRes.result : D.opaque([], 'Boolean', loc);
        accRes = accRes ? D.join(accRes, resV, ctx.typeDB) : resV;
      }
      return { state: nextState, accRes };
    };
    if (hasProxy) {
      return (async () => {
        let nextState = state;
        let accRes = null;
        for (const v of variants) {
          if (v && v.kind === D.V.OBJECT) {
            for (const pn of propNames) {
              const r = await deletePropWithProxy(ctx, nextState, instr, v, pn, weak, loc, isSymKey ? 'symbol' : undefined, isSymKey ? key : undefined);
              nextState = r.state;
              accRes = accRes ? D.join(accRes, r.result, ctx.typeDB) : r.result;
            }
          } else {
            const sr = runKnownNonObj(v, nextState, accRes);
            nextState = sr.state;
            accRes = sr.accRes;
          }
        }
        if (instr.dest != null) {
          nextState = D.setReg(nextState, instr.dest, accRes || D.concrete(true, 'boolean', loc));
        }
        return nextState;
      })();
    }
    let nextState = state;
    let accRes = null;
    for (const v of variants) {
      if (v && v.kind === D.V.OBJECT) {
        for (const pn of propNames) {
          const r = deletePropWithProxy(ctx, nextState, instr, v, pn, weak, loc, isSymKey ? 'symbol' : undefined, isSymKey ? key : undefined);
          nextState = r.state;
          accRes = accRes ? D.join(accRes, r.result, ctx.typeDB) : r.result;
        }
      } else {
        const sr = runKnownNonObj(v, nextState, accRes);
        nextState = sr.state;
        accRes = sr.accRes;
      }
    }
    if (instr.dest != null) {
      nextState = D.setReg(nextState, instr.dest, accRes || D.concrete(true, 'boolean', loc));
    }
    return nextState;
  }

  function applyDeleteIndex(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = D.getReg(state, instr.object);
    const key = D.getReg(state, instr.key);
    if (!obj || !key) return instr.dest != null ? D.setReg(state, instr.dest, D.opaque([], 'Boolean', loc)) : state;
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      const st = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return instr.dest != null ? D.setReg(st, instr.dest, D.bottom()) : st;
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    if (key.kind === D.V.OBJECT && key.objId) {
      return (async () => {
        const kr = await coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
        return applyDeleteIndexPostCoerce(ctx, kr.state, instr, obj, kr.value || key, loc);
      })();
    }
    return applyDeleteIndexPostCoerce(ctx, state, instr, obj, key, loc);
  }

  return {
    applyDeleteIndex,
    applyDeleteProp,
    deletePropFromObjectCell,
    deletePropWithProxy,
  };
}

module.exports = Object.freeze({
  createDeleteProp,
});
