// transfer/props/json-closure.js — JSON-decoded object closure tracking,
// custom-prototype meta checks, and escaped-cell verification extracted from
// transfer/props/set-prop.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { profilerRecordPrecisionEvent } = require('../../pipeline/context.js');
const { hasOwn } = require('../primitives.js');

// True iff `val` could introduce a non-plain-JSON `[[Prototype]]` when assigned
// to `__proto__` (ECMA-262 Annex B §B.2.2.1.2 ignores primitives, and `null`,
// plain `{}`/`[]` inheriting standard prototypes, or `jsonDecoded` objects
// can never introduce custom constructor prototypes like Date/RegExp/Buffer).
function valueCanIntroduceCustomProto(state, val, _seenOids, forToStringTag, diag) {
  if (!val || val.kind === D.V.BOTTOM) return false;
  const seen = _seenOids || new Set();
  const vs = D.disjunctVariants(val);
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE) {
      if (v.value !== null && (typeof v.value === 'object' || typeof v.value === 'function')) {
        if (diag) diag.reason = 'concrete-obj:' + typeof v.value;
        return true;
      }
      continue;
    }
    if (v.kind === D.V.ONE_OF) {
      if (Array.isArray(v.values) && v.values.some(x => x !== null && (typeof x === 'object' || typeof x === 'function'))) {
        if (diag) diag.reason = 'oneOf-obj';
        return true;
      }
      continue;
    }
    if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) continue;
    if (v.kind === D.V.OPAQUE) {
      if (v.jsonDecoded || v.jsonOrProto) continue;
      const tns = (v.typeName || (v.typeNames && v.typeNames.size > 0)) ? D.allTypeNames(v) : null;
      if (tns && tns.size > 0) {
        let allSafe = true;
        for (const tn of tns) {
          if (tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
              tn === 'Symbol' || tn === 'BigInt' || tn === 'Function' ||
              tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
              tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
              tn === 'GlobalNumber' || tn === 'GlobalBoolean') continue;
          allSafe = false;
          break;
        }
        if (allSafe) continue;
      }
      if (diag) diag.reason = 'opaque:' + (v.typeName || '?');
      return true;
    }
    if (v.kind === D.V.BOUND_METHOD || v.boundCall) continue;
    if (v.kind === D.V.OBJECT && v.objId) {
      if (v.objId === 'builtin:Object.prototype' || v.objId === 'builtin:Array.prototype' ||
          v.objId === 'builtin:Function.prototype' || v.objId === 'builtin:String.prototype' ||
          v.objId === 'builtin:Number.prototype' || v.objId === 'builtin:Boolean.prototype') continue;
      if (seen.has(v.objId)) continue;
      seen.add(v.objId);
      const c = state && state.heap ? D.overlayGet(state.heap, v.objId) : null;
      if (c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' ||
          c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean') &&
          !c.classChain) {
        const cMetaClean = forToStringTag
          ? (!D.cellMeta(c, 'anySymbol') &&
             !(c.symbols && (hasOwn(c.symbols, 'toStringTag') || hasOwn(c.symbols, 'any'))) &&
             !(c.symbolGetters && (hasOwn(c.symbolGetters, 'toStringTag') || hasOwn(c.symbolGetters, 'any'))))
          : (!(c.getters && Object.keys(c.getters).length > 0) &&
             !(c.setters && Object.keys(c.setters).length > 0) &&
             !(c.symbolGetters && Object.keys(c.symbolGetters).length > 0) &&
             !(c.symbolSetters && Object.keys(c.symbolSetters).length > 0) &&
             !(c.symbols && Object.keys(c.symbols).length > 0) && !D.cellMeta(c, 'anySymbol'));
        if (cMetaClean) {
          const po = D.cellMeta(c, 'protoOpaque');
          const protoOpaqueOk = c.protoUnknown
            ? !!(po && po.kind !== D.V.BOTTOM && !valueCanIntroduceCustomProto(state, po, seen, forToStringTag, diag))
            : !(po && po.kind !== D.V.BOTTOM && valueCanIntroduceCustomProto(state, po, seen, forToStringTag, diag));
          if (protoOpaqueOk) {
            const ps = D.cellProtos(c);
            let allProtosSafe = true;
            for (let pi = 0; pi < ps.length; pi++) {
              const p = ps[pi];
              if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
                  p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
                  p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype') continue;
              if (typeof p !== 'string' || valueCanIntroduceCustomProto(state, D.objectRef(p, null, null), seen, forToStringTag, diag)) {
                if (diag && !diag.reason) diag.reason = 'proto:' + String(p);
                allProtosSafe = false;
                break;
              }
            }
            if (allProtosSafe) continue;
          } else if (diag) {
            diag.reason = v.objId + '.protoOpaque(' + (diag.reason || 'unbounded') + ')';
          }
        } else if (diag) {
          const syms = c.symbols ? Object.keys(c.symbols).join(',') : '';
          diag.reason = v.objId + '.meta(syms=' + syms + ',anySym=' + !!D.cellMeta(c, 'anySymbol') + ')';
        }
      } else if (diag) {
        diag.reason = v.objId + '.kind=' + (c ? (c.kind + (c.classChain ? '+cls' : '')) : 'missing');
      }
      return true;
    }
    if (diag) diag.reason = 'kind:' + v.kind;
    return true;
  }
  return false;
}

function valueStaysInJsonClosure(state, val, allowProtoFn, _seenOids, diag) {
  if (!val || val.kind === D.V.BOTTOM) return true;
  const seen = _seenOids || new Set();
  const vs = D.disjunctVariants(val);
  for (let i = 0; i < vs.length; i++) {
    const vv = vs[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.CONCRETE) {
      if (vv.value !== null && (typeof vv.value === 'object' || typeof vv.value === 'function' ||
          typeof vv.value === 'symbol' || typeof vv.value === 'bigint')) {
        if (diag) diag.reason = 'concrete:' + typeof vv.value;
        return false;
      }
      continue;
    }
    if (vv.kind === D.V.ONE_OF) {
      if (!Array.isArray(vv.values) || !vv.values.every(x =>
          x === null || (typeof x !== 'object' && typeof x !== 'function' &&
          typeof x !== 'symbol' && typeof x !== 'bigint'))) {
        if (diag) diag.reason = 'oneOf-non-json';
        return false;
      }
      continue;
    }
    if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
    if (allowProtoFn && (vv.kind === D.V.BOUND_METHOD || vv.boundCall)) continue;
    if (vv.kind === D.V.OPAQUE) {
      if (vv.jsonDecoded) continue;
      if (allowProtoFn && vv.jsonOrProto) continue;
      const tns = (vv.typeName || (vv.typeNames && vv.typeNames.size > 0)) ? D.allTypeNames(vv) : null;
      if (tns && tns.size > 0) {
        let allOk = true;
        for (const tn of tns) {
          if (tn === 'String' || tn === 'Number' || tn === 'Boolean') continue;
          if (allowProtoFn && (tn === 'Function' ||
              tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
              tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
              tn === 'GlobalNumber' || tn === 'GlobalBoolean')) continue;
          allOk = false;
          break;
        }
        if (allOk) continue;
      }
      if (diag) diag.reason = 'opaque:' + (vv.typeName || '?') + (vv.jsonOrProto ? ':JP' : '');
      return false;
    }
    if (vv.kind === D.V.OBJECT && vv.objId) {
      if (vv.objId === 'builtin:Object.prototype' || vv.objId === 'builtin:Array.prototype' ||
          vv.objId === 'builtin:Function.prototype' || vv.objId === 'builtin:String.prototype' ||
          vv.objId === 'builtin:Number.prototype' || vv.objId === 'builtin:Boolean.prototype') {
        if (allowProtoFn) continue;
        if (diag) diag.reason = 'builtin-proto:' + vv.objId;
        return false;
      }
      if (typeof vv.objId === 'string' && vv.objId.startsWith('builtin:')) {
        if (diag) diag.reason = 'builtin:' + vv.objId;
        return false;
      }
      if (seen.has(vv.objId)) continue;
      seen.add(vv.objId);
      const vc = state && state.heap ? D.overlayGet(state.heap, vv.objId) : null;
      if (!vc || vc.isDomCell) {
        if (diag) diag.reason = vv.objId + ':' + (!vc ? 'missing' : 'domCell');
        return false;
      }
      const okKind = vc.kind === 'Object' || vc.kind === 'object' || vc.kind === 'Array' ||
        (allowProtoFn && (vc.kind === 'String' || vc.kind === 'Number' || vc.kind === 'Boolean'));
      if (!okKind) {
        if (diag) diag.reason = vv.objId + '.kind=' + vc.kind;
        return false;
      }
      if (vc.classChain) {
        if (diag) diag.reason = vv.objId + '.classChain';
        return false;
      }
      if (!allowProtoFn) {
        if (state && state.heap) D.noteAuxMetaRead(state.heap, vv.objId, D.AUX_META_HAS_NON_WRITABLE);
        if (vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
            (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
            (vc.meta && vc.meta.hasNonWritable)) {
          if (diag) diag.reason = vv.objId + '.nonWritableOrFrozen';
          return false;
        }
      }
      const po = D.cellMeta(vc, 'protoOpaque');
      if (vc.protoUnknown) {
        if (!po || po.kind === D.V.BOTTOM || !valueStaysInJsonClosure(state, po, allowProtoFn, seen, diag)) {
          if (diag) diag.reason = vv.objId + '.protoOpaque->' + (diag.reason || 'unbounded');
          return false;
        }
      } else if (po && po.kind !== D.V.BOTTOM && !valueStaysInJsonClosure(state, po, allowProtoFn, seen, diag)) {
        if (diag) diag.reason = vv.objId + '.protoOpaque->' + (diag.reason || '?');
        return false;
      }
      const okTypeName = !vc.typeName || vc.typeName === 'Object' || vc.typeName === 'object' || vc.typeName === 'Array' ||
        (allowProtoFn && (vc.typeName === 'String' || vc.typeName === 'Number' || vc.typeName === 'Boolean'));
      if (!okTypeName) {
        if (diag) diag.reason = vv.objId + '.typeName=' + vc.typeName;
        return false;
      }
      if (vc.getters && Object.keys(vc.getters).length > 0) { if (diag) diag.reason = vv.objId + '.getters'; return false; }
      if (vc.setters && Object.keys(vc.setters).length > 0) { if (diag) diag.reason = vv.objId + '.setters'; return false; }
      if (vc.symbolGetters && Object.keys(vc.symbolGetters).length > 0) { if (diag) diag.reason = vv.objId + '.symbolGetters'; return false; }
      if (vc.symbolSetters && Object.keys(vc.symbolSetters).length > 0) { if (diag) diag.reason = vv.objId + '.symbolSetters'; return false; }
      if (D.cellMeta(vc, 'anySymbol')) { if (diag) diag.reason = vv.objId + '.anySymbol'; return false; }
      if (vc.symbols) {
        const sks = Object.keys(vc.symbols);
        if (sks.length > 0) {
          if (!allowProtoFn) { if (diag) diag.reason = vv.objId + '.symbols:' + sks.join(','); return false; }
          for (let si = 0; si < sks.length; si++) {
            const sk = sks[si];
            if (sk !== 'iterator' && sk !== 'unscopables' && sk !== 'hasInstance' && sk !== 'species') {
              if (diag) diag.reason = vv.objId + '.symbol:' + sk;
              return false;
            }
            if (!valueStaysInJsonClosure(state, vc.symbols[sk], true, seen, diag)) {
              if (diag) diag.reason = vv.objId + '.symbol[' + sk + ']->' + (diag.reason || '?');
              return false;
            }
          }
        }
      }
      const ps = D.cellProtoIds(vc);
      for (let pi = 0; pi < ps.length; pi++) {
        const p = ps[pi];
        if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype') continue;
        if (allowProtoFn && (p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype')) continue;
        if (typeof p !== 'string' || !valueStaysInJsonClosure(state, D.objectRef(p, null, null), allowProtoFn, seen, diag)) {
          if (diag) diag.reason = vv.objId + '.proto(' + String(p) + ')->' + (diag.reason || '?');
          return false;
        }
      }
      if (D.cellMeta(vc, 'any') && !valueStaysInJsonClosure(state, D.cellMeta(vc, 'any'), allowProtoFn, seen, diag)) {
        if (diag) diag.reason = vv.objId + '.any->' + (diag.reason || '?');
        return false;
      }
      if (D.cellMeta(vc, 'computedWrite') && !valueStaysInJsonClosure(state, D.cellMeta(vc, 'computedWrite'), allowProtoFn, seen, diag)) {
        if (diag) diag.reason = vv.objId + '.cw->' + (diag.reason || '?');
        return false;
      }
      if (vc.fields) {
        for (const fk in vc.fields) {
          if (!valueStaysInJsonClosure(state, vc.fields[fk], allowProtoFn, seen, diag)) {
            if (diag) diag.reason = vv.objId + '.field[' + fk + ']->' + (diag.reason || '?');
            return false;
          }
        }
      }
      continue;
    }
    if (diag) diag.reason = 'kind:' + vv.kind;
    return false;
  }
  return true;
}

function cellHasCustomProtoForMeta(state, vc, forToStringTag, diag) {
  const po = D.cellMeta(vc, 'protoOpaque');
  if (vc.protoUnknown) {
    if (!po || po.kind === D.V.BOTTOM) {
      if (vc.protoMayHaveAccessors !== false) {
        if (diag) diag.reason = 'protoUnknown(unbounded)';
        return true;
      }
    } else if (valueCanIntroduceCustomProto(state, po, null, forToStringTag, diag)) {
      if (diag) diag.reason = 'protoOpaque->' + (diag.reason || '?');
      return true;
    }
  } else if (po && po.kind !== D.V.BOTTOM && valueCanIntroduceCustomProto(state, po, null, forToStringTag, diag)) {
    if (diag) diag.reason = 'protoOpaque->' + (diag.reason || '?');
    return true;
  }
  const ps = D.cellProtoIds(vc);
  for (let pi = 0; pi < ps.length; pi++) {
    const p = ps[pi];
    if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
        p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
        p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype') continue;
    if (typeof p !== 'string' || valueCanIntroduceCustomProto(state, D.objectRef(p, null, null), null, forToStringTag, diag)) {
      if (diag) diag.reason = 'proto(' + String(p) + ')->' + (diag.reason || '?');
      return true;
    }
  }
  return false;
}

function cellViolatesOpaqueMeta(state, vc, diag) {
  if (!vc) return false;
  if (vc.kind === 'Proxy' || vc.classChain) { if (diag) diag.reason = vc.kind === 'Proxy' ? 'Proxy' : 'classChain'; return true; }
  if (vc.getters && Object.keys(vc.getters).length > 0) { if (diag) diag.reason = 'getters:' + Object.keys(vc.getters).join(','); return true; }
  if (vc.setters && Object.keys(vc.setters).length > 0) { if (diag) diag.reason = 'setters:' + Object.keys(vc.setters).join(','); return true; }
  if (vc.symbolGetters && Object.keys(vc.symbolGetters).length > 0) { if (diag) diag.reason = 'symbolGetters'; return true; }
  if (vc.symbolSetters && Object.keys(vc.symbolSetters).length > 0) { if (diag) diag.reason = 'symbolSetters'; return true; }
  if ((vc.symbols && Object.keys(vc.symbols).length > 0) || D.cellMeta(vc, 'anySymbol')) {
    if (diag) diag.reason = 'symbols:' + (vc.symbols ? Object.keys(vc.symbols).join(',') : 'anySymbol');
    return true;
  }
  if (vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
      (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
      (vc.meta && vc.meta.hasNonWritable)) {
    if (diag) diag.reason = 'frozenOrNonWritable';
    return true;
  }
  return cellHasCustomProtoForMeta(state, vc, false, diag);
}

// ECMA-262 §20.1.3.6: Object.prototype.toString / direct @@toStringTag reads
// depend only on Proxy/exotic internal slots, own/inherited @@toStringTag
// (or an unknown symbol), and custom [[Prototype]]s — NOT on unrelated
// concrete symbols (e.g. @@hasInstance, @@iterator) or string getters/frozen flags.
function cellViolatesToStringTag(state, vc, diag) {
  if (!vc) return false;
  if (vc.kind === 'Proxy' || vc.classChain) { if (diag) diag.reason = vc.kind === 'Proxy' ? 'Proxy' : 'classChain'; return true; }
  if (vc.kind && vc.kind !== 'Object' && vc.kind !== 'object' && vc.kind !== 'Array' &&
      vc.kind !== 'Function' && vc.kind !== 'String' && vc.kind !== 'Number' && vc.kind !== 'Boolean') {
    if (diag) diag.reason = 'kind=' + vc.kind;
    return true;
  }
  if (D.cellMeta(vc, 'anySymbol')) { if (diag) diag.reason = 'anySymbol'; return true; }
  if (vc.symbols && (hasOwn(vc.symbols, 'toStringTag') || hasOwn(vc.symbols, 'any'))) { if (diag) diag.reason = 'symbols:toStringTag'; return true; }
  if (vc.symbolGetters && (hasOwn(vc.symbolGetters, 'toStringTag') || hasOwn(vc.symbolGetters, 'any'))) { if (diag) diag.reason = 'symbolGetters:toStringTag'; return true; }
  return cellHasCustomProtoForMeta(state, vc, true, diag);
}

function registerJsonEscapedObjs(ctx, state, seen, pure) {
  if (!ctx || !seen || seen.size === 0) return;
  const idSet = pure ? ctx.opaque.jsonEscapedObjIds : ctx.opaque.jsonOrProtoEscapedObjIds;
  const lastMap = pure ? ctx.opaque.jsonEscapedLastCell : ctx.opaque.jsonOrProtoEscapedLastCell;
  if (!idSet || !lastMap) return;
  for (const oid of seen) {
    if (typeof oid !== 'string' || oid.startsWith('builtin:')) continue;
    idSet.add(oid);
    if (state && state.heap) {
      const c = D.overlayGet(state.heap, oid);
      if (c) lastMap.set(oid, c);
    }
  }
}

function verifyJsonEscapedHeapCells(ctx, state, loc) {
  if (!ctx || !state || !state.heap) return;
  const pureSet = ctx.opaque.jsonEscapedObjIds;
  const protoSet = ctx.opaque.jsonOrProtoEscapedObjIds;
  const checkPure = !!(pureSet && pureSet.size > 0 && (!ctx.opaque.jsonPropMutated || !ctx.opaque.metaMutated || !ctx.opaque.toStringTagMutated));
  const checkProto = !!(protoSet && protoSet.size > 0 && (!ctx.opaque.jsonOrProtoMutated || !ctx.opaque.metaMutated || !ctx.opaque.toStringTagMutated));
  if (!checkPure && !checkProto) return;
  const mkDiag = () => (ctx.profiler ? { reason: null } : null);
  if (checkPure) {
    const lastMap = ctx.opaque.jsonEscapedLastCell;
    for (const oid of Array.from(pureSet)) {
      const cur = D.overlayGet(state.heap, oid);
      if (!cur || (lastMap && lastMap.get(oid) === cur)) continue;
      if (!ctx.opaque.metaMutated) {
        D.noteAuxMetaRead(state.heap, oid, D.AUX_META_HAS_NON_WRITABLE);
        const d = mkDiag();
        if (cellViolatesOpaqueMeta(state, cur, d)) {
          ctx.opaque.metaMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.toStringTagMutated) {
        const d = mkDiag();
        if (cellViolatesToStringTag(state, cur, d)) {
          ctx.opaque.toStringTagMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.jsonPropMutated) {
        const newlySeen = new Set();
        const d = mkDiag();
        if (valueStaysInJsonClosure(state, D.objectRef(oid, null, null), false, newlySeen, d)) {
          registerJsonEscapedObjs(ctx, state, newlySeen, true);
        } else {
          ctx.opaque.jsonPropMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (lastMap) lastMap.set(oid, cur);
    }
  }
  if (checkProto) {
    const lastMap = ctx.opaque.jsonOrProtoEscapedLastCell;
    for (const oid of Array.from(protoSet)) {
      const cur = D.overlayGet(state.heap, oid);
      if (!cur || (lastMap && lastMap.get(oid) === cur)) continue;
      if (!ctx.opaque.metaMutated) {
        D.noteAuxMetaRead(state.heap, oid, D.AUX_META_HAS_NON_WRITABLE);
        const d = mkDiag();
        if (cellViolatesOpaqueMeta(state, cur, d)) {
          ctx.opaque.metaMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.toStringTagMutated) {
        const d = mkDiag();
        if (cellViolatesToStringTag(state, cur, d)) {
          ctx.opaque.toStringTagMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.jsonOrProtoMutated) {
        const newlySeen = new Set();
        const d = mkDiag();
        if (valueStaysInJsonClosure(state, D.objectRef(oid, null, null), true, newlySeen, d)) {
          registerJsonEscapedObjs(ctx, state, newlySeen, false);
        } else {
          ctx.opaque.jsonOrProtoMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (lastMap) lastMap.set(oid, cur);
    }
  }
}

const _protoJsonClosureCache = new WeakMap();
function protoCellStaysInJsonClosure(state, pid, enumOnly, allowProtoFn) {
  const h = state && state.heap;
  if (!h) return true;
  const useTrieKey = !!(h._trie && !h._mutable && (!h.own || h.own.size === 0));
  const cacheRoot = useTrieKey ? h._trie : h;
  const ver = useTrieKey ? 0 : (h._ver || 0);
  const ck = pid + '|' + (enumOnly ? '1' : '0') + '|' + (allowProtoFn ? '1' : '0');
  let entry = _protoJsonClosureCache.get(cacheRoot);
  if (entry && entry.ver === ver) {
    const hit = entry.map.get(ck);
    if (hit !== undefined) {
      if (h._readLog) {
        const ids = hit.readIds;
        for (let i = 0; i < ids.length; i++) D.overlayMarkFullRead(h, ids[i]);
      }
      return hit.ok;
    }
  } else {
    entry = { ver, map: new Map() };
    _protoJsonClosureCache.set(cacheRoot, entry);
  }
  const seen = new Set([pid]);
  const pc = D.overlayGet(h, pid);
  let ok = true;
  if (pc) {
    if ((pc.getters && Object.keys(pc.getters).length > 0) || D.cellMeta(pc, 'hasAccessor')) {
      ok = false;
    } else if (D.cellMeta(pc, 'any') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'any'), allowProtoFn, seen)) {
      ok = false;
    } else if (D.cellMeta(pc, 'computedWrite') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'computedWrite'), allowProtoFn, seen)) {
      ok = false;
    } else {
      const po = D.cellMeta(pc, 'protoOpaque');
      if (pc.protoUnknown) {
        if (!po || po.kind === D.V.BOTTOM || !valueStaysInJsonClosure(state, po, allowProtoFn, seen)) {
          ok = false;
        }
      } else if (po && po.kind !== D.V.BOTTOM && !valueStaysInJsonClosure(state, po, allowProtoFn, seen)) {
        ok = false;
      }
      if (ok) {
        const ps = D.cellProtoIds(pc);
        for (let pi = 0; pi < ps.length; pi++) {
          const p = ps[pi];
          if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype') continue;
          if (allowProtoFn && (p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
              p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype')) continue;
          if (typeof p !== 'string' || !valueStaysInJsonClosure(state, D.objectRef(p, null, null), allowProtoFn, seen)) {
            ok = false;
            break;
          }
        }
      }
      if (ok && pc.fields) {
        for (const fk in pc.fields) {
          if (enumOnly && pc.nonEnum && pc.nonEnum.has(fk)) continue;
          if (!valueStaysInJsonClosure(state, pc.fields[fk], allowProtoFn, seen)) {
            ok = false;
            break;
          }
        }
      }
    }
  }
  entry.map.set(ck, { ok, readIds: Array.from(seen) });
  return ok;
}

function valCouldBeJsonObj(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const vars = D.disjunctVariants(v);
  for (let i = 0; i < vars.length; i++) {
    const vv = vars[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.TOP) return true;
    if (vv.kind !== D.V.OPAQUE) continue;
    const isNonJsonObjType = (tn) => !!(tn && (
      tn === 'String' || tn === 'string' ||
      tn === 'Number' || tn === 'number' ||
      tn === 'Boolean' || tn === 'boolean' ||
      tn === 'Symbol' || tn === 'symbol' ||
      tn === 'BigInt' || tn === 'bigint' ||
      tn === 'undefined' || tn === 'null' ||
      tn === 'Function' || tn === 'RegExp' || tn === 'Date' ||
      tn === 'Map' || tn === 'Set' || tn === 'WeakMap' || tn === 'WeakSet' ||
      tn === 'Error' || tn === 'Promise' ||
      (tn.startsWith('Global') && tn.endsWith('Ctor'))
    ));
    if (vv.typeNames && vv.typeNames.size > 0) {
      let allNonObj = true;
      for (const tn of vv.typeNames) {
        if (!isNonJsonObjType(tn)) { allNonObj = false; break; }
      }
      if (allNonObj) continue;
    } else if (isNonJsonObjType(vv.typeName)) {
      continue;
    }
    return true;
  }
  return false;
}

function protoCellHasNoJsonObj(state, pid) {
  const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
  if (!pc) return true;
  if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
      D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasAccessor')) {
    return false;
  }
  if (pc.getters && Object.keys(pc.getters).length > 0) return false;
  if (pc.protoUnknown || pc.protos) return false;
  if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') return false;
  const cw = D.cellMeta(pc, 'computedWrite');
  if (cw && valCouldBeJsonObj(cw)) return false;
  if (pc.fields) {
    for (const fk in pc.fields) {
      if (valCouldBeJsonObj(pc.fields[fk])) return false;
    }
  }
  return true;
}

function nextJsonDepthForRead(ctx, state, obj, isStrictOwn) {
  const jd = obj && obj.jsonDecoded ? obj.jsonDepth : null;
  if (!jd || typeof jd.lo !== 'number' || typeof jd.hi !== 'number') return null;
  if (ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.jsonTreeMutated)) return null;
  const maxD = D.JSON_DEPTH_MAX;
  const nextLo = jd.lo >= maxD ? maxD : jd.lo + 1;
  const nextHi = (jd.hi === Infinity || jd.hi >= maxD - 1) ? Infinity : jd.hi + 1;
  if (isStrictOwn) return D.mkJsonDepth(nextLo, nextHi);
  if (!protoCellHasNoJsonObj(state, 'builtin:Object.prototype')) return null;
  if (!obj.notArray && !protoCellHasNoJsonObj(state, 'builtin:Array.prototype')) return null;
  return D.mkJsonDepth(nextLo, nextHi);
}

function noteOpaquePropWrite(ctx, state, val, loc, targetVal, keyVal) {
  if (!ctx || !val || val.kind === D.V.BOTTOM) return;
  // ECMA-262 §25.5.1: JSON.parse only creates ordinary Objects / Arrays, so
  // a definitely-callable opaque target (an inherited prototype method) is
  // never a JSON-decoded object; it only affects the `jsonOrProto` closure.
  const tgtMayBeJson = !(targetVal && targetVal.kind === D.V.OPAQUE &&
    targetVal.typeName === 'Function' && !targetVal.jsonDecoded &&
    !(targetVal.typeNames && targetVal.typeNames.size > 1));
  if (tgtMayBeJson && !ctx.opaque.jsonTreeMutated && valCouldBeJsonObj(val)) {
    ctx.opaque.jsonTreeMutated = true;
  }
  if (ctx.opaque.jsonPropMutated && ctx.opaque.jsonOrProtoMutated) return;
  if (tgtMayBeJson && !ctx.opaque.jsonPropMutated) {
    const seenPure = new Set();
    if (valueStaysInJsonClosure(state, val, false, seenPure)) {
      registerJsonEscapedObjs(ctx, state, seenPure, true);
    } else {
      ctx.opaque.jsonPropMutated = true;
      if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, targetVal, keyVal, val);
    }
  }
  if (!ctx.opaque.jsonOrProtoMutated) {
    const seenProto = new Set();
    if (valueStaysInJsonClosure(state, val, true, seenProto)) {
      registerJsonEscapedObjs(ctx, state, seenProto, false);
    } else {
      ctx.opaque.jsonOrProtoMutated = true;
      if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, targetVal, keyVal, val);
    }
  }
}

module.exports = Object.freeze({
  cellHasCustomProtoForMeta,
  nextJsonDepthForRead,
  noteOpaquePropWrite,
  protoCellStaysInJsonClosure,
  valueCanIntroduceCustomProto,
  valueStaysInJsonClosure,
  verifyJsonEscapedHeapCells,
});
