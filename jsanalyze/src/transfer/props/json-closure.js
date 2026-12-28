// transfer/props/json-closure.js — JSON-decoded object closure tracking,
// custom-prototype meta checks, and escaped-cell verification extracted from
// transfer/props/set-prop.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const BOUNDS = require('../../bounds.js');
const { profilerRecordPrecisionEvent } = require('../../pipeline/context.js');
const { hasOwn } = require('../primitives.js');

const NON_CALLABLE_JSON_OR_PROTO_TYPES = D.freezeSet(new Set([
  'Object', 'Array', 'String', 'Number', 'Boolean', 'null', 'undefined',
]));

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

const _pureTrieCellOk = new WeakMap();
const _protoTrieCellOk = new WeakMap();
const _pureLeafCellOk = new WeakSet();
const _protoLeafCellOk = new WeakSet();
const _pureValTrieCache = new WeakMap();
const _protoValTrieCache = new WeakMap();
const _pureOidTrieCache = new WeakMap();
const _protoOidTrieCache = new WeakMap();
const _readLogReplayed = new WeakMap();
const _exoticValTrieCache = new WeakMap();
const _exoticOidTrieCache = new WeakMap();

function replayJsonClosureReadLog(heap, entry, allowProtoFn) {
  const rl = heap._readLog;
  if (rl === undefined) return;
  let repSet = _readLogReplayed.get(rl);
  if (repSet && repSet.has(entry)) return;
  if (entry.oids) {
    for (let i = 0; i < entry.oids.length; i++) {
      const oid = entry.oids[i];
      rl.add(oid);
      if (rl._full) rl._full.add(oid);
    }
  }
  if (!allowProtoFn && entry.auxOids) {
    for (let i = 0; i < entry.auxOids.length; i++) {
      D.noteAuxMetaRead(heap, entry.auxOids[i], D.AUX_META_HAS_NON_WRITABLE);
    }
  }
  if (!repSet) { repSet = new WeakSet(); _readLogReplayed.set(rl, repSet); }
  repSet.add(entry);
}

function valueStaysInJsonClosure(state, val, allowProtoFn, _seenOids, diag, _seenVals, _verifiedCellMap, _trieOkSet) {
  if (!val || val.kind === D.V.BOTTOM) return true;
  if (val.kind === D.V.CONCRETE) {
    if (val.value !== null && (typeof val.value === 'object' || typeof val.value === 'function' ||
        typeof val.value === 'symbol' || typeof val.value === 'bigint')) {
      if (diag) diag.reason = 'concrete:' + typeof val.value;
      return false;
    }
    return true;
  }
  if (val.kind === D.V.INTERVAL || val.kind === D.V.STR_PATTERN) return true;
  if (allowProtoFn && (val.kind === D.V.BOUND_METHOD || val.boundCall)) return true;
  if (val.kind === D.V.OPAQUE) {
    if (val.jsonDecoded) return true;
    if (allowProtoFn && val.jsonOrProto) return true;
    const tns = (val.typeName || (val.typeNames && val.typeNames.size > 0)) ? D.allTypeNames(val) : null;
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
      if (allOk) return true;
    }
    if (diag) diag.reason = 'opaque:' + (val.typeName || '?') + (val.jsonOrProto ? ':JP' : '');
    return false;
  }
  const heap = state && state.heap;
  const trie = (heap && heap._trie && (!heap.own || heap.own.size === 0)) ? heap._trie : null;
  const isObjRef = val.kind === D.V.OBJECT && typeof val.objId === 'string' && val.objId.length > 0;
  const isTopValCacheable = !_seenOids && !_trieOkSet && !diag && !_seenVals && !_verifiedCellMap &&
    trie && (isObjRef || Object.isFrozen(val));
  if (isTopValCacheable) {
    const cacheMap = isObjRef
      ? (allowProtoFn ? _protoOidTrieCache : _pureOidTrieCache)
      : (allowProtoFn ? _protoValTrieCache : _pureValTrieCache);
    const cacheKey = isObjRef ? val.objId : val;
    const byKey = cacheMap.get(trie);
    const hit = byKey && byKey.get(cacheKey);
    if (hit !== undefined && (heap._readLog === undefined || hit.oids !== null)) {
      if (heap._readLog !== undefined) replayJsonClosureReadLog(heap, hit, allowProtoFn);
      return hit.result;
    }
    const seenRun = new Set();
    const auxRun = !allowProtoFn ? [] : null;
    const useTrieOk = heap._readLog === undefined;
    const trieOkSet = useTrieOk ? ((allowProtoFn ? _protoTrieCellOk : _pureTrieCellOk).get(trie) || null) : null;
    const skipFlag = (useTrieOk && trieOkSet) ? { skipped: false } : null;
    const res = valueStaysInJsonClosureWalk(state, val, allowProtoFn, seenRun, null, null, null, trieOkSet, auxRun, skipFlag);
    if (useTrieOk && res && seenRun.size > 0) {
      const okMap = allowProtoFn ? _protoTrieCellOk : _pureTrieCellOk;
      let okSet = okMap.get(trie);
      if (!okSet) {
        okSet = new WeakSet();
        okMap.set(trie, okSet);
      }
      for (const oid of seenRun) {
        const c = D.overlayGetRaw(heap, oid);
        if (c) okSet.add(c);
      }
    }
    const completeOids = !(skipFlag && skipFlag.skipped);
    const entry = {
      result: res,
      oids: completeOids ? (seenRun.size > 0 ? Array.from(seenRun) : []) : null,
      auxOids: completeOids ? (auxRun && auxRun.length > 0 ? auxRun : null) : null,
    };
    let nextByKey = byKey;
    if (!nextByKey) { nextByKey = isObjRef ? new Map() : new WeakMap(); cacheMap.set(trie, nextByKey); }
    nextByKey.set(cacheKey, entry);
    if (heap._readLog !== undefined && completeOids) {
      let repSet = _readLogReplayed.get(heap._readLog);
      if (!repSet) { repSet = new WeakSet(); _readLogReplayed.set(heap._readLog, repSet); }
      repSet.add(entry);
    }
    return res;
  }
  return valueStaysInJsonClosureWalk(state, val, allowProtoFn, _seenOids, diag, _seenVals, _verifiedCellMap, _trieOkSet, null, null);
}

function valueStaysInJsonClosureWalk(state, val, allowProtoFn, _seenOids, diag, _seenVals, _verifiedCellMap, _trieOkSet, _auxOut, _skipFlag) {
  if (!val || val.kind === D.V.BOTTOM) return true;
  if (val.kind === D.V.CONCRETE) {
    if (val.value !== null && (typeof val.value === 'object' || typeof val.value === 'function' ||
        typeof val.value === 'symbol' || typeof val.value === 'bigint')) {
      if (diag) diag.reason = 'concrete:' + typeof val.value;
      return false;
    }
    return true;
  }
  if (val.kind === D.V.INTERVAL || val.kind === D.V.STR_PATTERN) return true;
  if (allowProtoFn && (val.kind === D.V.BOUND_METHOD || val.boundCall)) return true;
  if (val.kind === D.V.OPAQUE) {
    if (val.jsonDecoded) return true;
    if (allowProtoFn && val.jsonOrProto) return true;
    const tns = (val.typeName || (val.typeNames && val.typeNames.size > 0)) ? D.allTypeNames(val) : null;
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
      if (allOk) return true;
    }
    if (diag) diag.reason = 'opaque:' + (val.typeName || '?') + (val.jsonOrProto ? ':JP' : '');
    return false;
  }
  const trieOkSet = _trieOkSet || null;
  let seenVals = _seenVals || null;
  if (val.kind === D.V.DISJUNCT) {
    if (!seenVals) seenVals = new Set();
    if (seenVals.has(val)) return true;
    seenVals.add(val);
  }
  let seen = _seenOids || null;
  const vs = D.disjunctVariants(val);
  for (let i = 0; i < vs.length; i++) {
    const vv = vs[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.CONCRETE) {
      if (vv.value !== null && (typeof vv.value === 'object' || typeof vv.value === 'function' ||
          typeof vv.value === 'symbol' || typeof vv.value === 'bigint')) {
        if (diag) diag.reason = 'concrete:' + typeof vv.value;
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      continue;
    }
    if (vv.kind === D.V.ONE_OF) {
      if (!Array.isArray(vv.values) || !vv.values.every(x =>
          x === null || (typeof x !== 'object' && typeof x !== 'function' &&
          typeof x !== 'symbol' && typeof x !== 'bigint'))) {
        if (diag) diag.reason = 'oneOf-non-json';
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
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
      if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
      return false;
    }
    if (vv.kind === D.V.OBJECT && vv.objId) {
      if (vv.objId === 'builtin:Object.prototype' || vv.objId === 'builtin:Array.prototype' ||
          vv.objId === 'builtin:Function.prototype' || vv.objId === 'builtin:String.prototype' ||
          vv.objId === 'builtin:Number.prototype' || vv.objId === 'builtin:Boolean.prototype') {
        if (allowProtoFn) continue;
        if (diag) diag.reason = 'builtin-proto:' + vv.objId;
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      if (typeof vv.objId === 'string' && vv.objId.startsWith('builtin:')) {
        if (diag) diag.reason = 'builtin:' + vv.objId;
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      if (!seen) seen = new Set();
      if (seen.has(vv.objId)) continue;
      seen.add(vv.objId);
      const vc = state && state.heap ? D.overlayGet(state.heap, vv.objId) : null;
      if (!vc || vc.isDomCell) {
        if (diag) diag.reason = vv.objId + ':' + (!vc ? 'missing' : 'domCell');
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      const leafOkSet = allowProtoFn ? _protoLeafCellOk : _pureLeafCellOk;
      const hitLeaf = leafOkSet.has(vc);
      const hitVerified = !!(_verifiedCellMap && _verifiedCellMap.get(vv.objId) === vc);
      const hitTrie = !!(trieOkSet && trieOkSet.has(vc));
      if (hitVerified || hitTrie || hitLeaf) {
        if (hitTrie && !hitLeaf && _skipFlag) _skipFlag.skipped = true;
        if (!allowProtoFn) {
          if (state && state.heap && state.heap._readLog) {
            D.noteAuxMetaRead(state.heap, vv.objId, D.AUX_META_HAS_NON_WRITABLE);
          }
          if (_auxOut) _auxOut.push(vv.objId);
        }
        continue;
      }
      const seenBeforeCell = seen.size;
      const okKind = vc.kind === 'Object' || vc.kind === 'object' || vc.kind === 'Array' ||
        (allowProtoFn && (vc.kind === 'String' || vc.kind === 'Number' || vc.kind === 'Boolean'));
      if (!okKind) {
        if (diag) diag.reason = vv.objId + '.kind=' + vc.kind;
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      if (vc.classChain) {
        if (diag) diag.reason = vv.objId + '.classChain';
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      if (!allowProtoFn) {
        if (state && state.heap) D.noteAuxMetaRead(state.heap, vv.objId, D.AUX_META_HAS_NON_WRITABLE);
        if (_auxOut) _auxOut.push(vv.objId);
        if (vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
            (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
            (vc.meta && vc.meta.hasNonWritable)) {
          if (diag) diag.reason = vv.objId + '.nonWritableOrFrozen';
          if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
          return false;
        }
      }
      const po = D.cellMeta(vc, 'protoOpaque');
      if (vc.protoUnknown) {
        if (!po || po.kind === D.V.BOTTOM || !valueStaysInJsonClosureWalk(state, po, allowProtoFn, seen, diag, seenVals, _verifiedCellMap, trieOkSet, _auxOut, _skipFlag)) {
          if (diag) diag.reason = vv.objId + '.protoOpaque->' + (diag.reason || 'unbounded');
          if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
          return false;
        }
      } else if (po && po.kind !== D.V.BOTTOM && !valueStaysInJsonClosureWalk(state, po, allowProtoFn, seen, diag, seenVals, _verifiedCellMap, trieOkSet, _auxOut, _skipFlag)) {
        if (diag) diag.reason = vv.objId + '.protoOpaque->' + (diag.reason || '?');
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      const okTypeName = !vc.typeName || vc.typeName === 'Object' || vc.typeName === 'object' || vc.typeName === 'Array' ||
        (allowProtoFn && (vc.typeName === 'String' || vc.typeName === 'Number' || vc.typeName === 'Boolean'));
      if (!okTypeName) {
        if (diag) diag.reason = vv.objId + '.typeName=' + vc.typeName;
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      if (vc.getters && Object.keys(vc.getters).length > 0) { if (diag) diag.reason = vv.objId + '.getters'; if (val.kind === D.V.DISJUNCT) seenVals.delete(val); return false; }
      if (vc.setters && Object.keys(vc.setters).length > 0) { if (diag) diag.reason = vv.objId + '.setters'; if (val.kind === D.V.DISJUNCT) seenVals.delete(val); return false; }
      if (vc.symbolGetters && Object.keys(vc.symbolGetters).length > 0) { if (diag) diag.reason = vv.objId + '.symbolGetters'; if (val.kind === D.V.DISJUNCT) seenVals.delete(val); return false; }
      if (vc.symbolSetters && Object.keys(vc.symbolSetters).length > 0) { if (diag) diag.reason = vv.objId + '.symbolSetters'; if (val.kind === D.V.DISJUNCT) seenVals.delete(val); return false; }
      if (D.cellMeta(vc, 'hasAccessor')) { if (diag) diag.reason = vv.objId + '.hasAccessor'; if (val.kind === D.V.DISJUNCT) seenVals.delete(val); return false; }
      if (D.cellMeta(vc, 'anySymbol')) { if (diag) diag.reason = vv.objId + '.anySymbol'; if (val.kind === D.V.DISJUNCT) seenVals.delete(val); return false; }
      if (vc.symbols) {
        const sks = Object.keys(vc.symbols);
        if (sks.length > 0) {
          if (!allowProtoFn) { if (diag) diag.reason = vv.objId + '.symbols:' + sks.join(','); if (val.kind === D.V.DISJUNCT) seenVals.delete(val); return false; }
          for (let si = 0; si < sks.length; si++) {
            const sk = sks[si];
            if (sk !== 'iterator' && sk !== 'unscopables' && sk !== 'hasInstance' && sk !== 'species') {
              if (diag) diag.reason = vv.objId + '.symbol:' + sk;
              if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
              return false;
            }
            if (!valueStaysInJsonClosureWalk(state, vc.symbols[sk], true, seen, diag, seenVals, _verifiedCellMap, trieOkSet, null, _skipFlag)) {
              if (diag) diag.reason = vv.objId + '.symbol[' + sk + ']->' + (diag.reason || '?');
              if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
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
        if (typeof p !== 'string' || !valueStaysInJsonClosureWalk(state, D.objectRef(p, null, null), allowProtoFn, seen, diag, seenVals, _verifiedCellMap, trieOkSet, _auxOut, _skipFlag)) {
          if (diag) diag.reason = vv.objId + '.proto(' + String(p) + ')->' + (diag.reason || '?');
          if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
          return false;
        }
      }
      if (D.cellMeta(vc, 'any') && !valueStaysInJsonClosureWalk(state, D.cellMeta(vc, 'any'), allowProtoFn, seen, diag, seenVals, _verifiedCellMap, trieOkSet, _auxOut, _skipFlag)) {
        if (diag) diag.reason = vv.objId + '.any->' + (diag.reason || '?');
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      if (D.cellMeta(vc, 'computedWrite') && !valueStaysInJsonClosureWalk(state, D.cellMeta(vc, 'computedWrite'), allowProtoFn, seen, diag, seenVals, _verifiedCellMap, trieOkSet, _auxOut, _skipFlag)) {
        if (diag) diag.reason = vv.objId + '.cw->' + (diag.reason || '?');
        if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
        return false;
      }
      if (vc.fields) {
        for (const fk in vc.fields) {
          if (!valueStaysInJsonClosureWalk(state, vc.fields[fk], allowProtoFn, seen, diag, seenVals, _verifiedCellMap, trieOkSet, _auxOut, _skipFlag)) {
            if (diag) diag.reason = vv.objId + '.field[' + fk + ']->' + (diag.reason || '?');
            if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
            return false;
          }
        }
      }
      if (seen.size === seenBeforeCell && Object.isFrozen(vc)) {
        leafOkSet.add(vc);
        if (!allowProtoFn) _protoLeafCellOk.add(vc);
      }
      continue;
    }
    if (diag) diag.reason = 'kind:' + vv.kind;
    if (val.kind === D.V.DISJUNCT) seenVals.delete(val);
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

function scanCellCallableProps(ctx, rawState, cur, loc) {
  if (!ctx || !cur) return;
  if (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated) return;
  if (ctx.opaque.jsonPropCallableKeys && ctx.opaque.jsonPropCallableKeys.all &&
      !ctx.opaque.jsonPropCallableKeys.excluded &&
      (ctx.opaque.jsonPropCallableKeys.kinds || JSON_CALLABLE_KIND.ALL) === JSON_CALLABLE_KIND.ALL) {
    return;
  }
  if (cur.fields) {
    for (const fk in cur.fields) {
      const km = callableKindsMask(rawState, cur.fields[fk]);
      if (km !== 0) {
        recordJsonPropCallableKeys(ctx, D.concrete(fk, 'string', loc), km);
      }
    }
  }
  const cAny = D.cellMeta(cur, 'any');
  if (cAny) {
    const am = callableKindsMask(rawState, cAny);
    if (am !== 0) {
      mergeJsonPropCallableKeysIntoCtx(ctx, cur.kind === 'Array'
        ? Object.freeze({ all: false, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: null, kinds: am })
        : Object.freeze({ all: true, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: null, kinds: am }));
    }
  }
  const cCw = D.cellMeta(cur, 'computedWrite');
  if (cCw) {
    const cm = callableKindsMask(rawState, cCw);
    if (cm !== 0) {
      if (D.cellMeta(cur, 'cwCallableTracked')) {
        const cCk = D.cellMeta(cur, 'cwCallableKey');
        if (cCk && cCk.kind !== D.V.BOTTOM) recordJsonPropCallableKeys(ctx, cCk, cm);
      } else {
        recordJsonPropCallableKeys(ctx, D.cellMeta(cur, 'computedWriteKey') || null, cm);
      }
    }
  }
}

function registerJsonEscapedObjs(ctx, state, seen, pure) {
  if (!ctx || !seen || seen.size === 0) return;
  const idSet = pure ? ctx.opaque.jsonEscapedObjIds : ctx.opaque.jsonOrProtoEscapedObjIds;
  const lastMap = pure ? ctx.opaque.jsonEscapedLastCell : ctx.opaque.jsonOrProtoEscapedLastCell;
  if (!idSet || !lastMap) return;
  const prevSize = idSet.size;
  for (const oid of seen) {
    if (typeof oid !== 'string' || oid.startsWith('builtin:')) continue;
    idSet.add(oid);
    if (state && state.heap) {
      const c = D.overlayGetRaw(state.heap, oid);
      if (c) {
        lastMap.set(oid, c);
        if (!pure) scanCellCallableProps(ctx, state, c, c.origin || null);
      }
    }
  }
  if (idSet.size !== prevSize) {
    if (pure) ctx.opaque.jsonEscapedVer++;
    else ctx.opaque.jsonOrProtoEscapedVer++;
  }
}

function verifyJsonEscapedHeapCells(ctx, state, loc) {
  if (!ctx || !state || !state.heap) return;
  const pureSet = ctx.opaque.jsonEscapedObjIds;
  const protoSet = ctx.opaque.jsonOrProtoEscapedObjIds;
  const checkPure = !!(pureSet && pureSet.size > 0 && (!ctx.opaque.jsonPropMutated || !ctx.opaque.metaMutated || !ctx.opaque.toStringTagMutated));
  const checkProto = !!(protoSet && protoSet.size > 0 && (!ctx.opaque.jsonOrProtoMutated || !ctx.opaque.jsonOrProtoExoticWritten || !ctx.opaque.metaMutated || !ctx.opaque.toStringTagMutated));
  if (!checkPure && !checkProto) return;
  // Global invariant checks must not log spurious read-log dependencies on
  // untouched escaped cells into the active callee's summary footprint.
  const rawHeap = D.overlayWithoutReadLog(state.heap);
  const baseTrie = rawHeap._trie || null;
  const ownMap = rawHeap.own;
  const hasOwn = !!(ownMap && ownMap.size > 0);
  const pureTrieOk = !!(checkPure && baseTrie && ctx.opaque.verifiedPureTries &&
    ctx.opaque.verifiedPureTries.get(baseTrie) === ctx.opaque.jsonEscapedVer);
  const protoTrieOk = !!(checkProto && baseTrie && ctx.opaque.verifiedProtoTries &&
    ctx.opaque.verifiedProtoTries.get(baseTrie) === ctx.opaque.jsonOrProtoEscapedVer);
  // Fast path: immutable HAMT root already verified at current escaped-set
  // version and overlay has no pending local writes.
  if ((!checkPure || (pureTrieOk && !hasOwn)) && (!checkProto || (protoTrieOk && !hasOwn))) {
    return;
  }
  const rawState = rawHeap === state.heap ? state : { heap: rawHeap };
  const mkDiag = () => (ctx.profiler ? { reason: null } : null);
  if (checkPure && !(pureTrieOk && !hasOwn)) {
    const lastMap = ctx.opaque.jsonEscapedLastCell;
    let verifiedPureOk = null;
    let verifiedPureVals = null;
    const checkOnePure = (oid, cur) => {
      if (!cur || (lastMap && lastMap.get(oid) === cur)) return;
      if (!ctx.opaque.metaMutated) {
        const d = mkDiag();
        if (cellViolatesOpaqueMeta(rawState, cur, d)) {
          ctx.opaque.metaMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.toStringTagMutated) {
        const d = mkDiag();
        if (cellViolatesToStringTag(rawState, cur, d)) {
          ctx.opaque.toStringTagMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.jsonPropMutated && !(verifiedPureOk && verifiedPureOk.has(oid))) {
        if (!verifiedPureOk) verifiedPureOk = new Set();
        if (!verifiedPureVals) verifiedPureVals = new Set();
        const newlySeen = new Set(verifiedPureOk);
        const d = mkDiag();
        if (valueStaysInJsonClosure(rawState, D.objectRef(oid, null, null), false, newlySeen, d, verifiedPureVals, lastMap)) {
          const syncProto = !ctx.opaque.jsonOrProtoMutated && !!protoSet;
          const protoLastMap = syncProto ? ctx.opaque.jsonOrProtoEscapedLastCell : null;
          const prevPureSz = pureSet.size;
          const prevProtoSz = protoSet ? protoSet.size : 0;
          for (const okId of newlySeen) {
            if (!verifiedPureOk.has(okId)) {
              verifiedPureOk.add(okId);
              if (typeof okId === 'string' && !okId.startsWith('builtin:')) {
                pureSet.add(okId);
                const oc = (lastMap || protoLastMap) ? D.overlayGetRaw(rawHeap, okId) : null;
                if (lastMap && oc) lastMap.set(okId, oc);
                if (syncProto) {
                  protoSet.add(okId);
                  if (protoLastMap && oc) protoLastMap.set(okId, oc);
                }
              }
            }
          }
          if (pureSet.size !== prevPureSz) ctx.opaque.jsonEscapedVer++;
          if (protoSet && protoSet.size !== prevProtoSz) ctx.opaque.jsonOrProtoEscapedVer++;
        } else {
          ctx.opaque.jsonPropMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      scanCellCallableProps(ctx, rawState, cur, loc);
      if (lastMap) lastMap.set(oid, cur);
    };
    if (pureTrieOk) {
      // Base HAMT trie is verified; only intra-block mutations to escaped cells can differ.
      for (const [oid, cur] of ownMap) {
        if (pureSet.has(oid)) checkOnePure(oid, cur);
      }
    } else {
      for (const oid of pureSet) {
        checkOnePure(oid, D.overlayGetRaw(rawHeap, oid));
      }
      if (!hasOwn && baseTrie && ctx.opaque.verifiedPureTries) {
        ctx.opaque.verifiedPureTries.set(baseTrie, ctx.opaque.jsonEscapedVer);
      }
    }
  }
  if (checkProto && !(protoTrieOk && !hasOwn)) {
    const lastMap = ctx.opaque.jsonOrProtoEscapedLastCell;
    let verifiedProtoOk = null;
    let verifiedProtoVals = null;
    const checkOneProto = (oid, cur) => {
      if (!cur || (lastMap && lastMap.get(oid) === cur)) return;
      if (!ctx.opaque.metaMutated) {
        const d = mkDiag();
        if (cellViolatesOpaqueMeta(rawState, cur, d)) {
          ctx.opaque.metaMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.toStringTagMutated) {
        const d = mkDiag();
        if (cellViolatesToStringTag(rawState, cur, d)) {
          ctx.opaque.toStringTagMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.jsonOrProtoExoticWritten) {
        const d = mkDiag();
        if (valueMayContainExoticStringProto(rawState, D.objectRef(oid, null, null), d)) {
          ctx.opaque.jsonOrProtoExoticWritten = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoExoticWritten', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      if (!ctx.opaque.jsonOrProtoMutated && !(verifiedProtoOk && verifiedProtoOk.has(oid))) {
        if (!verifiedProtoOk) verifiedProtoOk = new Set();
        if (!verifiedProtoVals) verifiedProtoVals = new Set();
        const newlySeen = new Set(verifiedProtoOk);
        const d = mkDiag();
        if (valueStaysInJsonClosure(rawState, D.objectRef(oid, null, null), true, newlySeen, d, verifiedProtoVals, lastMap)) {
          const prevProtoSz = protoSet.size;
          for (const okId of newlySeen) {
            if (!verifiedProtoOk.has(okId)) {
              verifiedProtoOk.add(okId);
              if (typeof okId === 'string' && !okId.startsWith('builtin:')) {
                protoSet.add(okId);
                if (lastMap) {
                  const oc = D.overlayGetRaw(rawHeap, okId);
                  if (oc) lastMap.set(okId, oc);
                }
              }
            }
          }
          if (protoSet.size !== prevProtoSz) ctx.opaque.jsonOrProtoEscapedVer++;
        } else {
          ctx.opaque.jsonOrProtoMutated = true;
          if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
        }
      }
      scanCellCallableProps(ctx, rawState, cur, loc);
      if (lastMap) lastMap.set(oid, cur);
    };
    if (protoTrieOk) {
      for (const [oid, cur] of ownMap) {
        if (protoSet.has(oid)) checkOneProto(oid, cur);
      }
    } else {
      for (const oid of protoSet) {
        checkOneProto(oid, D.overlayGetRaw(rawHeap, oid));
      }
      if (!hasOwn && baseTrie && ctx.opaque.verifiedProtoTries) {
        ctx.opaque.verifiedProtoTries.set(baseTrie, ctx.opaque.jsonOrProtoEscapedVer);
      }
    }
  }
}

const _protoJsonClosureCache = new WeakMap();
const _protoJsonClosureTrieCache = new WeakMap();
function protoCellStaysInJsonClosure(state, pid, enumOnly, allowProtoFn) {
  const h = state && state.heap;
  if (!h) return true;
  const pc = D.overlayGet(h, pid);
  if (!pc) return true;
  const ck = pid + '|' + (enumOnly ? '1' : '0') + '|' + (allowProtoFn ? '1' : '0');
  const rawH = D.overlayWithoutReadLog(h);
  const baseTrie = rawH && rawH._trie ? rawH._trie : null;
  const hasOwn = !!(rawH && rawH.own && rawH.own.size > 0);
  if (baseTrie) {
    const byTrie = _protoJsonClosureTrieCache.get(baseTrie);
    if (byTrie) {
      const thit = byTrie.get(ck);
      if (thit !== undefined) {
        let valid = true;
        if (hasOwn) {
          const ids = thit.readIds;
          for (let i = 0; i < ids.length; i++) {
            if (rawH.own.has(ids[i])) { valid = false; break; }
          }
        }
        if (valid) {
          if (h._readLog) {
            const ids = thit.readIds;
            for (let i = 0; i < ids.length; i++) D.overlayMarkFullRead(h, ids[i]);
          }
          return thit.ok;
        }
      }
    }
  }
  let byCk = _protoJsonClosureCache.get(pc);
  if (byCk) {
    const hit = byCk.get(ck);
    if (hit !== undefined) {
      let valid = true;
      const rcs = hit.readCells;
      for (let i = 0; i < rcs.length; i += 2) {
        if (D.overlayGetRaw(h, rcs[i]) !== rcs[i + 1]) { valid = false; break; }
      }
      if (valid) {
        if (h._readLog) {
          const ids = hit.readIds;
          for (let i = 0; i < ids.length; i++) D.overlayMarkFullRead(h, ids[i]);
        }
        return hit.ok;
      }
    }
  } else {
    byCk = new Map();
    _protoJsonClosureCache.set(pc, byCk);
  }
  const seen = new Set([pid]);
  const seenVals = new Set();
  let ok = true;
  if ((pc.getters && Object.keys(pc.getters).length > 0) || D.cellMeta(pc, 'hasAccessor')) {
    ok = false;
  } else if (D.cellMeta(pc, 'any') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'any'), allowProtoFn, seen, null, seenVals)) {
    ok = false;
  } else if (D.cellMeta(pc, 'computedWrite') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'computedWrite'), allowProtoFn, seen, null, seenVals)) {
    ok = false;
  } else {
    const po = D.cellMeta(pc, 'protoOpaque');
    if (pc.protoUnknown) {
      if (!po || po.kind === D.V.BOTTOM || !valueStaysInJsonClosure(state, po, allowProtoFn, seen, null, seenVals)) {
        ok = false;
      }
    } else if (po && po.kind !== D.V.BOTTOM && !valueStaysInJsonClosure(state, po, allowProtoFn, seen, null, seenVals)) {
      ok = false;
    }
    if (ok) {
      const ps = D.cellProtoIds(pc);
      for (let pi = 0; pi < ps.length; pi++) {
        const p = ps[pi];
        if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype') continue;
        if (allowProtoFn && (p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype')) continue;
        if (typeof p !== 'string' || !valueStaysInJsonClosure(state, D.objectRef(p, null, null), allowProtoFn, seen, null, seenVals)) {
          ok = false;
          break;
        }
      }
    }
    if (ok && pc.fields) {
      for (const fk in pc.fields) {
        if (enumOnly && pc.nonEnum && pc.nonEnum.has(fk)) continue;
        if (!valueStaysInJsonClosure(state, pc.fields[fk], allowProtoFn, seen, null, seenVals)) {
          ok = false;
          break;
        }
      }
    }
  }
  const readIds = Array.from(seen);
  const readCells = new Array((readIds.length - 1) * 2);
  let rci = 0;
  for (let i = 0; i < readIds.length; i++) {
    const rid = readIds[i];
    if (rid === pid) continue;
    readCells[rci++] = rid;
    readCells[rci++] = D.overlayGetRaw(h, rid);
  }
  byCk.set(ck, { ok, readIds, readCells });
  if (baseTrie) {
    let anyInOwn = false;
    if (hasOwn) {
      for (let i = 0; i < readIds.length; i++) {
        if (rawH.own.has(readIds[i])) { anyInOwn = true; break; }
      }
    }
    if (!anyInOwn) {
      let byTrie = _protoJsonClosureTrieCache.get(baseTrie);
      if (!byTrie) {
        byTrie = new Map();
        _protoJsonClosureTrieCache.set(baseTrie, byTrie);
      }
      byTrie.set(ck, { ok, readIds });
    }
  }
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

const JSON_CALLABLE_KIND = D.JSON_CALLABLE_KIND;

function callableKindsMask(state, val) {
  if (!val || val.kind === D.V.BOTTOM) return 0;
  let mask = 0;
  const vs = D.disjunctVariants(val);
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE) {
      if (typeof v.value === 'function') return JSON_CALLABLE_KIND.ALL;
      continue;
    }
    if (v.kind === D.V.ONE_OF) {
      if (Array.isArray(v.values) && v.values.some(x => typeof x === 'function')) return JSON_CALLABLE_KIND.ALL;
      continue;
    }
    if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST) continue;
    if (v.kind === D.V.BOUND_METHOD || v.boundCall) {
      mask |= JSON_CALLABLE_KIND.Method;
      continue;
    }
    if (v.kind === D.V.CLOSURE || v.kind === D.V.TOP) return JSON_CALLABLE_KIND.ALL;
    if (v.kind === D.V.OPAQUE) {
      if (v.jsonDecoded) continue;
      const tns = (v.typeName || (v.typeNames && v.typeNames.size > 0)) ? D.allTypeNames(v) : null;
      if (tns && tns.size > 0) {
        for (const tn of tns) {
          if (tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' ||
              tn === 'Symbol' || tn === 'Array' || tn === 'RegExp' || tn === 'Date' ||
              tn === 'Map' || tn === 'Set' || tn === 'WeakMap' || tn === 'WeakSet' ||
              tn === 'Promise' || tn === 'ArrayBuffer' || tn === 'DataView' ||
              tn === 'NodeBuffer' || tn === 'TypedArray' || tn === 'Blob' || tn === 'DOMException' ||
              tn === 'Int8Array' || tn === 'Uint8Array' || tn === 'Uint8ClampedArray' ||
              tn === 'Int16Array' || tn === 'Uint16Array' || tn === 'Int32Array' || tn === 'Uint32Array' ||
              tn === 'Float32Array' || tn === 'Float64Array' || tn === 'BigInt64Array' || tn === 'BigUint64Array' ||
              tn === 'Error' || tn === 'null' || tn === 'undefined' ||
              (v.jsonOrProto && tn === 'Object')) continue;
          if (tn === 'GlobalObjectCtor') { mask |= JSON_CALLABLE_KIND.Object; continue; }
          if (tn === 'GlobalArrayCtor') { mask |= JSON_CALLABLE_KIND.Array; continue; }
          if (tn === 'GlobalFunctionCtor') { mask |= JSON_CALLABLE_KIND.Function; continue; }
          if (tn === 'GlobalStringCtor') { mask |= JSON_CALLABLE_KIND.String; continue; }
          if (tn === 'GlobalNumber') { mask |= JSON_CALLABLE_KIND.Number; continue; }
          if (tn === 'GlobalBoolean') { mask |= JSON_CALLABLE_KIND.Boolean; continue; }
          if (tn === 'Function' && v.jsonOrProto) { mask |= JSON_CALLABLE_KIND.Method; continue; }
          return JSON_CALLABLE_KIND.ALL;
        }
        continue;
      }
      return JSON_CALLABLE_KIND.ALL;
    }
    if (v.kind === D.V.OBJECT && v.objId) {
      if (v.typeName === 'Function' || v.objId.startsWith('fn:') || v.objId === 'builtin:Function.prototype') {
        return JSON_CALLABLE_KIND.ALL;
      }
      if (v.objId.startsWith('builtin:') && v.objId.endsWith('.prototype')) continue;
      const c = state && state.heap ? D.overlayGetRaw(state.heap, v.objId) : null;
      if (!c) return JSON_CALLABLE_KIND.ALL;
      if (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' ||
          c.kind === 'TypedArray' || c.kind === 'Arguments' ||
          c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean' ||
          c.kind === 'Map' || c.kind === 'Set' || c.kind === 'WeakMap' || c.kind === 'WeakSet' ||
          c.kind === 'Date' || c.kind === 'RegExp' || c.kind === 'Error' || c.kind === 'Promise') {
        continue;
      }
      return JSON_CALLABLE_KIND.ALL;
    }
    return JSON_CALLABLE_KIND.ALL;
  }
  return mask;
}

function valueMayBeCallable(state, val) {
  return callableKindsMask(state, val) !== 0;
}

// Strictly iterative check: true iff `rootVal` or any reachable heap object
// inside it can represent `%String.prototype%`, `%Function.prototype%`, a
// boxed `String` exotic object, a non-writable/frozen/sealed/non-extensible
// or accessor-bearing object, or an object inheriting from them.
function valueMayContainExoticStringProto(state, rootVal, diag) {
  if (!rootVal || rootVal.kind === D.V.BOTTOM) return false;
  const rk = rootVal.kind;
  if (rk === D.V.INTERVAL || rk === D.V.STR_PATTERN ||
      rk === D.V.CLOSURE || rk === D.V.BOUND_METHOD || rootVal.boundCall) {
    return false;
  }
  if (rk === D.V.CONCRETE) {
    if (rootVal.value !== null && (typeof rootVal.value === 'object' || typeof rootVal.value === 'function')) {
      if (diag) diag.reason = 'concrete:' + typeof rootVal.value;
      return true;
    }
    return false;
  }
  const heap = state && state.heap;
  const isObjRef = rk === D.V.OBJECT && typeof rootVal.objId === 'string' && rootVal.objId.length > 0;
  const trie = (!diag && heap && heap._trie && (!heap.own || heap.own.size === 0) && (isObjRef || Object.isFrozen(rootVal)))
    ? heap._trie
    : null;
  if (trie) {
    const cacheMap = isObjRef ? _exoticOidTrieCache : _exoticValTrieCache;
    const cacheKey = isObjRef ? rootVal.objId : rootVal;
    const byKey = cacheMap.get(trie);
    if (byKey) {
      const hit = byKey.get(cacheKey);
      if (hit !== undefined) return hit;
    }
    const res = valueMayContainExoticStringProtoWalk(state, rootVal, null);
    let nextByKey = byKey;
    if (!nextByKey) { nextByKey = isObjRef ? new Map() : new WeakMap(); cacheMap.set(trie, nextByKey); }
    nextByKey.set(cacheKey, res);
    return res;
  }
  return valueMayContainExoticStringProtoWalk(state, rootVal, diag);
}

function valueMayContainExoticStringProtoWalk(state, rootVal, diag) {
  const seenVals = new Set();
  const seenOids = new Set();
  const stack = [rootVal];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || cur.kind === D.V.BOTTOM) continue;
    if (cur.kind === D.V.TOP || cur.kind === D.V.KEY_LIST) { if (diag) diag.reason = 'kind:' + cur.kind; return true; }
    if (cur.kind === D.V.CONCRETE) {
      if (cur.value !== null && (typeof cur.value === 'object' || typeof cur.value === 'function')) { if (diag) diag.reason = 'concrete:' + typeof cur.value; return true; }
      continue;
    }
    if (cur.kind === D.V.ONE_OF) {
      if (!Array.isArray(cur.values) || cur.values.some(x => x !== null && (typeof x === 'object' || typeof x === 'function'))) {
        if (diag) diag.reason = 'oneOf';
        return true;
      }
      continue;
    }
    if (cur.kind === D.V.INTERVAL || cur.kind === D.V.STR_PATTERN ||
        cur.kind === D.V.CLOSURE || cur.kind === D.V.BOUND_METHOD || cur.boundCall) {
      continue;
    }
    if (cur.kind === D.V.DISJUNCT) {
      if (seenVals.has(cur)) continue;
      seenVals.add(cur);
      if (Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
      }
      continue;
    }
    if (cur.kind === D.V.OPAQUE) {
      if (cur.jsonDecoded || cur.noStringProto) continue;
      const tns = (cur.typeName || (cur.typeNames && cur.typeNames.size > 0)) ? D.allTypeNames(cur) : null;
      if (tns && tns.size > 0) {
        let allSafe = true;
        for (const tn of tns) {
          if (tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' ||
              tn === 'Symbol' || tn === 'Array' || tn === 'Function' ||
              tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
              tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
              tn === 'GlobalNumber' || tn === 'GlobalBoolean' ||
              tn === 'null' || tn === 'undefined' ||
              tn === 'RegExp' || tn === 'Date' || tn === 'Map' || tn === 'Set' ||
              tn === 'WeakMap' || tn === 'WeakSet' || tn === 'Promise' || tn === 'Error') continue;
          allSafe = false;
          break;
        }
        if (allSafe) continue;
      }
      if (diag) diag.reason = 'opaque:' + (cur.typeName || '?') + (cur.jsonOrProto ? ':JP' : '');
      return true;
    }
    if (cur.kind === D.V.OBJECT && cur.objId) {
      if (cur.objId === 'builtin:String.prototype' || cur.objId === 'builtin:Function.prototype') { if (diag) diag.reason = cur.objId; return true; }
      if (cur.objId === 'builtin:Object.prototype' || cur.objId === 'builtin:Array.prototype' ||
          cur.objId === 'builtin:Number.prototype' || cur.objId === 'builtin:Boolean.prototype') continue;
      if (typeof cur.objId === 'string' && cur.objId.startsWith('builtin:')) { if (diag) diag.reason = cur.objId; return true; }
      if (seenOids.has(cur.objId)) continue;
      seenOids.add(cur.objId);
      const vc = state && state.heap ? D.overlayGetRaw(state.heap, cur.objId) : null;
      if (!vc || vc.isDomCell) { if (diag) diag.reason = cur.objId + ':' + (!vc ? 'missing' : 'domCell'); return true; }
      if (_pureLeafCellOk.has(vc)) continue;
      if (vc.kind === 'String' || vc.kind === 'Proxy' ||
          vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
          (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
          (vc.meta && vc.meta.hasNonWritable) ||
          (vc.getters && Object.keys(vc.getters).length > 0) ||
          (vc.setters && Object.keys(vc.setters).length > 0) ||
          D.cellMeta(vc, 'hasAccessor')) {
        if (diag) diag.reason = cur.objId + '.meta(kind=' + vc.kind + ',nw=' + !!(vc.nonWritable || (vc.nonWritableFields && vc.nonWritableFields.size > 0) || (vc.meta && vc.meta.hasNonWritable)) + ',frz=' + !!vc.frozen + ',acc=' + !!D.cellMeta(vc, 'hasAccessor') + ')';
        return true;
      }
      const po = D.cellMeta(vc, 'protoOpaque');
      if (vc.protoUnknown) {
        if (!po || po.kind === D.V.BOTTOM) { if (diag) diag.reason = cur.objId + '.protoUnknown'; return true; }
        stack.push(po);
      } else if (po && po.kind !== D.V.BOTTOM) {
        stack.push(po);
      }
      const ps = D.cellProtoIds(vc);
      for (let pi = 0; pi < ps.length; pi++) {
        const p = ps[pi];
        if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype') continue;
        if (typeof p !== 'string' || p === 'builtin:String.prototype' || p === 'builtin:Function.prototype') { if (diag) diag.reason = cur.objId + '.proto:' + String(p); return true; }
        stack.push(D.objectRef(p, null, null));
      }
      const anyV = D.cellMeta(vc, 'any');
      if (anyV && anyV.kind !== D.V.BOTTOM) stack.push(anyV);
      const cw = D.cellMeta(vc, 'computedWrite');
      if (cw && cw.kind !== D.V.BOTTOM) stack.push(cw);
      if (vc.fields) {
        for (const fk in vc.fields) {
          const fv = vc.fields[fk];
          if (fv && fv.kind !== D.V.BOTTOM) stack.push(fv);
        }
      }
      continue;
    }
    if (diag) diag.reason = 'other:' + cur.kind;
    return true;
  }
  return false;
}

function protoCellHasNoExoticStringProto(state, pid) {
  const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
  if (!pc) return true;
  if (D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasAccessor')) return false;
  if ((pc.getters && Object.keys(pc.getters).length > 0) ||
      (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
  if (pc.protoUnknown || pc.protos) return false;
  if (pid === 'builtin:Object.prototype') {
    if (pc.proto !== undefined && pc.proto !== null) return false;
  } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
    return false;
  }
  const anyV = D.cellMeta(pc, 'any');
  if (anyV && valueMayContainExoticStringProto(state, anyV)) return false;
  const cw = D.cellMeta(pc, 'computedWrite');
  if (cw && valueMayContainExoticStringProto(state, cw)) return false;
  if (pc.fields) {
    for (const fk in pc.fields) {
      if (valueMayContainExoticStringProto(state, pc.fields[fk])) return false;
    }
  }
  return true;
}

const EMPTY_CALLABLE_KEY_SET = D.freezeSet(new Set());
const ALL_CALLABLE_KEYS = Object.freeze({ all: true, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: null, kinds: JSON_CALLABLE_KIND.ALL });
const NUMERIC_ONLY_CALLABLE_KEYS = Object.freeze({ all: false, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: null, kinds: JSON_CALLABLE_KIND.ALL });

function mkAllCallableKeys(kinds) {
  return kinds === JSON_CALLABLE_KIND.ALL
    ? ALL_CALLABLE_KEYS
    : Object.freeze({ all: true, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: null, kinds });
}

function callableKeysFromKeyVal(keyVal, kinds) {
  const kMask = (typeof kinds === 'number' && kinds !== 0) ? kinds : JSON_CALLABLE_KIND.ALL;
  if (typeof keyVal === 'string') {
    return Object.freeze({ all: false, numeric: false, exact: D.freezeSet(new Set([keyVal])), excluded: null, kinds: kMask });
  }
  if (!keyVal || keyVal.kind === D.V.BOTTOM) return mkAllCallableKeys(kMask);
  const vars = D.disjunctVariants(keyVal);
  if (vars.length === 0) return mkAllCallableKeys(kMask);
  const exact = new Set();
  let numeric = false;
  let hasAll = false;
  let sharedExcl = null;
  for (let i = 0; i < vars.length; i++) {
    const kv = vars[i];
    if (!kv || kv.kind === D.V.BOTTOM) continue;
    if (kv.kind === D.V.CONCRETE && (kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function' && typeof kv.value !== 'symbol'))) {
      exact.add(String(kv.value));
      continue;
    }
    if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0 &&
        kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function' && typeof x !== 'symbol'))) {
      for (let oi = 0; oi < kv.values.length; oi++) exact.add(String(kv.values[oi]));
      continue;
    }
    if (kv.kind === D.V.INTERVAL ||
        (kv.kind === D.V.OPAQUE && kv.typeName === 'Number' && !(kv.typeNames && kv.typeNames.size > 1)) ||
        (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
          kv.notMatchRe && kv.notMatchRe.source === '^$|[^0-9]')) {
      numeric = true;
      continue;
    }
    const kvExcl = new Set();
    if (kv.sanitizedFor && kv.sanitizedFor.size > 0) {
      for (const f of kv.sanitizedFor) {
        if (typeof f === 'string' && f.length > 1 && f.charCodeAt(0) === 33) {
          kvExcl.add(f.slice(1));
        }
      }
    }
    if (!hasAll) {
      hasAll = true;
      sharedExcl = kvExcl.size > 0 ? kvExcl : null;
    } else if (sharedExcl) {
      for (const k of Array.from(sharedExcl)) {
        if (!kvExcl.has(k)) sharedExcl.delete(k);
      }
      if (sharedExcl.size === 0) sharedExcl = null;
    }
  }
  if (hasAll) {
    if (sharedExcl) {
      for (const ek of exact) sharedExcl.delete(ek);
      if (numeric) {
        for (const k of Array.from(sharedExcl)) {
          if (/^(?:0|[1-9]\d*)$/.test(k)) sharedExcl.delete(k);
        }
      }
      if (sharedExcl.size === 0) sharedExcl = null;
    }
    return sharedExcl
      ? Object.freeze({ all: true, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: D.freezeSet(sharedExcl), kinds: kMask })
      : mkAllCallableKeys(kMask);
  }
  if (exact.size > BOUNDS.MAX_EXACT_LOOP_ITERATIONS) return mkAllCallableKeys(kMask);
  if (exact.size === 0 && numeric) {
    return kMask === JSON_CALLABLE_KIND.ALL
      ? NUMERIC_ONLY_CALLABLE_KEYS
      : Object.freeze({ all: false, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: null, kinds: kMask });
  }
  if (exact.size === 0) return mkAllCallableKeys(kMask);
  return Object.freeze({ all: false, numeric, exact: D.freezeSet(exact), excluded: null, kinds: kMask });
}

function mergeJsonPropCallableKeys(prev, inc) {
  if (!inc) return { next: prev, changed: false };
  if (!prev) return { next: inc, changed: true };
  if (prev === inc) return { next: prev, changed: false };
  const prevKinds = typeof prev.kinds === 'number' ? prev.kinds : JSON_CALLABLE_KIND.ALL;
  const incKinds = typeof inc.kinds === 'number' ? inc.kinds : JSON_CALLABLE_KIND.ALL;
  const nextKinds = prevKinds | incKinds;
  const kindsChanged = nextKinds !== prevKinds;
  if (prev.all && !prev.excluded) {
    if (!kindsChanged) return { next: prev, changed: false };
    return { next: mkAllCallableKeys(nextKinds), changed: true };
  }
  if (inc.all && !inc.excluded) {
    return { next: mkAllCallableKeys(nextKinds), changed: true };
  }
  if (!prev.all && !inc.all) {
    const nextNum = !!(prev.numeric || inc.numeric);
    let anyNew = kindsChanged || (nextNum !== !!prev.numeric);
    if (!anyNew) {
      for (const k of inc.exact) {
        if (!prev.exact.has(k)) { anyNew = true; break; }
      }
    }
    if (!anyNew) return { next: prev, changed: false };
    const merged = new Set(prev.exact);
    for (const k of inc.exact) merged.add(k);
    if (merged.size > BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
      return { next: mkAllCallableKeys(nextKinds), changed: true };
    }
    return {
      next: Object.freeze({ all: false, numeric: nextNum, exact: D.freezeSet(merged), excluded: null, kinds: nextKinds }),
      changed: true,
    };
  }
  const allSide = prev.all ? prev : inc;
  const otherSide = prev.all ? inc : prev;
  let nextExcl = allSide.excluded ? new Set(allSide.excluded) : null;
  if (nextExcl) {
    if (otherSide.all) {
      const otherExcl = otherSide.excluded;
      if (!otherExcl) {
        nextExcl = null;
      } else {
        for (const k of Array.from(nextExcl)) {
          if (!otherExcl.has(k)) nextExcl.delete(k);
        }
      }
    } else {
      for (const ek of otherSide.exact) nextExcl.delete(ek);
      if (otherSide.numeric) {
        for (const k of Array.from(nextExcl)) {
          if (/^(?:0|[1-9]\d*)$/.test(k)) nextExcl.delete(k);
        }
      }
    }
    if (nextExcl && nextExcl.size === 0) nextExcl = null;
  }
  if (prev.all) {
    const sameExcl = (!prev.excluded && !nextExcl) ||
      (prev.excluded && nextExcl && prev.excluded.size === nextExcl.size);
    if (sameExcl && !kindsChanged) return { next: prev, changed: false };
  }
  return {
    next: nextExcl
      ? Object.freeze({ all: true, numeric: true, exact: EMPTY_CALLABLE_KEY_SET, excluded: D.freezeSet(nextExcl), kinds: nextKinds })
      : mkAllCallableKeys(nextKinds),
    changed: true,
  };
}

function mergeJsonPropCallableKeysIntoCtx(ctx, incoming) {
  if (!ctx || !ctx.opaque || !incoming) return;
  const wasWritten = !!ctx.opaque.jsonPropCallableWritten;
  ctx.opaque.jsonPropCallableWritten = true;
  const { next, changed } = mergeJsonPropCallableKeys(ctx.opaque.jsonPropCallableKeys, incoming);
  if (changed || !wasWritten) {
    ctx.opaque.jsonPropCallableKeys = next;
    ctx.opaque.jsonPropCallableKeysEpoch = (ctx.opaque.jsonPropCallableKeysEpoch || 0) + 1;
  }
}

function recordJsonPropCallableKeys(ctx, keyVal, kinds) {
  if (!ctx || !ctx.opaque) return;
  mergeJsonPropCallableKeysIntoCtx(ctx, callableKeysFromKeyVal(keyVal, kinds));
}

function jsonPropCallableKindsMask(ctx) {
  if (!ctx || !ctx.opaque || !ctx.opaque.jsonPropCallableWritten) return 0;
  if (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated) return JSON_CALLABLE_KIND.ALL;
  const ck = ctx.opaque.jsonPropCallableKeys;
  if (!ck || typeof ck.kinds !== 'number') return JSON_CALLABLE_KIND.ALL;
  return ck.kinds;
}

function jsonPropCallableMayMatchProp(ctx, propName) {
  if (!ctx || !ctx.opaque || !ctx.opaque.jsonPropCallableWritten) return false;
  if (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated) return true;
  const ck = ctx.opaque.jsonPropCallableKeys;
  if (!ck) return true;
  if (typeof propName !== 'string') return true;
  if (ck.all) return !(ck.excluded && ck.excluded.has(propName));
  if (ck.exact && ck.exact.has(propName)) return true;
  if (ck.numeric && /^(?:0|[1-9]\d*)$/.test(propName)) return true;
  return false;
}

function jsonPropCallableMayMatchKey(ctx, keyVal, cwKeyCouldMatchPropFn) {
  if (!ctx || !ctx.opaque || !ctx.opaque.jsonPropCallableWritten) return false;
  if (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated) return true;
  const ck = ctx.opaque.jsonPropCallableKeys;
  if (!ck) return true;
  if (!keyVal || keyVal.kind === D.V.BOTTOM) return false;
  if (ck.all) {
    if (!ck.excluded || ck.excluded.size === 0) return true;
    const kvs = D.disjunctVariants(keyVal);
    for (let i = 0; i < kvs.length; i++) {
      const kv = kvs[i];
      if (!kv || kv.kind === D.V.BOTTOM) continue;
      if (kv.kind === D.V.CONCRETE) {
        if (kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function')) return true;
        if (!ck.excluded.has(String(kv.value))) return true;
        continue;
      }
      if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
        for (let oi = 0; oi < kv.values.length; oi++) {
          const ov = kv.values[oi];
          if (ov !== null && (typeof ov === 'object' || typeof ov === 'function')) return true;
          if (!ck.excluded.has(String(ov))) return true;
        }
        continue;
      }
      return true;
    }
    return false;
  }
  if (ck.numeric) {
    const kvs = D.disjunctVariants(keyVal);
    for (let i = 0; i < kvs.length; i++) {
      const kv = kvs[i];
      if (!kv || kv.kind === D.V.BOTTOM) continue;
      if (kv.kind === D.V.CONCRETE) {
        if (kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function')) return true;
        if (/^(?:0|[1-9]\d*)$/.test(String(kv.value))) return true;
        continue;
      }
      if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
        for (let oi = 0; oi < kv.values.length; oi++) {
          const ov = kv.values[oi];
          if (ov !== null && (typeof ov === 'object' || typeof ov === 'function')) return true;
          if (/^(?:0|[1-9]\d*)$/.test(String(ov))) return true;
        }
        continue;
      }
      return true;
    }
  }
  if (ck.exact && ck.exact.size > 0) {
    for (const ek of ck.exact) {
      if (!cwKeyCouldMatchPropFn || cwKeyCouldMatchPropFn(keyVal, ek)) return true;
    }
  }
  return false;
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
  if (val.kind === D.V.INTERVAL || val.kind === D.V.STR_PATTERN ||
      (val.kind === D.V.CONCRETE && (val.value === null ||
        (typeof val.value !== 'object' && typeof val.value !== 'function' &&
         typeof val.value !== 'symbol' && typeof val.value !== 'bigint'))) ||
      (val.kind === D.V.OPAQUE && !(val.typeNames && val.typeNames.size > 1) &&
        (val.typeName === 'String' || val.typeName === 'Number' || val.typeName === 'Boolean'))) {
    return;
  }
  const rawHeap = (state && state.heap) ? D.overlayWithoutReadLog(state.heap) : null;
  const rawState = (rawHeap && rawHeap !== state.heap) ? { heap: rawHeap } : state;
  const callableMask = tgtMayBeJson ? callableKindsMask(rawState, val) : 0;
  if (callableMask !== 0) {
    const firstCallable = !ctx.opaque.jsonPropCallableWritten;
    recordJsonPropCallableKeys(ctx, keyVal, callableMask);
    if (firstCallable && ctx.profiler) {
      profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropCallableWritten', loc, targetVal, keyVal, val);
    }
  }
  const cleanTrie = (rawHeap && rawHeap._trie && (!rawHeap.own || rawHeap.own.size === 0)) ? rawHeap._trie : null;
  let purePassed = false;
  if (tgtMayBeJson && !ctx.opaque.jsonPropMutated) {
    const seenPure = new Set();
    const pureTrieOk = (cleanTrie && ctx.opaque.verifiedEscapedPureCells)
      ? (ctx.opaque.verifiedEscapedPureCells.get(cleanTrie) || null)
      : null;
    if (valueStaysInJsonClosure(rawState, val, false, seenPure, null, null, ctx.opaque.jsonEscapedLastCell, pureTrieOk)) {
      purePassed = true;
      registerJsonEscapedObjs(ctx, rawState, seenPure, true);
      if (cleanTrie && ctx.opaque.verifiedEscapedPureCells && seenPure.size > 0) {
        let s = pureTrieOk;
        if (!s) { s = new WeakSet(); ctx.opaque.verifiedEscapedPureCells.set(cleanTrie, s); }
        for (const oid of seenPure) {
          const c = D.overlayGetRaw(rawHeap, oid);
          if (c) s.add(c);
        }
      }
      if (!ctx.opaque.jsonOrProtoMutated) {
        registerJsonEscapedObjs(ctx, rawState, seenPure, false);
        if (cleanTrie && ctx.opaque.verifiedEscapedProtoCells && seenPure.size > 0) {
          let s = ctx.opaque.verifiedEscapedProtoCells.get(cleanTrie);
          if (!s) { s = new WeakSet(); ctx.opaque.verifiedEscapedProtoCells.set(cleanTrie, s); }
          for (const oid of seenPure) {
            const c = D.overlayGetRaw(rawHeap, oid);
            if (c) s.add(c);
          }
        }
      }
    } else {
      ctx.opaque.jsonPropMutated = true;
      if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, targetVal, keyVal, val);
    }
  }
  // Pure JSON closure strictly excludes String/Function/Proxy/non-writable/accessor
  // cells and String.prototype/Function.prototype, so `purePassed` guarantees
  // `!valueMayContainExoticStringProto`.
  if (!purePassed && !ctx.opaque.jsonOrProtoExoticWritten) {
    const ed = ctx.profiler ? { reason: null } : null;
    if (valueMayContainExoticStringProto(rawState, val, ed)) {
      ctx.opaque.jsonOrProtoExoticWritten = true;
      if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoExoticWritten', loc, targetVal, keyVal, (ed && ed.reason) || val);
    }
  }
  if (!purePassed && !ctx.opaque.jsonOrProtoMutated) {
    const seenProto = new Set();
    const protoTrieOk = (cleanTrie && ctx.opaque.verifiedEscapedProtoCells)
      ? (ctx.opaque.verifiedEscapedProtoCells.get(cleanTrie) || null)
      : null;
    if (valueStaysInJsonClosure(rawState, val, true, seenProto, null, null, ctx.opaque.jsonOrProtoEscapedLastCell, protoTrieOk)) {
      registerJsonEscapedObjs(ctx, rawState, seenProto, false);
      if (cleanTrie && ctx.opaque.verifiedEscapedProtoCells && seenProto.size > 0) {
        let s = protoTrieOk;
        if (!s) { s = new WeakSet(); ctx.opaque.verifiedEscapedProtoCells.set(cleanTrie, s); }
        for (const oid of seenProto) {
          const c = D.overlayGetRaw(rawHeap, oid);
          if (c) s.add(c);
        }
      }
    } else {
      ctx.opaque.jsonOrProtoMutated = true;
      if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, targetVal, keyVal, val);
    }
  }
}

function jsonPropCallableSingleSpecialKey(ctx) {
  if (!ctx || !ctx.opaque || !ctx.opaque.jsonPropCallableWritten) return null;
  if (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated) return null;
  const ck = ctx.opaque.jsonPropCallableKeys;
  if (!ck || ck.all || ck.numeric || !ck.exact || ck.exact.size !== 1) return null;
  const only = ck.exact.values().next().value;
  return (only === 'constructor' || only === '__proto__' || only === 'prototype') ? only : null;
}

function narrowJsonOrProtoCallableVal(ctx, baseVal, loc, builtinCtorValue, mask, tagSpecialOwnKey) {
  if (mask === 0) return D.withTypeNames(baseVal, NON_CALLABLE_JSON_OR_PROTO_TYPES);
  if ((mask & JSON_CALLABLE_KIND.Other) !== 0) return baseVal;
  const spKey = tagSpecialOwnKey ? jsonPropCallableSingleSpecialKey(ctx) : null;
  const parts = [D.withTypeNames(baseVal, NON_CALLABLE_JSON_OR_PROTO_TYPES)];
  const ctorPairs = [
    [JSON_CALLABLE_KIND.Object, 'Object'],
    [JSON_CALLABLE_KIND.Array, 'Array'],
    [JSON_CALLABLE_KIND.Function, 'Function'],
    [JSON_CALLABLE_KIND.String, 'String'],
    [JSON_CALLABLE_KIND.Number, 'Number'],
    [JSON_CALLABLE_KIND.Boolean, 'Boolean'],
  ];
  for (let ci = 0; ci < ctorPairs.length; ci++) {
    if ((mask & ctorPairs[ci][0]) === 0) continue;
    let cv = builtinCtorValue(ctx, ctorPairs[ci][1], loc);
    if (!cv) return baseVal;
    if (baseVal.labels && baseVal.labels.size > 0) cv = D.withLabels(cv, baseVal.labels);
    if (baseVal.assumptionIds && baseVal.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, baseVal.assumptionIds);
    if (spKey) cv = Object.freeze(Object.assign({}, cv, { implicitProtoKey: spKey }));
    parts.push(cv);
  }
  if ((mask & JSON_CALLABLE_KIND.Method) !== 0) {
    parts.push(Object.freeze(Object.assign({}, baseVal, spKey
      ? { typeName: 'Function', implicitProtoKey: spKey }
      : { typeName: 'Function' })));
  }
  return D.joinMany(parts, ctx && ctx.typeDB);
}

module.exports = Object.freeze({
  JSON_CALLABLE_KIND,
  NON_CALLABLE_JSON_OR_PROTO_TYPES,
  cellHasCustomProtoForMeta,
  jsonPropCallableKindsMask,
  jsonPropCallableMayMatchKey,
  jsonPropCallableMayMatchProp,
  mergeJsonPropCallableKeysIntoCtx,
  narrowJsonOrProtoCallableVal,
  nextJsonDepthForRead,
  noteOpaquePropWrite,
  protoCellHasNoExoticStringProto,
  protoCellStaysInJsonClosure,
  valueCanIntroduceCustomProto,
  valueMayBeCallable,
  valueMayContainExoticStringProto,
  valueStaysInJsonClosure,
  verifyJsonEscapedHeapCells,
});
