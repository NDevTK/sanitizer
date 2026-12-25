// transfer/props/proto-provenance.js — built-in prototype pollution write
// recording and read-side ViaStep provenance tagging extracted from
// transfer/props.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { hasOwn } = require('../primitives.js');

function resolveSplitRootForSym(ctx, symName) {
  const symTable = ctx && ctx.symbols && ctx.symbols.table;
  if (!symTable || !symName) return symName;
  const meta = symTable[symName];
  if (meta && meta.parent && symTable[meta.parent] && symTable[meta.parent].splitRoot) {
    return meta.parent;
  }
  if (meta && meta.splitRoot) return symName;
  for (const k in symTable) {
    const m = symTable[k];
    if (m && m.splitRoot && m.splitSourceSorts && hasOwn(m.splitSourceSorts, symName)) {
      return k;
    }
  }
  return symName;
}

function extractWriteKeySymbol(ctx, keyVal) {
  if (!keyVal) return null;
  const symTable = ctx && ctx.symbols && ctx.symbols.table;
  const rawSymFromFormula = (f) => {
    if (!f) return null;
    if (f.symName) return f.symName;
    if (f.sorts) {
      const ks = Object.keys(f.sorts);
      if (ks.length === 1) return ks[0];
    }
    return null;
  };
  const resolveKeySym = (symName) => {
    if (!symName || !symTable) return symName || null;
    const meta = symTable[symName];
    // Preserve a non-zero split element (e.g. `pointer.split('/').slice(1)`
    // yields elements starting at splitIndex=1) so PoC synthesis knows a
    // leading separator is required; index 0 collapses to the split root.
    if (meta && meta.parent && symTable[meta.parent] &&
        symTable[meta.parent].splitRoot) {
      return (typeof meta.splitIndex === 'number' && meta.splitIndex > 0)
        ? symName
        : meta.parent;
    }
    return resolveSplitRootForSym(ctx, symName);
  };
  const directRaw = rawSymFromFormula(D.valueFormula(keyVal));
  if (directRaw) return resolveKeySym(directRaw);
  if (typeof keyVal._keySourceSym === 'string' && keyVal._keySourceSym.length > 0) {
    return resolveKeySym(keyVal._keySourceSym);
  }
  if (keyVal.kind === D.V.DISJUNCT && Array.isArray(keyVal.variants)) {
    let commonSplitRoot = null;
    let minSplitIdx = Infinity;
    let minSplitSym = null;
    let allSplit = false;
    let commonOther = null;
    let commonKeySrc = null;
    for (let i = 0; i < keyVal.variants.length; i++) {
      const v = keyVal.variants[i];
      const raw = rawSymFromFormula(D.valueFormula(v));
      if (raw && symTable) {
        const m = symTable[raw];
        if (m && m.parent && symTable[m.parent] && symTable[m.parent].splitRoot) {
          if (commonSplitRoot === null) { commonSplitRoot = m.parent; allSplit = true; }
          else if (commonSplitRoot !== m.parent) { allSplit = false; commonSplitRoot = ''; }
          const idx = typeof m.splitIndex === 'number' ? m.splitIndex : 0;
          if (idx < minSplitIdx) { minSplitIdx = idx; minSplitSym = raw; }
        } else {
          const s = resolveSplitRootForSym(ctx, raw);
          if (s) {
            if (commonOther === null) commonOther = s;
            else if (commonOther !== s) commonOther = '';
          }
        }
      }
      if (v && typeof v._keySourceSym === 'string' && v._keySourceSym.length > 0) {
        if (commonKeySrc === null) commonKeySrc = v._keySourceSym;
        else if (commonKeySrc !== v._keySourceSym) commonKeySrc = '';
      }
    }
    if (allSplit && commonSplitRoot) {
      return (minSplitIdx > 0 && minSplitIdx < Infinity && minSplitSym)
        ? minSplitSym
        : commonSplitRoot;
    }
    if (commonOther) return commonOther;
    if (commonKeySrc) return resolveKeySym(commonKeySrc);
  }
  // Fallback for loop-widened split/key strings: trace assumptionIds back to
  // the originating source delivery & symbol table entry (e.g. `path.split('.')`).
  const ids = keyVal.assumptionIds;
  const deliveryById = ctx && ctx.symbols && ctx.symbols.deliveryByAssumptionId;
  if (deliveryById && symTable && ids && ids.length > 0) {
    for (let i = ids.length - 1; i >= 0; i--) {
      const deliv = deliveryById[ids[i]];
      if (!deliv) continue;
      for (const symName in symTable) {
        const m = symTable[symName];
        if (!m || m.parent || m.splitRoot) continue;
        if (deliv.queryParam && m.queryParam === deliv.queryParam && m.delivery === deliv.delivery) {
          return resolveSplitRootForSym(ctx, symName);
        }
        if (deliv.storageKey && m.storageKey === deliv.storageKey && m.delivery === deliv.delivery) {
          return resolveSplitRootForSym(ctx, symName);
        }
        if (deliv.cookieKey && m.cookieKey === deliv.cookieKey && m.delivery === deliv.delivery) {
          return resolveSplitRootForSym(ctx, symName);
        }
        if (!deliv.queryParam && !deliv.storageKey && !deliv.cookieKey &&
            deliv.delivery && m.delivery === deliv.delivery) {
          return resolveSplitRootForSym(ctx, symName);
        }
      }
    }
  }
  return null;
}

function inferProtoKeyPaths(targetObjId, targetVariant) {
  const byKey = new Map();
  const pushPath = (arr, coercedNonString) => {
    const k = arr.join('.');
    const prev = byKey.get(k);
    if (!prev) {
      byKey.set(k, { keyPath: Object.freeze(arr), keyCoercedNonString: !!coercedNonString });
    } else if (prev.keyCoercedNonString && !coercedNonString) {
      // Direct string path is reachable, so non-string coercion is not required.
      byKey.set(k, { keyPath: prev.keyPath, keyCoercedNonString: false });
    }
  };
  const pps = targetVariant && Array.isArray(targetVariant._protoPath) ? targetVariant._protoPath : null;
  if (pps && pps.length > 0) {
    for (let i = 0; i < pps.length; i++) {
      const rawTag = pps[i];
      const coerced = typeof rawTag === 'string' && rawTag.endsWith(':coerced');
      const tag = coerced ? rawTag.slice(0, -':coerced'.length) : rawTag;
      if (tag === '__proto__') pushPath(['__proto__'], coerced);
      else if (tag === 'constructor.prototype') pushPath(['constructor', 'prototype'], coerced);
      else if (tag) pushPath([tag], coerced);
    }
  }
  if (byKey.size === 0 && targetVariant && targetVariant.implicitProtoKey) {
    if (targetVariant.implicitProtoKey === '__proto__') pushPath(['__proto__'], false);
    else if (targetVariant.implicitProtoKey === 'prototype') pushPath(['constructor', 'prototype'], false);
  }
  if (byKey.size === 0) {
    const fallbackName = (typeof targetObjId === 'string' && targetObjId.startsWith('builtin:'))
      ? targetObjId.slice('builtin:'.length)
      : 'Object.prototype';
    pushPath([fallbackName], false);
  }
  return Array.from(byKey.values());
}

function valueHasObjectRef(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.boundCall) return true;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      const vv = v.variants[i];
      if (vv && (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.boundCall)) return true;
    }
  }
  return false;
}

// Record provenance whenever a tainted value or object/array container write
// mutates a built-in prototype cell (`builtin:Object.prototype`,
// `builtin:Array.prototype`, …). Zero overhead when built-in prototypes are
// untouched.
function recordProtoPollutionWrite(ctx, targetObjId, targetVariant, propName, keyVal, val, loc) {
  if (!ctx || typeof targetObjId !== 'string' || !targetObjId.startsWith('builtin:')) return;
  const hasDirectLabels = !!(val && val.labels && val.labels.size > 0);
  const hasObjRef = !!(val && valueHasObjectRef(val));
  if (!hasDirectLabels && !hasObjRef) return;
  if (!ctx.tamper.protoWrites) ctx.tamper.protoWrites = new Map();
  let list = ctx.tamper.protoWrites.get(targetObjId);
  if (!list) {
    list = [];
    ctx.tamper.protoWrites.set(targetObjId, list);
  }
  const targetName = targetObjId.slice('builtin:'.length);
  const writeProp = (typeof propName === 'string' && propName.length > 0) ? propName : null;
  const writeKeySymbol = writeProp === null ? extractWriteKeySymbol(ctx, keyVal) : null;
  const keyPaths = inferProtoKeyPaths(targetObjId, targetVariant);
  const valLabels = hasDirectLabels ? Array.from(val.labels) : [];
  const locKey = loc ? (loc.file + ':' + loc.pos) : '';
  for (let ki = 0; ki < keyPaths.length; ki++) {
    const kpInfo = keyPaths[ki];
    const kp = kpInfo.keyPath;
    const dupKey = targetName + '|' + (writeProp || '') + '|' + kp.join('.') + '|' + locKey + '|' + (writeKeySymbol || '');
    let existing = null;
    for (let i = 0; i < list.length; i++) {
      if (list[i]._key === dupKey) { existing = list[i]; break; }
    }
    if (existing) {
      const prevSize = existing.valLabels.size;
      for (let li = 0; li < valLabels.length; li++) existing.valLabels.add(valLabels[li]);
      let mutated = existing.valLabels.size !== prevSize;
      if (hasObjRef && !existing.hasObjWrite) {
        existing.hasObjWrite = true;
        mutated = true;
      }
      if (!kpInfo.keyCoercedNonString && existing.keyCoercedNonString) {
        existing.keyCoercedNonString = false;
        mutated = true;
      }
      if (mutated) list._ver = (list._ver || 0) + 1;
    } else {
      list.push({
        _key: dupKey,
        target: targetName,
        keyPath: kp,
        keyCoercedNonString: !!kpInfo.keyCoercedNonString,
        writeProp,
        writeKeySymbol,
        writeLoc: loc || null,
        valLabels: new Set(valLabels),
        hasObjWrite: hasObjRef,
      });
      list._ver = (list._ver || 0) + 1;
    }
  }
}

// Tag a tainted value or object/array reference inherited from a polluted
// built-in prototype cell with structured `prototype-pollution` `ViaStep`
// records so both direct and nested (`({}).nested.html`, `({}).arr`) reads
// carry prototype-pollution provenance.
function tagProtoPollutionRead(ctx, val, protoObjId, propName, loc) {
  if (!ctx || !ctx.tamper.protoWrites || !val || val.kind === D.V.BOTTOM) return val;
  const hasDirectLabels = !!(val.labels && val.labels.size > 0);
  const hasObjRef = valueHasObjectRef(val);
  if (!hasDirectLabels && !hasObjRef) return val;
  if (typeof protoObjId !== 'string' || !protoObjId.startsWith('builtin:')) return val;
  const writes = ctx.tamper.protoWrites.get(protoObjId);
  if (!writes || writes.length === 0) return val;
  const readProp = (typeof propName === 'string' && propName.length > 0) ? propName : null;
  const labelSig = !hasDirectLabels ? ''
    : (val.labels.size === 1
      ? val.labels.values().next().value
      : Array.from(val.labels).sort().join('\x01'));
  const locKey = loc ? ((loc.file || '') + ':' + (loc.pos != null ? loc.pos : '')) : '';
  const ver = writes._ver || 0;
  const cacheKey = protoObjId + '\0' + (readProp || '') + '\0' + locKey + '\0' + ver + '\0' + labelSig + '\0' + (hasObjRef ? '1' : '0');
  let cache = ctx.tamper.protoReadCache;
  if (!cache) {
    cache = new Map();
    ctx.tamper.protoReadCache = cache;
  } else if (cache.size > 8192) {
    cache.clear();
  }
  let entry = cache.get(cacheKey);
  if (entry === undefined) {
    const steps = [];
    for (let i = 0; i < writes.length; i++) {
      const w = writes[i];
      if (w.writeProp !== null && readProp !== null && w.writeProp !== readProp) continue;
      let matched = !!(hasObjRef && w.hasObjWrite);
      if (!matched && hasDirectLabels) {
        for (const l of val.labels) {
          if (w.valLabels.has(l)) { matched = true; break; }
        }
      }
      if (!matched) continue;
      const step = {
        kind: 'prototype-pollution',
        target: w.target,
        property: readProp || w.writeProp || null,
        keyPath: w.keyPath,
        writeLoc: w.writeLoc || null,
        readLoc: loc || null,
        writeKeySymbol: w.writeKeySymbol || null,
      };
      if (w.keyCoercedNonString) step.keyCoercedNonString = true;
      steps.push(Object.freeze(step));
    }
    entry = steps.length > 0
      ? { steps: Object.freeze(steps), valMap: new WeakMap() }
      : { steps: null, valMap: null };
    cache.set(cacheKey, entry);
  }
  if (!entry.steps) return val;
  const cachedVal = entry.valMap.get(val);
  if (cachedVal !== undefined) return cachedVal;
  const tagged = D.attachViaIfFlowCarrier(val, entry.steps);
  entry.valMap.set(val, tagged);
  return tagged;
}

module.exports = Object.freeze({
  recordProtoPollutionWrite,
  tagProtoPollutionRead,
});
