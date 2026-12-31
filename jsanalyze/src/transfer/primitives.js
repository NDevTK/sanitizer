// transfer/primitives.js — bottom-layer transfer helpers and constants
//
// Pure / context-only primitives shared across transfer submodules
// (TypeDB lookups, label sets, Promise unwrapping, heap taint collection,
// class prototype / accessor lookup, environment/allocation site IDs,
// throw markers, and escape tracking). Depends ONLY on `ir.js`,
// `domain.js`, and `transfer/operators.js` — zero dependency on
// `transfer.js`, `worklist.js`, or any higher transfer submodule.

'use strict';

const { OP } = require('../ir.js');
const BOUNDS = require('../bounds.js');
const D = require('../domain.js');
const { isStringLikeValue } = require('./operators.js');

const ERROR_CTORS = new Set([
  'Error', 'TypeError', 'RangeError', 'SyntaxError',
  'ReferenceError', 'URIError', 'EvalError', 'AggregateError',
]);

// A class's methods live on the class cell (`protoFields` / `protoGetters` /
// `protoSetters` / `protoSymbols` / `protoPrivates`, copied onto each
// instance at construction). `C.prototype` is a separate heap object,
// `<classObjId>:proto`, that holds whatever code adds to the prototype
// afterwards — `C.prototype.m = f`, `Object.defineProperty(C.prototype, …)`
// — and is consulted by every instance of `C` and of its subclasses.
const CLASS_PROTO_SUFFIX = ':proto';

// Method name under which `x[Symbol.iterator]` of a built-in iterable
// is dispatched to the built-in models. Not a valid identifier, so it
// cannot collide with a real method.
const DEFAULT_ITERATOR_METHOD = '@@iterator';

// HTML5 §13.3 raw-text / script-data elements whose `innerHTML` serializer
// emits text children literally without escaping `&`, `<`, or `>`.
const RAW_TEXT_DOM_TYPES = new Set([
  'HTMLStyleElement', 'HTMLScriptElement', 'HTMLIFrameElement',
]);
const RAW_TEXT_TAG_NAMES = new Set([
  'style', 'script', 'xmp', 'iframe', 'noembed', 'noframes', 'plaintext', 'noscript',
]);

const NON_NULL_PRIM_TYPES = new Set([
  'Math', 'JSON', 'Reflect', 'String', 'Number', 'Boolean', 'BigInt', 'Symbol',
]);

// --- Prototype-safe TypeDB helpers --------------------------------------

function hasOwn(obj, key) {
  return obj != null && Object.prototype.hasOwnProperty.call(obj, key);
}

function dbRoot(db, name) {
  return (db && db.roots && typeof name === 'string' && hasOwn(db.roots, name))
    ? db.roots[name]
    : null;
}

function dbType(db, name) {
  return (db && db.types && typeof name === 'string' && hasOwn(db.types, name))
    ? db.types[name]
    : null;
}

function dbEvent(db, name) {
  return (db && db.eventMap && typeof name === 'string' && hasOwn(db.eventMap, name))
    ? db.eventMap[name]
    : null;
}

function mergeLabelSets(a, b) {
  const la = a || D.EMPTY_LABELS;
  const lb = b || D.EMPTY_LABELS;
  if (la.size === 0) return lb;
  if (lb.size === 0) return la;
  if (la === lb) return la;
  const out = new Set(la);
  for (const x of lb) out.add(x);
  return D.freezeSet(out);
}

// --- Promise unwrapping -------------------------------------------------

// Iteratively unwrap `async` function Promise wrappers when code
// accesses properties or invokes an awaited value (since `await`
// passes through at the AST level). Preserves Promise wrappers
// when calling Promise methods (`then`, `catch`, `finally`).
function unwrapPromiseVariant(v) {
  let cur = v;
  const seen = new Set();
  while (cur && !seen.has(cur)) {
    // A promise can carry a value known at creation (`resolutionValue`)
    // and one delivered through its resolver functions (`_promiseBox`,
    // see "Promise boxes" in interproc.js); what it resolves to is their join.
    const boxed = cur._promiseBox ? cur._promiseBox.value : null;
    if (cur.resolutionValue || boxed) {
      seen.add(cur);
      cur = (cur.resolutionValue && boxed)
        ? D.join(cur.resolutionValue, boxed)
        : (cur.resolutionValue || boxed);
      continue;
    }
    if (cur.kind === D.V.OPAQUE && cur.typeName === 'Promise' && cur.innerType) {
      let unwrapped = D.opaque(
        cur.assumptionIds || [], cur.innerType,
        cur.provenance && cur.provenance[0], cur.labels
      );
      if (cur.formula) unwrapped = D.withFormula(unwrapped, cur.formula);
      if (cur.sanitizedFor && cur.labels && cur.labels.size > 0) {
        unwrapped = D.withSanitizedFor(unwrapped, cur.sanitizedFor);
      }
      if (cur.jsonDecoded) {
        unwrapped = Object.freeze(Object.assign({}, unwrapped, { jsonDecoded: true }));
      }
      return unwrapped;
    }
    break;
  }
  return cur;
}

function unwrapPromiseValue(val) {
  if (!val || val.kind === D.V.BOTTOM) return val;
  if (val.kind === D.V.DISJUNCT) {
    let changed = false;
    const out = val.variants.map(v => {
      const u = unwrapPromiseVariant(v);
      if (u !== v) changed = true;
      return u;
    });
    return changed ? D.disjunct(out, val.provenance) : val;
  }
  return unwrapPromiseVariant(val);
}

// --- Reachable heap taint -----------------------------------------------

// Collect taint labels and assumption chains reachable from a
// list of Values through heap objects and DOM cells (cycle-safe).
function collectReachableHeapTaint(state, values) {
  let labels = D.EMPTY_LABELS;
  const chainSet = new Set();
  const chainIds = [];
  const visitedCells = new Set();
  const work = [];
  for (const v of values) {
    if (v) work.push(v);
  }
  while (work.length > 0) {
    const cur = work.pop();
    if (!cur || cur.kind === D.V.BOTTOM) continue;
    if (cur.kind === D.V.DISJUNCT) {
      for (const variant of cur.variants) work.push(variant);
      continue;
    }
    if (cur.labels && cur.labels.size > 0) {
      labels = mergeLabelSets(labels, cur.labels);
    }
    if (cur.assumptionIds) {
      for (const id of cur.assumptionIds) {
        if (!chainSet.has(id)) { chainSet.add(id); chainIds.push(id); }
      }
    }
    if (cur.resolutionValue) {
      work.push(cur.resolutionValue);
    }
    if (cur.kind === D.V.OBJECT && cur.objId && !visitedCells.has(cur.objId)) {
      visitedCells.add(cur.objId);
      const cell = D.overlayGet(state.heap, cur.objId);
      if (cell) {
        D.forEachCellValue(cell, (fv, mapName, k) => {
          if (mapName === 'fields' && k === 'length' && cell.kind === 'Array') return;
          if (fv) work.push(fv);
        });
      }
    } else if (cur.kind === D.V.OPAQUE && cur.domCell && !visitedCells.has(cur.domCell)) {
      visitedCells.add(cur.domCell);
      const cell = D.overlayGet(state.heap, cur.domCell);
      if (cell) {
        D.forEachCellValue(cell, (fv) => {
          if (fv) work.push(fv);
        });
      }
    }
  }
  return { labels, chainIds };
}

function taintReachFingerprint(reached, ctx, includeAllChains, baseLabels, baseChains) {
  let lk = '';
  const hasRL = !!(reached && reached.labels && reached.labels.size > 0);
  const hasBL = !!(baseLabels && baseLabels.size > 0);
  if (hasRL || hasBL) {
    if (hasRL && !hasBL) {
      lk = reached.labels.size === 1
        ? reached.labels.values().next().value
        : Array.from(reached.labels).sort().join('\x01');
    } else if (hasBL && !hasRL) {
      lk = baseLabels.size === 1
        ? baseLabels.values().next().value
        : Array.from(baseLabels).sort().join('\x01');
    } else {
      const merged = new Set(baseLabels);
      for (const l of reached.labels) merged.add(l);
      lk = merged.size === 1
        ? merged.values().next().value
        : Array.from(merged).sort().join('\x01');
    }
  }
  let ck = '';
  const rChains = reached && reached.chainIds && reached.chainIds.length > 0 ? reached.chainIds : null;
  const bChains = baseChains && baseChains.length > 0 ? baseChains : null;
  if (rChains || bChains) {
    let ids = rChains && bChains ? bChains.concat(rChains) : (rChains || bChains);
    if (!includeAllChains && ctx && ctx.assumptions) {
      const recIds = ctx.alloc && ctx.alloc.recCutoffAssumptionIds;
      let filtered = null;
      for (let i = 0; i < ids.length; i++) {
        const id = ids[i];
        if (recIds && recIds.has(id)) continue;
        const rec = ctx.assumptions.recordOf(id);
        if (rec && (rec.severity !== 'soundness' || rec.reason === 'unimplemented')) continue;
        if (!filtered) filtered = [];
        filtered.push(id);
      }
      ids = filtered || [];
    }
    if (ids.length === 1) {
      ck = String(ids[0]);
    } else if (ids.length > 1) {
      ck = Array.from(new Set(ids)).sort((a, b) => a - b).join(',');
    }
  }
  const sk = (reached && reached.hitStops && reached.hitStops.length > 0)
    ? ('\x03' + reached.hitStops.join('\x01'))
    : '';
  return lk + '\x02' + ck + sk;
}

const _EMPTY_CELL_TAINT = Object.freeze({
  labels: D.EMPTY_LABELS,
  chainIds: null,
  childObjIds: null,
  childDomIds: null,
});
const _cellTaintInfoCache = new WeakMap();
const _domCellTaintInfoCache = new WeakMap();
const _trieTaintReachCache = new WeakMap();
const _propTaintReachCache = new WeakMap();
const _trieMutDiffCache = new WeakMap();

function getCellTaintInfo(cell, isDom) {
  if (!cell) return _EMPTY_CELL_TAINT;
  const frozen = Object.isFrozen(cell);
  const cache = isDom ? _domCellTaintInfoCache : _cellTaintInfoCache;
  if (frozen) {
    const cached = cache.get(cell);
    if (cached !== undefined) return cached;
  }
  let labels = D.EMPTY_LABELS;
  let chainSet = null;
  let chainIds = null;
  let objSet = null;
  let childObjIds = null;
  let domSet = null;
  let childDomIds = null;
  const work = [];
  D.forEachCellValue(cell, (fv, mapName, k) => {
    if (!isDom && mapName === 'fields' && k === 'length' && cell.kind === 'Array') return;
    if (fv) work.push(fv);
  });
  while (work.length > 0) {
    const cur = work.pop();
    if (!cur || cur.kind === D.V.BOTTOM) continue;
    if (cur.kind === D.V.DISJUNCT) {
      for (let i = 0; i < cur.variants.length; i++) work.push(cur.variants[i]);
      continue;
    }
    if (cur.labels && cur.labels.size > 0) {
      labels = mergeLabelSets(labels, cur.labels);
    }
    if (cur.assumptionIds && cur.assumptionIds.length > 0) {
      if (!chainSet) { chainSet = new Set(); chainIds = []; }
      for (let i = 0; i < cur.assumptionIds.length; i++) {
        const id = cur.assumptionIds[i];
        if (!chainSet.has(id)) { chainSet.add(id); chainIds.push(id); }
      }
    }
    if (cur.resolutionValue) work.push(cur.resolutionValue);
    if (cur.kind === D.V.OBJECT && cur.objId) {
      if (!objSet) { objSet = new Set(); childObjIds = []; }
      if (!objSet.has(cur.objId)) { objSet.add(cur.objId); childObjIds.push(cur.objId); }
    } else if (cur.kind === D.V.OPAQUE && cur.domCell) {
      if (!domSet) { domSet = new Set(); childDomIds = []; }
      if (!domSet.has(cur.domCell)) { domSet.add(cur.domCell); childDomIds.push(cur.domCell); }
    }
  }
  const info = (labels.size === 0 && !chainIds && !childObjIds && !childDomIds)
    ? _EMPTY_CELL_TAINT
    : Object.freeze({
        labels,
        chainIds: chainIds ? Object.freeze(chainIds) : null,
        childObjIds: childObjIds ? Object.freeze(childObjIds) : null,
        childDomIds: childDomIds ? Object.freeze(childDomIds) : null,
      });
  if (frozen) cache.set(cell, info);
  return info;
}

function taintInfoEqual(a, b) {
  if (a === b) return true;
  if (!a || !b) return false;
  if (a.labels.size !== b.labels.size) return false;
  if ((a.chainIds ? a.chainIds.length : 0) !== (b.chainIds ? b.chainIds.length : 0)) return false;
  if ((a.childObjIds ? a.childObjIds.length : 0) !== (b.childObjIds ? b.childObjIds.length : 0)) return false;
  if ((a.childDomIds ? a.childDomIds.length : 0) !== (b.childDomIds ? b.childDomIds.length : 0)) return false;
  if (a.labels.size > 0) {
    for (const l of a.labels) if (!b.labels.has(l)) return false;
  }
  if (a.chainIds) {
    for (let i = 0; i < a.chainIds.length; i++) if (a.chainIds[i] !== b.chainIds[i]) return false;
  }
  if (a.childObjIds) {
    for (let i = 0; i < a.childObjIds.length; i++) if (a.childObjIds[i] !== b.childObjIds[i]) return false;
  }
  if (a.childDomIds) {
    for (let i = 0; i < a.childDomIds.length; i++) if (a.childDomIds[i] !== b.childDomIds[i]) return false;
  }
  return true;
}

function collectReachableHeapTaintRaw(heap, rootIds, stopIds, cacheKey, ctx) {
  if (!heap || !Array.isArray(rootIds) || rootIds.length === 0) {
    return { labels: D.EMPTY_LABELS, chainIds: [] };
  }
  const trie = D.overlayTrieOrNull(heap);
  const canCache = !!(trie && (cacheKey || !stopIds || Array.isArray(stopIds)));
  let trieMap = null;
  let key = cacheKey || null;
  if (canCache) {
    if (!key) {
      key = rootIds.join('\x01') + '\x02' + (Array.isArray(stopIds) && stopIds.length > 0 ? stopIds.join('\x01') : '');
    }
    trieMap = _trieTaintReachCache.get(trie);
    if (trieMap) {
      const hit = trieMap.get(key);
      if (hit !== undefined) return hit;
    }
    if (ctx && ctx.caches && ctx.caches.taintReachPrev) {
      const prev = ctx.caches.taintReachPrev.get(key);
      if (prev && prev.trie !== trie) {
        const same = D.trieForEachDiff(prev.trie, trie, (k, c1, c2) => {
          if (!prev.visited.has(k)) return true;
          const isDom1 = D.isDomCellKey(k) || !!(c1 && c1.isDomCell);
          const isDom2 = D.isDomCellKey(k) || !!(c2 && c2.isDomCell);
          if (isDom1 !== isDom2) return false;
          return taintInfoEqual(getCellTaintInfo(c1, isDom1), getCellTaintInfo(c2, isDom2));
        });
        if (same) {
          prev.trie = trie;
          if (!trieMap) {
            trieMap = new Map();
            _trieTaintReachCache.set(trie, trieMap);
          }
          trieMap.set(key, prev.out);
          return prev.out;
        }
      }
    }
  }
  let labels = D.EMPTY_LABELS;
  let chainSet = null;
  const chainIds = [];
  let hitStops = null;
  const stopSet = Array.isArray(stopIds) && stopIds.length > 0
    ? new Set(stopIds)
    : (stopIds && typeof stopIds.has === 'function' ? stopIds : null);
  const visitedCells = new Set();
  const cellStack = [];
  for (let i = 0; i < rootIds.length; i++) {
    const cid = rootIds[i];
    if (!cid || visitedCells.has(cid)) continue;
    if (stopSet && stopSet.has(cid)) {
      if (!hitStops) hitStops = new Set();
      hitStops.add(cid);
      continue;
    }
    visitedCells.add(cid);
    cellStack.push(cid);
  }
  while (cellStack.length > 0) {
    const cid = cellStack.pop();
    const cell = D.overlayGetRaw(heap, cid);
    if (!cell) continue;
    const isDom = D.isDomCellKey(cid) || !!cell.isDomCell;
    const info = getCellTaintInfo(cell, isDom);
    if (info === _EMPTY_CELL_TAINT) continue;
    if (info.labels.size > 0) {
      labels = mergeLabelSets(labels, info.labels);
    }
    if (info.chainIds) {
      if (!chainSet) chainSet = new Set();
      for (let i = 0; i < info.chainIds.length; i++) {
        const id = info.chainIds[i];
        if (!chainSet.has(id)) { chainSet.add(id); chainIds.push(id); }
      }
    }
    if (info.childObjIds) {
      for (let i = 0; i < info.childObjIds.length; i++) {
        const ch = info.childObjIds[i];
        if (stopSet && stopSet.has(ch)) {
          if (!hitStops) hitStops = new Set();
          hitStops.add(ch);
          continue;
        }
        if (!visitedCells.has(ch)) {
          visitedCells.add(ch);
          cellStack.push(ch);
        }
      }
    }
    if (info.childDomIds) {
      for (let i = 0; i < info.childDomIds.length; i++) {
        const ch = info.childDomIds[i];
        if (stopSet && stopSet.has(ch)) {
          if (!hitStops) hitStops = new Set();
          hitStops.add(ch);
          continue;
        }
        if (!visitedCells.has(ch)) {
          visitedCells.add(ch);
          cellStack.push(ch);
        }
      }
    }
  }
  const out = Object.freeze({
    labels,
    chainIds: Object.freeze(chainIds),
    hitStops: hitStops ? Object.freeze(Array.from(hitStops).sort()) : null,
  });
  if (canCache && key) {
    if (!trieMap) {
      trieMap = new Map();
      _trieTaintReachCache.set(trie, trieMap);
    }
    trieMap.set(key, out);
    if (ctx && ctx.caches) {
      if (!ctx.caches.taintReachPrev) ctx.caches.taintReachPrev = new Map();
      ctx.caches.taintReachPrev.set(key, { trie, visited: visitedCells, out });
    }
  }
  return out;
}

function recordTaintReachCheck(ctx, roots, stopIds, baseLabels, baseChains) {
  if (!ctx || !ctx.frame || !Array.isArray(roots) || roots.length === 0) return;
  const rArr = roots.length > 1 ? Array.from(new Set(roots)).sort() : roots.slice();
  const sArr = (Array.isArray(stopIds) && stopIds.length > 0)
    ? Array.from(new Set(stopIds)).sort()
    : null;
  const key = rArr.join('\x01') + '\x02' + (sArr ? sArr.join('\x01') : '');
  if (!ctx.frame.taintReachChecks) ctx.frame.taintReachChecks = new Map();
  const normBL = (baseLabels && baseLabels.size > 0) ? D.freezeSet(new Set(baseLabels)) : null;
  const normBC = (Array.isArray(baseChains) && baseChains.length > 0) ? Array.from(new Set(baseChains)) : null;
  const prev = ctx.frame.taintReachChecks.get(key);
  if (!prev) {
    ctx.frame.taintReachChecks.set(key, { key, roots: rArr, stopIds: sArr, baseLabels: normBL, baseChains: normBC });
  } else {
    // Sound lattice meet: when two cutoffs in the same activation query the
    // same `(roots, stopIds)` subgraph with different fixed direct/mutated
    // base sets `A` and `B`, intersecting `A ∩ B` guarantees that equality
    // under `(A ∩ B) ∪ X` implies equality under both `A ∪ X` and `B ∪ X`.
    let nextBL = null;
    if (prev.baseLabels && normBL) {
      const inter = new Set();
      for (const l of prev.baseLabels) {
        if (normBL.has(l)) inter.add(l);
      }
      if (inter.size > 0) nextBL = D.freezeSet(inter);
    }
    let nextBC = null;
    if (prev.baseChains && normBC) {
      const nbSet = new Set(normBC);
      const inter = [];
      for (let i = 0; i < prev.baseChains.length; i++) {
        if (nbSet.has(prev.baseChains[i])) inter.push(prev.baseChains[i]);
      }
      if (inter.length > 0) nextBC = inter;
    }
    if (nextBL !== prev.baseLabels || nextBC !== prev.baseChains) {
      ctx.frame.taintReachChecks.set(key, { key, roots: rArr, stopIds: sArr, baseLabels: nextBL, baseChains: nextBC });
    }
  }
}

function markMutatedPreCellRead(targetHeap, rawPreHeap, curHeap, mid) {
  if (!targetHeap || targetHeap._readLog === undefined) return;
  const rl = targetHeap._readLog;
  if (rl._full && rl._full.has(mid)) return;
  const curC = D.overlayGetRaw(curHeap, mid);
  const preC = D.overlayGetRaw(rawPreHeap, mid);
  const fwMap = rl._fieldWrites ? rl._fieldWrites.get(mid) : null;
  const fwPoison = rl._fieldWritePoison;
  if (!curC || !preC || !fwMap || fwMap.size === 0 || (fwPoison && fwPoison.has(mid)) ||
      !D.cellStructEquivForFieldCache(preC, curC)) {
    D.overlayGet(targetHeap, mid);
    return;
  }
  const preF = preC.fields || null;
  const curF = curC.fields || null;
  if (preC.maybeAbsentFields !== curC.maybeAbsentFields || preC.absentOwn !== curC.absentOwn ||
      preC.nonEnum !== curC.nonEnum || preC.nonConfig !== curC.nonConfig) {
    D.overlayGet(targetHeap, mid);
    return;
  }
  if (preF) {
    for (const k in preF) {
      if (Object.prototype.hasOwnProperty.call(preF, k) &&
          !(curF && Object.prototype.hasOwnProperty.call(curF, k))) {
        D.overlayGet(targetHeap, mid);
        return;
      }
    }
  }
  D.overlayGetStruct(targetHeap, mid);
  if (curF) {
    for (const fk in curF) {
      if (!Object.prototype.hasOwnProperty.call(curF, fk)) continue;
      const curV = curF[fk];
      const hadPre = !!(preF && Object.prototype.hasOwnProperty.call(preF, fk));
      const preV = hadPre ? preF[fk] : undefined;
      if (hadPre && curV !== preV && fwMap.has(fk) &&
          !(fwPoison && fwPoison.has(mid + '\x00' + fk)) &&
          D.equals(curV, fwMap.get(fk)) &&
          !D.leq(preV, curV, null, null, true)) {
        continue;
      }
      D.overlayGetField(targetHeap, mid, fk);
    }
  }
}

function collectReachableHeapTaintForCutoff(ctx, state, values) {
  const rawPreHeap = ctx && ctx.frame && ctx.frame.recencyPreHeap;
  if (!rawPreHeap || !state || !state.heap || state.heap._readLog === undefined) {
    return collectReachableHeapTaint(state, values);
  }
  let labels = D.EMPTY_LABELS;
  let fixedLabels = D.EMPTY_LABELS;
  const chainSet = new Set();
  const chainIds = [];
  const fixedChainSet = new Set();
  const fixedChainIds = [];
  const visitedCells = new Set();
  const boundaryUnmutated = new Set();
  const mutatedPreCells = new Set();
  const stopCells = new Set();
  const cellCids = [];
  const cellFromMut = [];
  const cellIsDom = [];
  const workVals = [];
  for (let i = 0; i < values.length; i++) {
    if (values[i]) workVals.push(values[i]);
  }
  while (workVals.length > 0) {
    const cur = workVals.pop();
    if (!cur || cur.kind === D.V.BOTTOM) continue;
    if (cur.kind === D.V.DISJUNCT) {
      for (let i = 0; i < cur.variants.length; i++) workVals.push(cur.variants[i]);
      continue;
    }
    if (cur.labels && cur.labels.size > 0) {
      labels = mergeLabelSets(labels, cur.labels);
      fixedLabels = mergeLabelSets(fixedLabels, cur.labels);
    }
    if (cur.assumptionIds) {
      for (let i = 0; i < cur.assumptionIds.length; i++) {
        const id = cur.assumptionIds[i];
        if (!chainSet.has(id)) { chainSet.add(id); chainIds.push(id); }
        if (!fixedChainSet.has(id)) { fixedChainSet.add(id); fixedChainIds.push(id); }
      }
    }
    if (cur.resolutionValue) workVals.push(cur.resolutionValue);
    if (cur.kind === D.V.OBJECT && cur.objId) {
      cellCids.push(cur.objId);
      cellFromMut.push(true);
      cellIsDom.push(false);
    } else if (cur.kind === D.V.OPAQUE && cur.domCell) {
      cellCids.push(cur.domCell);
      cellFromMut.push(true);
      cellIsDom.push(true);
    }
  }
  while (cellCids.length > 0) {
    const cid = cellCids.pop();
    const fromMut = cellFromMut.pop();
    const isDomRef = cellIsDom.pop();
    const alreadyVis = visitedCells.has(cid);
    if (alreadyVis && !fromMut) continue;
    const curC = D.overlayGetRaw(state.heap, cid);
    const preC = D.overlayGetRaw(rawPreHeap, cid);
    let unchanged = curC === preC;
    if (!unchanged && curC !== undefined && preC !== undefined) {
      const isDom0 = isDomRef || D.isDomCellKey(cid) || !!curC.isDomCell;
      if (getCellTaintInfo(curC, isDom0) === _EMPTY_CELL_TAINT &&
          getCellTaintInfo(preC, isDom0) === _EMPTY_CELL_TAINT) {
        unchanged = true;
      }
    }
    let childFromMut = !unchanged;
    if (unchanged) {
      if (fromMut) {
        if (cid.indexOf('#r') !== -1) {
          D.overlayGet(state.heap, cid);
          childFromMut = true;
        } else {
          boundaryUnmutated.add(cid);
        }
      }
    } else if (preC !== undefined) {
      stopCells.add(cid);
      mutatedPreCells.add(cid);
    }
    if (alreadyVis) continue;
    visitedCells.add(cid);
    if (!curC) continue;
    const isDom = isDomRef || D.isDomCellKey(cid) || !!curC.isDomCell;
    const info = getCellTaintInfo(curC, isDom);
    if (info === _EMPTY_CELL_TAINT) continue;
    if (info.labels.size > 0) {
      labels = mergeLabelSets(labels, info.labels);
      if (childFromMut) fixedLabels = mergeLabelSets(fixedLabels, info.labels);
    }
    if (info.chainIds) {
      for (let i = 0; i < info.chainIds.length; i++) {
        const id = info.chainIds[i];
        if (!chainSet.has(id)) { chainSet.add(id); chainIds.push(id); }
        if (childFromMut && !fixedChainSet.has(id)) { fixedChainSet.add(id); fixedChainIds.push(id); }
      }
    }
    if (info.childObjIds) {
      for (let i = 0; i < info.childObjIds.length; i++) {
        const ch = info.childObjIds[i];
        if (childFromMut || !visitedCells.has(ch)) {
          cellCids.push(ch);
          cellFromMut.push(childFromMut);
          cellIsDom.push(false);
        }
      }
    }
    if (info.childDomIds) {
      for (let i = 0; i < info.childDomIds.length; i++) {
        const ch = info.childDomIds[i];
        if (childFromMut || !visitedCells.has(ch)) {
          cellCids.push(ch);
          cellFromMut.push(childFromMut);
          cellIsDom.push(true);
        }
      }
    }
  }
  for (const mid of mutatedPreCells) {
    markMutatedPreCellRead(state.heap, rawPreHeap, state.heap, mid);
  }
  if (boundaryUnmutated.size > 0) {
    recordTaintReachCheck(
      ctx,
      Array.from(boundaryUnmutated),
      stopCells.size > 0 ? Array.from(stopCells) : null,
      fixedLabels.size > 0 ? fixedLabels : null,
      fixedChainIds.length > 0 ? fixedChainIds : null
    );
  }
  return { labels, chainIds };
}

function applyPropagatedTaintReach(ctx, parentStateHeap, parentPreHeap, rawChildPreHeap, entry, baseLabels, baseChains) {
  if (entry.mutatedPreCells) {
    for (let i = 0; i < entry.mutatedPreCells.length; i++) {
      markMutatedPreCellRead(parentStateHeap, parentPreHeap, rawChildPreHeap, entry.mutatedPreCells[i]);
    }
  }
  if (entry.boundaryUnmutated && entry.boundaryUnmutated.length > 0) {
    let effLabels = (baseLabels && baseLabels.size > 0) ? baseLabels : D.EMPTY_LABELS;
    if (entry.mutLabels && entry.mutLabels.size > 0) {
      effLabels = mergeLabelSets(effLabels, entry.mutLabels);
    }
    let effChains = null;
    const hasBaseC = Array.isArray(baseChains) && baseChains.length > 0;
    const hasMutC = entry.mutChainIds && entry.mutChainIds.length > 0;
    if (hasBaseC && hasMutC) effChains = baseChains.concat(entry.mutChainIds);
    else if (hasBaseC) effChains = baseChains;
    else if (hasMutC) effChains = entry.mutChainIds;
    recordTaintReachCheck(
      ctx,
      entry.boundaryUnmutated,
      entry.parentStopCells,
      effLabels.size > 0 ? effLabels : null,
      effChains
    );
  }
}

function propagateTaintReachCheckToParent(ctx, parentStateHeap, rawChildPreHeap, roots, stopIds, baseLabels, baseChains, checkKey) {
  if (!ctx || !ctx.frame || !parentStateHeap || parentStateHeap._readLog === undefined) return;
  if (!rawChildPreHeap || !Array.isArray(roots) || roots.length === 0) return;
  const parentPreHeap = ctx.frame.recencyPreHeap;
  const childStopSet = (Array.isArray(stopIds) && stopIds.length > 0) ? new Set(stopIds) : null;
  if (!parentPreHeap) {
    const visited = new Set();
    const cellStack = [];
    for (let i = 0; i < roots.length; i++) {
      const cid = roots[i];
      if (!cid || visited.has(cid) || (childStopSet && childStopSet.has(cid))) continue;
      visited.add(cid);
      cellStack.push(cid);
    }
    while (cellStack.length > 0) {
      const cid = cellStack.pop();
      D.overlayGet(parentStateHeap, cid);
      const cell = D.overlayGetRaw(rawChildPreHeap, cid);
      if (!cell) continue;
      const isDom = D.isDomCellKey(cid) || !!cell.isDomCell;
      const info = getCellTaintInfo(cell, isDom);
      if (info === _EMPTY_CELL_TAINT) continue;
      if (info.childObjIds) {
        for (let i = 0; i < info.childObjIds.length; i++) {
          const ch = info.childObjIds[i];
          if (!visited.has(ch) && !(childStopSet && childStopSet.has(ch))) {
            visited.add(ch);
            cellStack.push(ch);
          }
        }
      }
      if (info.childDomIds) {
        for (let i = 0; i < info.childDomIds.length; i++) {
          const ch = info.childDomIds[i];
          if (!visited.has(ch) && !(childStopSet && childStopSet.has(ch))) {
            visited.add(ch);
            cellStack.push(ch);
          }
        }
      }
    }
    return;
  }
  const childPreTrie = D.overlayTrieOrNull(rawChildPreHeap);
  const parentPreTrie = D.overlayTrieOrNull(parentPreHeap);
  let propCacheMap = null;
  let propKey = checkKey || null;
  if (childPreTrie && parentPreTrie) {
    if (childPreTrie === parentPreTrie) {
      let anyRecent = false;
      const fastRoots = [];
      for (let i = 0; i < roots.length; i++) {
        const cid = roots[i];
        if (!cid || (childStopSet && childStopSet.has(cid))) continue;
        if (cid.indexOf('#r') !== -1) { anyRecent = true; break; }
        fastRoots.push(cid);
      }
      if (!anyRecent) {
        if (fastRoots.length > 0) {
          let fastStops = null;
          if (childStopSet) {
            for (const sid of childStopSet) {
              if (D.overlayGetRaw(parentPreHeap, sid) !== undefined) {
                if (!fastStops) fastStops = [];
                fastStops.push(sid);
              }
            }
          }
          recordTaintReachCheck(
            ctx,
            fastRoots,
            fastStops,
            (baseLabels && baseLabels.size > 0) ? baseLabels : null,
            (Array.isArray(baseChains) && baseChains.length > 0) ? baseChains : null
          );
        }
        return;
      }
    }
    if (!propKey) {
      propKey = roots.join('\x01') + '\x02' + (Array.isArray(stopIds) && stopIds.length > 0 ? stopIds.join('\x01') : '');
    }
    let byParent = _propTaintReachCache.get(childPreTrie);
    if (byParent) {
      propCacheMap = byParent.get(parentPreTrie);
      if (propCacheMap) {
        const cached = propCacheMap.get(propKey);
        if (cached !== undefined) {
          applyPropagatedTaintReach(ctx, parentStateHeap, parentPreHeap, rawChildPreHeap, cached, baseLabels, baseChains);
          return;
        }
      }
    }
    if (ctx && ctx.caches && ctx.caches.propTaintReachPrev) {
      const pMap = ctx.caches.propTaintReachPrev.get(parentPreTrie);
      const prev = pMap ? pMap.get(propKey) : null;
      if (prev && prev.childTrie !== childPreTrie) {
        const same = D.trieForEachDiff(prev.childTrie, childPreTrie, (k, c1, c2) => {
          if (!prev.visited.has(k)) return true;
          const preC = D.overlayGetRaw(parentPreHeap, k);
          if (!c1 || !c2 || !preC) return false;
          const isDom1 = D.isDomCellKey(k) || !!c1.isDomCell;
          const isDom2 = D.isDomCellKey(k) || !!c2.isDomCell;
          if (isDom1 !== isDom2) return false;
          return getCellTaintInfo(c1, isDom1) === _EMPTY_CELL_TAINT &&
            getCellTaintInfo(c2, isDom2) === _EMPTY_CELL_TAINT &&
            getCellTaintInfo(preC, isDom1) === _EMPTY_CELL_TAINT;
        });
        if (same) {
          prev.childTrie = childPreTrie;
          if (!byParent) { byParent = new WeakMap(); _propTaintReachCache.set(childPreTrie, byParent); }
          if (!propCacheMap) { propCacheMap = new Map(); byParent.set(parentPreTrie, propCacheMap); }
          propCacheMap.set(propKey, prev.computed);
          applyPropagatedTaintReach(ctx, parentStateHeap, parentPreHeap, rawChildPreHeap, prev.computed, baseLabels, baseChains);
          return;
        }
      }
    }
    // O(K log N) zero-unstopped-mutation fast path: if no pre-existing cell
    // outside `childStopSet` changed taint info between `parentPreTrie` and
    // `childPreTrie` and every root is unchanged and non-recent, no reachable
    // cell can be mutated.
    let diffByParent = _trieMutDiffCache.get(childPreTrie);
    let mutKeys = diffByParent ? diffByParent.get(parentPreTrie) : undefined;
    if (mutKeys === undefined) {
      const list = [];
      D.trieForEachDiff(parentPreTrie, childPreTrie, (k, preC, curC) => {
        if (preC === undefined) return true;
        if (curC !== undefined) {
          const isDom = D.isDomCellKey(k) || !!curC.isDomCell;
          if (!!curC.isDomCell === !!preC.isDomCell &&
              getCellTaintInfo(curC, isDom) === _EMPTY_CELL_TAINT &&
              getCellTaintInfo(preC, isDom) === _EMPTY_CELL_TAINT) {
            return true;
          }
        }
        list.push(k);
        return true;
      });
      mutKeys = list.length > 0 ? Object.freeze(list) : null;
      if (!diffByParent) { diffByParent = new WeakMap(); _trieMutDiffCache.set(childPreTrie, diffByParent); }
      diffByParent.set(parentPreTrie, mutKeys);
    }
    let hasUnstoppedMut = false;
    if (mutKeys) {
      for (let mi = 0; mi < mutKeys.length; mi++) {
        if (!(childStopSet && childStopSet.has(mutKeys[mi]))) {
          hasUnstoppedMut = true;
          break;
        }
      }
    }
    if (!hasUnstoppedMut) {
      let fastOk = true;
      const fastRoots = [];
      for (let i = 0; i < roots.length; i++) {
        const cid = roots[i];
        if (!cid || (childStopSet && childStopSet.has(cid))) continue;
        if (cid.indexOf('#r') !== -1) { fastOk = false; break; }
        const curC = D.overlayGetRaw(rawChildPreHeap, cid);
        const preC = D.overlayGetRaw(parentPreHeap, cid);
        if (curC !== preC) {
          if (!curC || !preC) { fastOk = false; break; }
          const isDom0 = D.isDomCellKey(cid) || !!curC.isDomCell;
          if (getCellTaintInfo(curC, isDom0) !== _EMPTY_CELL_TAINT ||
              getCellTaintInfo(preC, isDom0) !== _EMPTY_CELL_TAINT) {
            fastOk = false;
            break;
          }
        }
        fastRoots.push(cid);
      }
      if (fastOk) {
        let fastStops = null;
        if (childStopSet) {
          for (const sid of childStopSet) {
            if (D.overlayGetRaw(parentPreHeap, sid) !== undefined) {
              if (!fastStops) fastStops = [];
              fastStops.push(sid);
            }
          }
        }
        const fastComputed = Object.freeze({
          boundaryUnmutated: fastRoots.length > 0 ? Object.freeze(fastRoots) : null,
          mutatedPreCells: null,
          parentStopCells: fastStops ? Object.freeze(fastStops) : null,
          mutLabels: D.EMPTY_LABELS,
          mutChainIds: null,
        });
        if (!byParent) { byParent = new WeakMap(); _propTaintReachCache.set(childPreTrie, byParent); }
        if (!propCacheMap) { propCacheMap = new Map(); byParent.set(parentPreTrie, propCacheMap); }
        propCacheMap.set(propKey, fastComputed);
        applyPropagatedTaintReach(ctx, parentStateHeap, parentPreHeap, rawChildPreHeap, fastComputed, baseLabels, baseChains);
        return;
      }
    }
  }
  let mutLabels = D.EMPTY_LABELS;
  let mutChainSet = null;
  let mutChainIds = null;
  const visitedCells = new Set();
  const boundaryUnmutated = new Set();
  const mutatedPreCells = new Set();
  const parentStopCells = new Set();
  if (childStopSet) {
    for (const sid of childStopSet) {
      if (D.overlayGetRaw(parentPreHeap, sid) !== undefined) parentStopCells.add(sid);
    }
  }
  const cellCids = [];
  const cellFromMut = [];
  for (let i = 0; i < roots.length; i++) {
    const cid = roots[i];
    if (cid && !(childStopSet && childStopSet.has(cid))) {
      cellCids.push(cid);
      cellFromMut.push(true);
    }
  }
  while (cellCids.length > 0) {
    const cid = cellCids.pop();
    const fromMut = cellFromMut.pop();
    const alreadyVis = visitedCells.has(cid);
    if (alreadyVis && !fromMut) continue;
    const curC = D.overlayGetRaw(rawChildPreHeap, cid);
    const preC = D.overlayGetRaw(parentPreHeap, cid);
    let unchanged = curC === preC;
    if (!unchanged && curC !== undefined && preC !== undefined) {
      const isDom0 = D.isDomCellKey(cid) || !!curC.isDomCell;
      if (getCellTaintInfo(curC, isDom0) === _EMPTY_CELL_TAINT &&
          getCellTaintInfo(preC, isDom0) === _EMPTY_CELL_TAINT) {
        unchanged = true;
      }
    }
    let childFromMut = !unchanged;
    if (unchanged) {
      if (fromMut) {
        if (cid.indexOf('#r') !== -1) {
          mutatedPreCells.add(cid);
          childFromMut = true;
        } else {
          boundaryUnmutated.add(cid);
        }
      }
    } else if (preC !== undefined) {
      parentStopCells.add(cid);
      mutatedPreCells.add(cid);
    }
    if (alreadyVis) continue;
    visitedCells.add(cid);
    if (!curC) continue;
    const isDom = D.isDomCellKey(cid) || !!curC.isDomCell;
    const info = getCellTaintInfo(curC, isDom);
    if (info === _EMPTY_CELL_TAINT) continue;
    if (childFromMut) {
      if (info.labels.size > 0) {
        mutLabels = mergeLabelSets(mutLabels, info.labels);
      }
      if (info.chainIds) {
        if (!mutChainSet) { mutChainSet = new Set(); mutChainIds = []; }
        for (let i = 0; i < info.chainIds.length; i++) {
          const id = info.chainIds[i];
          if (!mutChainSet.has(id)) { mutChainSet.add(id); mutChainIds.push(id); }
        }
      }
    }
    if (info.childObjIds) {
      for (let i = 0; i < info.childObjIds.length; i++) {
        const ch = info.childObjIds[i];
        if (!(childStopSet && childStopSet.has(ch)) && (childFromMut || !visitedCells.has(ch))) {
          cellCids.push(ch);
          cellFromMut.push(childFromMut);
        }
      }
    }
    if (info.childDomIds) {
      for (let i = 0; i < info.childDomIds.length; i++) {
        const ch = info.childDomIds[i];
        if (!(childStopSet && childStopSet.has(ch)) && (childFromMut || !visitedCells.has(ch))) {
          cellCids.push(ch);
          cellFromMut.push(childFromMut);
        }
      }
    }
  }
  const computed = Object.freeze({
    boundaryUnmutated: boundaryUnmutated.size > 0 ? Object.freeze(Array.from(boundaryUnmutated)) : null,
    mutatedPreCells: mutatedPreCells.size > 0 ? Object.freeze(Array.from(mutatedPreCells)) : null,
    parentStopCells: parentStopCells.size > 0 ? Object.freeze(Array.from(parentStopCells)) : null,
    mutLabels,
    mutChainIds: (mutChainIds && mutChainIds.length > 0) ? Object.freeze(mutChainIds) : null,
  });
  if (childPreTrie && parentPreTrie && propKey) {
    let byParent = _propTaintReachCache.get(childPreTrie);
    if (!byParent) { byParent = new WeakMap(); _propTaintReachCache.set(childPreTrie, byParent); }
    if (!propCacheMap) { propCacheMap = new Map(); byParent.set(parentPreTrie, propCacheMap); }
    propCacheMap.set(propKey, computed);
    if (ctx && ctx.caches) {
      if (!ctx.caches.propTaintReachPrev) ctx.caches.propTaintReachPrev = new WeakMap();
      let pMap = ctx.caches.propTaintReachPrev.get(parentPreTrie);
      if (!pMap) { pMap = new Map(); ctx.caches.propTaintReachPrev.set(parentPreTrie, pMap); }
      pMap.set(propKey, { childTrie: childPreTrie, visited: visitedCells, computed });
    }
  }
  applyPropagatedTaintReach(ctx, parentStateHeap, parentPreHeap, rawChildPreHeap, computed, baseLabels, baseChains);
}

// --- Interprocedural hook -----------------------------------------------

// Interprocedural function analysis callback injected onto `ctx` by the
// worklist / pipeline scheduler, breaking the `transfer.js` <-> `worklist.js`
// dependency cycle cleanly.
function getAnalyseFunction(ctx) {
  if (ctx && typeof ctx.analyseFunction === 'function') {
    return ctx.analyseFunction;
  }
  throw new Error('jsanalyze: analysis context is missing `analyseFunction`');
}

const _moduleFnIndex = new WeakMap();

// O(1) lookup of an IR Function by id within a Module (lazily indexed once per
// module via a WeakMap, avoiding repeated linear scans of `module.functions`).
function getFunctionById(mod, fnId) {
  if (!mod || !fnId) return null;
  let idx = _moduleFnIndex.get(mod);
  if (!idx) {
    idx = new Map();
    const fns = mod.functions;
    if (Array.isArray(fns)) {
      for (let i = 0; i < fns.length; i++) {
        const f = fns[i];
        if (f && f.id) idx.set(f.id, f);
      }
    }
    if (mod.top && mod.top.id) idx.set(mod.top.id, mod.top);
    _moduleFnIndex.set(mod, idx);
  }
  let fn = idx.get(fnId);
  if (!fn && Array.isArray(mod.functions) && idx.size < mod.functions.length) {
    for (let i = 0; i < mod.functions.length; i++) {
      const f = mod.functions[i];
      if (f && f.id) idx.set(f.id, f);
    }
    fn = idx.get(fnId);
  }
  return fn || null;
}

// --- Class prototype & accessor lookup ----------------------------------

// The materialised prototype cells of an instance's classes, most
// derived first. Empty for anything that is not a class instance.
function classPrototypeCells(state, instCell) {
  const out = [];
  if (!instCell || !Array.isArray(instCell.classChain)) return out;
  for (let i = instCell.classChain.length - 1; i >= 0; i--) {
    const pc = D.overlayGet(state.heap, instCell.classChain[i] + CLASS_PROTO_SUFFIX);
    if (pc) out.push(pc);
  }
  return out;
}

// A member declared in the class body, read through `C.prototype`.
function classBodyMember(state, protoObjId, prop, mapName) {
  if (typeof protoObjId !== 'string' || !protoObjId.endsWith(CLASS_PROTO_SUFFIX)) return undefined;
  const targetMap = mapName || 'protoFields';
  let cls = D.overlayGet(state.heap, protoObjId.slice(0, -CLASS_PROTO_SUFFIX.length));
  const seen = new Set();
  while (cls && cls.kind === 'Class' && !seen.has(cls)) {
    seen.add(cls);
    const v = D.cellMapGet(cls, targetMap, prop);
    if (v !== undefined) return v;
    const parent = D.cellMeta(cls, 'parent');
    cls = (parent && parent.kind === D.V.OBJECT && parent.objId)
      ? D.overlayGet(state.heap, parent.objId)
      : null;
  }
  return undefined;
}

// Resolve the [[Prototype]] object ID of a class prototype (`O:cls:...:proto`):
// returns `undefined` if `protoObjId` does not correspond to a live Class cell,
// `null` for `class C extends null`, or the parent prototype ID string
// (`parentCls + ':proto'`, `parentCtor.prototype`, `'builtin:<Base>.prototype'`,
// or `'builtin:Object.prototype'`).
function classProtoParentId(state, protoObjId) {
  if (typeof protoObjId !== 'string' || !protoObjId.endsWith(CLASS_PROTO_SUFFIX)) return undefined;
  const clsId = protoObjId.slice(0, -CLASS_PROTO_SUFFIX.length);
  const cls = D.overlayGet(state.heap, clsId);
  if (!cls || cls.kind !== 'Class') return undefined;
  const parent = D.cellMeta(cls, 'parent');
  if (parent && parent.kind === D.V.OBJECT && parent.objId) {
    const pc = D.overlayGet(state.heap, parent.objId);
    if (pc && pc.kind === 'Class') return parent.objId + CLASS_PROTO_SUFFIX;
    if (pc && pc.fields && pc.fields.prototype &&
        pc.fields.prototype.kind === D.V.OBJECT && pc.fields.prototype.objId) {
      return pc.fields.prototype.objId;
    }
    return parent.objId + CLASS_PROTO_SUFFIX;
  }
  if (parent && parent.kind === D.V.CLOSURE && parent.fnCell) {
    const fc = D.overlayGet(state.heap, parent.fnCell);
    if (fc && fc.fields && fc.fields.prototype &&
        fc.fields.prototype.kind === D.V.OBJECT && fc.fields.prototype.objId) {
      return fc.fields.prototype.objId;
    }
    return parent.fnCell + CLASS_PROTO_SUFFIX;
  }
  if (parent && parent.kind === D.V.CONCRETE && parent.value === null) {
    return null;
  }
  if (cls.builtinBase) return 'builtin:' + cls.builtinBase + '.prototype';
  return 'builtin:Object.prototype';
}

// ECMA-262 §10.4.7 / §20.1.3: spec default [[Prototype]] of intrinsic
// `builtin:<X>.prototype` — its TypeDB `extends` parent's prototype, else
// %Object.prototype%; %Object.prototype% (an immutable-prototype exotic object)
// has null. Returns `undefined` for non-intrinsic object IDs.
function intrinsicDefaultParentId(db, protoId) {
  if (protoId === 'builtin:Object.prototype') return null;
  if (typeof protoId !== 'string' || !protoId.startsWith('builtin:') || !protoId.endsWith('.prototype')) return undefined;
  const td = dbType(db, protoId.slice(8, -10));
  return (td && typeof td.extends === 'string' && td.extends && td.extends !== protoId.slice(8, -10))
    ? 'builtin:' + td.extends + '.prototype'
    : 'builtin:Object.prototype';
}

const TYPED_ARRAY_CTOR_TYPES = new Set([
  'GlobalInt8ArrayCtor', 'GlobalUint8ArrayCtor', 'GlobalUint8ClampedArrayCtor',
  'GlobalInt16ArrayCtor', 'GlobalUint16ArrayCtor',
  'GlobalInt32ArrayCtor', 'GlobalUint32ArrayCtor',
  'GlobalFloat16ArrayCtor', 'GlobalFloat32ArrayCtor', 'GlobalFloat64ArrayCtor',
  'GlobalBigInt64ArrayCtor', 'GlobalBigUint64ArrayCtor',
]);

const NATIVE_ERROR_CTOR_TYPES = new Set([
  'GlobalTypeErrorCtor', 'GlobalRangeErrorCtor', 'GlobalSyntaxErrorCtor',
  'GlobalReferenceErrorCtor', 'GlobalURIErrorCtor', 'GlobalEvalErrorCtor',
  'GlobalAggregateErrorCtor',
]);

const FUNCTION_SUBCLASS_CTOR_TYPES = new Set([
  'GlobalAsyncFunctionCtor', 'GlobalGeneratorFunctionCtor', 'GlobalAsyncGeneratorFunctionCtor',
]);

const NAMESPACE_GLOBAL_TYPES = new Set([
  'GlobalMath', 'GlobalJSON', 'GlobalReflect', 'GlobalAtomics', 'GlobalIntl',
  'GlobalCSS', 'GlobalWebAssembly', 'Console',
]);

// ECMA-262 §23.2.5 / §20.5.6.2 / §27.3.2 / §27.4.2 / §27.7.2:
// Default [[Prototype]] of standard built-in constructors and namespaces.
function builtinCtorDefaultParent(db, typeName) {
  if (typeof typeName !== 'string' || !typeName) return null;
  if (TYPED_ARRAY_CTOR_TYPES.has(typeName)) return { kind: 'opaque', typeName: 'GlobalTypedArrayCtor' };
  if (NATIVE_ERROR_CTOR_TYPES.has(typeName)) return { kind: 'opaque', typeName: 'GlobalErrorCtor' };
  if (FUNCTION_SUBCLASS_CTOR_TYPES.has(typeName)) return { kind: 'opaque', typeName: 'GlobalFunctionCtor' };
  if (typeName === 'Function') return { kind: 'proto', objId: 'builtin:Function.prototype', typeName: 'Function' };
  if (NAMESPACE_GLOBAL_TYPES.has(typeName)) return { kind: 'proto', objId: 'builtin:Object.prototype', typeName: 'Object' };
  const td = dbType(db, typeName);
  if (td && (td.call || td.construct || td.prototypeName)) {
    return { kind: 'proto', objId: 'builtin:Function.prototype', typeName: 'Function' };
  }
  if (typeName.startsWith('Global') && typeName.endsWith('Ctor')) {
    return { kind: 'proto', objId: 'builtin:Function.prototype', typeName: 'Function' };
  }
  return null;
}

// Heap cell for a not-yet-materialised intrinsic (`builtin:<X>.prototype`) or
// class prototype (`<cls>:proto`) whose [[Prototype]] analysed code is about
// to replace (§10.1.2 OrdinarySetPrototypeOf), carrying its spec-default
// [[Prototype]] explicitly so a weak (may) update joins old and new parents.
// Null for other object IDs.
function materializeProtoTargetCell(ctx, state, objId, loc) {
  if (typeof objId !== 'string' || !(objId.startsWith('builtin:') || objId.endsWith(CLASS_PROTO_SUFFIX))) return null;
  const base = { kind: 'object', fields: Object.freeze(Object.create(null)), typeName: null, origin: loc };
  let dp = intrinsicDefaultParentId(ctx ? ctx.typeDB : null, objId);
  if (dp === undefined) dp = classProtoParentId(state, objId);
  if (dp !== undefined) D.applyProtoSet(base, new Set([dp]), false);
  return Object.freeze(base);
}

// Find all accessor closures for `prop` on a receiver (supporting
// multi-variant Disjunct accessors). An own data property of the
// same name wins: a class that assigns `this.v = …` in its
// constructor has shadowed the prototype accessor, which is what
// JS does too.
//
// `kind` is `'get'` or `'set'`. `namespace` is `'field'` (default),
// `'symbol'`, or `'private'`.
//
// The accessor may live on the object itself or anywhere up its
// prototype chain (`Object.defineProperty(Ctor.prototype, 'v',
// { get })`, the shape every compiled class has): the first object
// along the chain that defines `prop` — as data or as an accessor —
// decides.
function accessorClosures(state, obj, kind, prop, namespace) {
  if (!obj || !prop) return [];
  const isFnRoot = (obj.kind === D.V.CLOSURE || !!obj.boundCall) && !!obj.fnCell;
  const rootId = obj.kind === D.V.OBJECT ? obj.objId : (isFnRoot ? obj.fnCell : null);
  if (!rootId) return [];
  const closuresOf = (fn) => {
    if (!fn) return [];
    if (fn.kind === D.V.CLOSURE && fn.functionId) return [fn];
    if (fn.kind === D.V.DISJUNCT) {
      const out = [];
      for (const v of fn.variants) {
        if (v && v.kind === D.V.CLOSURE && v.functionId) out.push(v);
      }
      return out;
    }
    return [];
  };
  const isPlainFieldProp = namespace !== 'private' && namespace !== 'symbol' && typeof prop === 'string';
  const readCellForNs = (cid) => isPlainFieldProp
    ? D.overlayGetField(state.heap, cid, prop)
    : (namespace === 'symbol' ? D.overlayGetStruct(state.heap, cid) : D.overlayGet(state.heap, cid));
  const ownCell = readCellForNs(rootId);
  if (!ownCell && !isFnRoot) return [];
  if (namespace === 'private') {
    if (!ownCell) return [];
    const accMap = kind === 'set' ? 'privateSetters' : 'privateGetters';
    const v = D.cellMapGet(ownCell, accMap, prop);
    return v !== undefined ? closuresOf(v) : [];
  }
  const dataMap = namespace === 'symbol' ? 'symbols' : 'fields';
  const accMap = namespace === 'symbol'
    ? (kind === 'set' ? 'symbolSetters' : 'symbolGetters')
    : (kind === 'set' ? 'setters' : 'getters');
  const bodyDataMap = namespace === 'symbol' ? 'protoSymbols' : 'protoFields';
  const bodyAccMap = namespace === 'symbol'
    ? (kind === 'set' ? 'protoSymbolSetters' : 'protoSymbolGetters')
    : (kind === 'set' ? 'protoSetters' : 'protoGetters');
  const seen = new Set();
  const work = [rootId];
  const foundClosures = [];
  const seenFnIds = new Set();
  let exactHit = false;
  let anyMissBranch = false;
  const implicitBuiltinProtoOf = (id, c) => {
    if (id === 'builtin:Object.prototype') return null;
    if (id === rootId && isFnRoot) return 'builtin:Function.prototype';
    if (typeof id === 'string' && id.startsWith('builtin:') && id.endsWith('.prototype')) {
      return 'builtin:Object.prototype';
    }
    if (c) {
      if (c.kind === 'Array') return 'builtin:Array.prototype';
      if (c.kind === 'RegExp') return 'builtin:RegExp.prototype';
      if (c.kind === 'Map') return 'builtin:Map.prototype';
      if (c.kind === 'Set') return 'builtin:Set.prototype';
      if (c.kind === 'Promise') return 'builtin:Promise.prototype';
      if (c.kind === 'Error') return 'builtin:Error.prototype';
    }
    return 'builtin:Object.prototype';
  };
  const dynAccMetaKey = kind === 'set' ? 'dynamicSetter' : 'dynamicGetter';
  while (work.length > 0) {
    const curId = work.pop();
    if (!curId || seen.has(curId)) continue;
    seen.add(curId);
    const cell = curId === rootId ? ownCell : readCellForNs(curId);
    const propAbsentOwn = !!(cell && namespace !== 'symbol' && cell.absentOwn && cell.absentOwn.has(prop));
    if (cell && !propAbsentOwn) {
      if (D.cellMapGet(cell, dataMap, prop) !== undefined) {
        const isMaybeAbsent = !!(namespace !== 'symbol' && cell.maybeAbsentFields && cell.maybeAbsentFields.has(prop));
        if (!isMaybeAbsent) {
          anyMissBranch = true;
          continue;
        }
        anyMissBranch = true;
      }
      const accVal = D.cellMapGet(cell, accMap, prop);
      if (accVal !== undefined) {
        const cls = closuresOf(accVal);
        for (let ci = 0; ci < cls.length; ci++) {
          const key = cls[ci].functionId || cls[ci];
          if (!seenFnIds.has(key)) { seenFnIds.add(key); foundClosures.push(cls[ci]); }
        }
        if (cls.length > 0) exactHit = true;
        continue;
      }
      if (namespace !== 'symbol') {
        const dynAcc = D.cellMeta(cell, dynAccMetaKey);
        if (dynAcc !== undefined) {
          const cwKey = D.cellMeta(cell, 'computedWriteKey');
          const cwVars = cwKey ? D.disjunctVariants(cwKey) : [];
          const excluded = cwVars.length > 0 && cwVars.every(kv =>
            kv && kv.sanitizedFor && kv.sanitizedFor.has('!' + prop)
          );
          if (!excluded) {
            const cls = closuresOf(dynAcc);
            for (let ci = 0; ci < cls.length; ci++) {
              const key = cls[ci].functionId || cls[ci];
              if (!seenFnIds.has(key)) { seenFnIds.add(key); foundClosures.push(cls[ci]); }
            }
            if (cls.length > 0) anyMissBranch = true;
          }
        }
      }
    }
    if (typeof curId === 'string' && curId.endsWith(CLASS_PROTO_SUFFIX)) {
      const clsCell = D.overlayGet(state.heap, curId.slice(0, -CLASS_PROTO_SUFFIX.length));
      if (clsCell && clsCell.kind === 'Class') {
        if (D.cellMapGet(clsCell, bodyDataMap, prop) !== undefined) {
          anyMissBranch = true;
          continue;
        }
        const bAcc = D.cellMapGet(clsCell, bodyAccMap, prop);
        if (bAcc !== undefined) {
          const cls = closuresOf(bAcc);
          for (let ci = 0; ci < cls.length; ci++) {
            const key = cls[ci].functionId || cls[ci];
            if (!seenFnIds.has(key)) { seenFnIds.add(key); foundClosures.push(cls[ci]); }
          }
          if (cls.length > 0) exactHit = true;
          continue;
        }
        const nextProtos = cell ? D.cellProtoIds(cell) : [];
        if (nextProtos.length > 0) {
          for (let pi = 0; pi < nextProtos.length; pi++) {
            if (!seen.has(nextProtos[pi])) work.push(nextProtos[pi]);
          }
        } else {
          const pp = classProtoParentId(state, curId);
          if (typeof pp === 'string') {
            if (!seen.has(pp)) work.push(pp);
          } else if (pp !== null && !(cell && cell.nullProto) && !seen.has('builtin:Object.prototype')) {
            work.push('builtin:Object.prototype');
          }
        }
        continue;
      }
    }
    if (!cell) {
      const imp = implicitBuiltinProtoOf(curId, null);
      if (imp && !seen.has(imp)) work.push(imp);
      continue;
    }
    const nextProtos = D.cellProtoIds(cell);
    if (nextProtos.length > 0) {
      for (let pi = 0; pi < nextProtos.length; pi++) {
        if (!seen.has(nextProtos[pi])) work.push(nextProtos[pi]);
      }
      if (cell.protoUnknown && !seen.has('builtin:Object.prototype')) {
        work.push('builtin:Object.prototype');
      }
    } else if (!cell.nullProto || cell.protoUnknown) {
      const imp = implicitBuiltinProtoOf(curId, cell);
      if (imp && !seen.has(imp)) work.push(imp);
    }
  }
  if (foundClosures.length > 0) {
    if (!exactHit || anyMissBranch) foundClosures.mayMiss = true;
    return foundClosures;
  }
  const ownAbsent = !!(ownCell && namespace !== 'symbol' && ownCell.absentOwn && ownCell.absentOwn.has(prop));
  if (!ownCell || (!ownAbsent && D.cellMapGet(ownCell, dataMap, prop) !== undefined &&
      !(namespace !== 'symbol' && ownCell.maybeAbsentFields && ownCell.maybeAbsentFields.has(prop)))) {
    return [];
  }
  // Instance of a user class: its classes' prototype objects.
  const protoCells = classPrototypeCells(state, ownCell);
  for (let i = 0; i < protoCells.length; i++) {
    const pc = protoCells[i];
    if (D.cellMapGet(pc, dataMap, prop) !== undefined) return [];
    const accVal = D.cellMapGet(pc, accMap, prop);
    if (accVal !== undefined) return closuresOf(accVal);
  }
  return [];
}

// The call-site record for a call the source does not spell out (an
// accessor, a coercion method, an iterator step): it happens AT the
// instruction currently being applied, so it shares that
// instruction's identity and its view of the live captured slots.
function implicitCallInstr(ctx, tag) {
  const cur = ctx.step.currentInstr || null;
  return {
    _id: (cur && cur._id != null ? cur._id : 'x') + ':' + tag,
    calleeName: null,
    methodName: null,
    args: [],
    spreadAt: null,
    liveBindings: (cur && cur.liveBindings) || null,
  };
}

// iteratedElementType — the type a typed iterable yields when
// indexed or iterated, declared as `iteratesType` on the
// TypeDB's type descriptor (NodeList → HTMLElement,
// HTMLCollection → HTMLElement, FileList → File). Returns null
// for anything that doesn't declare one, which leaves the read
// untyped exactly as before.
function iteratedElementType(ctx, typeName) {
  const desc = dbType(ctx.typeDB, typeName);
  return (desc && desc.iteratesType) || null;
}

function iteratedElementTypeForValue(ctx, v) {
  if (!v) return null;
  if (v.innerType && dbType(ctx.typeDB, v.innerType)) return v.innerType;
  return v.typeName ? iteratedElementType(ctx, v.typeName) : null;
}

// --- Generator, capture, and allocation-site helpers --------------------

// What a generator's body throws reaches whoever consumes it.
function raiseGeneratorThrow(state, cell) {
  const t = D.cellMeta(cell, 'genThrown');
  if (!t || t.kind === D.V.BOTTOM) return state;
  return D.addPendingThrown(state, t);
}

function getCapturedSlotKeySet(ctx) {
  if (!ctx || !ctx.module) return null;
  if (ctx.module._capturedSlotKeys) return ctx.module._capturedSlotKeys;
  const set = new Set();
  const fns = ctx.module.functions || [];
  for (let i = 0; i < fns.length; i++) {
    const f = fns[i];
    if (!f || !Array.isArray(f.captures)) continue;
    for (let j = 0; j < f.captures.length; j++) {
      const c = f.captures[j];
      if (c && c.slotKey) set.add(c.slotKey);
    }
  }
  ctx.module._capturedSlotKeys = set;
  return set;
}

function frameOwnerTag(top) {
  if (!top || top.widenedRec || !top.usesThis ||
      !top.thisVal || top.thisVal.kind !== D.V.OBJECT ||
      typeof top.thisVal.objId !== 'string' ||
      (!top.thisVal.objId.startsWith('O:n:') && !top.thisVal.objId.startsWith('O:a:'))) {
    return null;
  }
  const tid = top.thisVal.objId;
  const tIdx = tid.indexOf('@t:');
  if (tIdx !== -1) {
    let end = tid.indexOf('@', tIdx + 3);
    const til = tid.indexOf('~', tIdx + 3);
    if (til !== -1 && (end === -1 || til < end)) end = til;
    return end === -1 ? tid.slice(tIdx + 3) : tid.slice(tIdx + 3, end);
  }
  const m = /^O:[na]:(i\d+|u\d+)(#[^@~]+)?(@c\d+)?(?:@r\d+)?(@p\d+)?/.exec(tid);
  if (!m) return null;
  return m[1] + (m[2] || '') +
    (m[3] ? '_' + m[3].slice(1) : '') +
    (m[4] ? '_' + m[4].slice(1) : '');
}

function frameEnvTag(top) {
  if (!top || !Array.isArray(top.capVals)) return null;
  for (let ci = 0; ci < top.capVals.length; ci++) {
    const cv = top.capVals[ci];
    if (!cv || cv.kind === D.V.BOTTOM) continue;
    const cVars = D.disjunctVariants(cv);
    let firstTag = null;
    let allMatched = cVars.length > 0;
    let commonSite = null;
    let commonP = null;
    let allSameSite = true;
    let allSameP = true;
    let distinctTags = null;
    for (let vi = 0; vi < cVars.length; vi++) {
      const v = cVars[vi];
      if (!v || v.kind !== D.V.OBJECT || typeof v.objId !== 'string' || !v.objId.startsWith('O:cc:')) {
        allMatched = false;
        break;
      }
      const m = /^O:cc:(i\d+|u\d+)(#[^@~]+)?(@c\d+)?(?:@r\d+)?(@p\d+)?/.exec(v.objId);
      if (!m || (!m[3] && !m[4])) {
        allMatched = false;
        break;
      }
      const sitePart = m[1];
      const pPart = m[4] ? m[4].slice(1) : '';
      const tagPart = sitePart +
        (m[3] ? '_' + m[3].slice(1) : '') +
        (pPart ? '_' + pPart : '');
      if (firstTag === null) {
        firstTag = tagPart;
        commonSite = sitePart;
        commonP = pPart;
      } else {
        if (sitePart !== commonSite) allSameSite = false;
        if (pPart !== commonP) allSameP = false;
        if (tagPart !== firstTag) {
          if (!distinctTags) distinctTags = new Set([firstTag]);
          distinctTags.add(tagPart);
        }
      }
    }
    if (allMatched && firstTag) {
      if (!distinctTags) return firstTag;
      if (distinctTags.size <= 2) return Array.from(distinctTags).sort().join('+');
      if (allSameSite && allSameP && commonP) return commonSite + '_' + commonP;
      return Array.from(distinctTags).sort()[0];
    }
  }
  return null;
}

function extractObjIdTag(oid, marker) {
  if (typeof oid !== 'string') return null;
  const clean = oid.endsWith('#r') ? oid.slice(0, -2) : oid;
  const idx = clean.indexOf(marker);
  if (idx === -1) return null;
  const start = idx + marker.length;
  let end = clean.indexOf('@', start);
  const til = clean.indexOf('~', start);
  if (til !== -1 && (end === -1 || til < end)) end = til;
  return end === -1 ? clean.slice(start) : clean.slice(start, end);
}

// Returns false when `objId` carries a call-site (`@c`), 1-object-sensitivity
// (`@t:`), or 1-closure-env-sensitivity (`@e:`) tag that proves `frame` is a
// disjoint activation and cannot allocate `objId` directly.
function frameMatchesAllocObjId(frame, objId) {
  if (!frame || typeof objId !== 'string') return true;
  const bidCs = extractObjIdTag(objId, '@c');
  if (bidCs !== null) {
    const fCs = (frame.callSiteId != null && !String(frame.callSiteId).startsWith('cb:'))
      ? String(frame.callSiteId)
      : null;
    if (fCs !== bidCs) return false;
  }
  const bidOwner = extractObjIdTag(objId, '@t:');
  if (bidOwner !== null && frameOwnerTag(frame) !== bidOwner) return false;
  const bidEnv = extractObjIdTag(objId, '@e:');
  if (bidEnv !== null && frameEnvTag(frame) !== bidEnv) return false;
  return true;
}

function siteContextSuffix(state, includeRoot, ctx) {
  let cs = '';
  if (!state || !state.callStack || state.callStack.length === 0) return cs;
  const top = state.callStack[state.callStack.length - 1];
  const topCs = (top && top.callSiteId != null && !String(top.callSiteId).startsWith('cb:'))
    ? top.callSiteId : null;
  if (topCs != null) cs = '@c' + topCs;
  if (!includeRoot) return cs;
  if (ctx && ctx.frame) ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | 3;
  let inCallback = false;
  let rootCs = null;
  for (let i = 0; i < state.callStack.length; i++) {
    const f = state.callStack[i];
    if (!f || f.callSiteId == null) continue;
    if (String(f.callSiteId).startsWith('cb:')) {
      inCallback = true;
      break;
    }
    if (rootCs == null && !f.isRecursive) rootCs = f.callSiteId;
  }
  if (!inCallback && rootCs != null && rootCs !== topCs) {
    cs += '@r' + rootCs;
  }
  if (!(top && top.isRecursive) && state.callStack.length >= 2) {
    const parent = state.callStack[state.callStack.length - 2];
    const parentHasEligibleCs = !!(parent && !parent.isRecursive &&
      parent.callSiteId != null && !String(parent.callSiteId).startsWith('cb:') &&
      parent.callSiteId !== topCs && (inCallback || parent.callSiteId !== rootCs) &&
      !(parent.recFixpoint && (parent.recFixpoint.pass > 1 || parent.recFixpoint.cutoffHit)));
    if (parentHasEligibleCs && parent.hasOpaqueArg && ctx && ctx.frame) {
      ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | 16;
    }
    const parentInRecFp = !!(parent && (parent.isRecursive ||
      (parent.hasOpaqueArg && parent.inLoop) ||
      (parent.recFixpoint && (parent.recFixpoint.pass > 1 || parent.recFixpoint.cutoffHit))));
    const parentCs = (parent && !parentInRecFp &&
      parent.callSiteId != null && !String(parent.callSiteId).startsWith('cb:'))
      ? parent.callSiteId : null;
    if (parentCs != null && parentCs !== topCs && (inCallback || parentCs !== rootCs)) {
      cs += '@p' + parentCs;
    }
  }
  // Bounded 1-Object-Sensitivity: inside a non-recursive constructor or method
  // that reads `this` on a single `new`- or factory-allocated receiver
  // (`O:n:...` or `O:a:...`), propagate at most ONE receiver-origin tag
  // (`@t:<site>`) to nested internal allocations (`this.__data__ = new Inner()`,
  // `this.__data__ = []`, `u.push([e, t])`) so distinct instances (`new Stack()`
  // or `T.Callbacks()` at S1 vs S2) never alias backing cells while keeping the
  // abstract heap strictly finite (at most one `@t:` tag, no `@r` root tag).
  const ownerTag = frameOwnerTag(top);
  if (ownerTag) cs += '@t:' + ownerTag;
  // Exact concrete recursion-depth sensitivity: when a function recurses
  // with strictly concrete arguments (`!hasOpaqueArg`) outside any active
  // recursion fixpoint (`pass === 1 && !cutoffHit`), distinct active depths
  // allocate disjoint local arrays/instances so recursive tree builders
  // never alias parent and child cells. Opaque or fixpoint recursions omit
  // `@d` so all depths share a finite cell and converge in few passes.
  if (!inCallback && top && top.funcId && !top.hasOpaqueArg) {
    let blocked = !!(top.recFixpoint && (top.recFixpoint.pass > 1 || top.recFixpoint.cutoffHit));
    if (!blocked) {
      if (ctx && ctx.frame) {
        if (!ctx.frame.siteAllocDepthFns) ctx.frame.siteAllocDepthFns = new Set();
        ctx.frame.siteAllocDepthFns.add(top.funcId);
      }
      if (state.callStack.length >= 2) {
        let sameFnDepth = 0;
        for (let i = state.callStack.length - 2; i >= 0; i--) {
          const f = state.callStack[i];
          if (f && f.funcId === top.funcId) {
            if (f.hasOpaqueArg || (f.recFixpoint && (f.recFixpoint.pass > 1 || f.recFixpoint.cutoffHit))) {
              blocked = true;
              break;
            }
            sameFnDepth++;
          }
        }
        if (sameFnDepth > 0 && !blocked) cs += '@d' + sameFnDepth;
      }
    }
  }
  return cs;
}

// Compute the exact subset of the caller's `state.callStack` that `siteObjId` /
// `currentEnvCellId` inside `calleeFn` (or any transitive callee) actually
// observed once `calleeFrame` is pushed:
//   - bit 1 (DIRECT_ROOT): `calleeFn` itself directly allocated with
//     `includeRoot=true`, so it can observe `parentCs` (the caller's top frame).
//     Sub-callees observe `calleeFn`'s own call site (already in `siteCacheKey`),
//     never `callerTop.callSiteId`.
//   - bit 2 (ANY_ROOT): `calleeFn` or a transitive callee allocated with
//     `includeRoot=true`, so it can observe `inCallback`, `rootCs`, and `isRec`.
//   - bit 4 (ALLOW_DEEP): an allocation took an `allowDeep`-dependent peer-slot
//     or in-loop skip branch not solely determined by `stackAllocChecks`/`recvAllocChecks`.
//   - `depthFns`: functions that evaluated concrete `@d` depth sensitivity.
function calleeSiteContextKey(state, calleeFnId, depthFns, flags) {
  if (!state || !state.callStack || state.callStack.length === 0) return '';
  const fMask = flags === undefined ? 7 : flags;
  const needParent = !!(fMask & 1);
  const needRoot = !!(fMask & 2);
  const needAllowDeep = !!(fMask & 4);
  const needDepth = !!(depthFns && depthFns.size > 0);
  if (!needParent && !needRoot && !needAllowDeep && !needDepth) return '';
  const cs = state.callStack;
  const len = cs.length;
  let inCallback = false;
  let rootCs = null;
  let allowDeep = true;
  let isRec = false;
  let recDepthMap = null;
  for (let i = 0; i < len; i++) {
    const f = cs[i];
    if (!f) continue;
    if (needAllowDeep && allowDeep && ((f.hasOpaqueArg && (f.isRecursive || f.inLoop)) ||
        (f.recFixpoint && (f.recFixpoint.pass > 1 || f.recFixpoint.cutoffHit)))) {
      allowDeep = false;
    }
    if (!inCallback && f.callSiteId != null) {
      if (String(f.callSiteId).startsWith('cb:')) {
        inCallback = true;
      } else if (needRoot && rootCs === null && !f.isRecursive) {
        rootCs = f.callSiteId;
      }
    }
    if (f.funcId) {
      if ((needRoot || needParent) && f.funcId === calleeFnId) isRec = true;
      if (!inCallback && needDepth && depthFns.has(f.funcId)) {
        if (!recDepthMap) recDepthMap = new Map();
        const cur = recDepthMap.get(f.funcId);
        if (f.hasOpaqueArg || (f.recFixpoint && (f.recFixpoint.pass > 1 || f.recFixpoint.cutoffHit))) {
          recDepthMap.set(f.funcId, -1);
        } else if (cur !== -1) {
          recDepthMap.set(f.funcId, (cur || 0) + 1);
        }
      }
    }
  }
  let parentCs = null;
  if (needParent && !isRec) {
    const callerTop = cs[len - 1];
    const callerInRecFp = !!(callerTop && (callerTop.isRecursive ||
      (callerTop.hasOpaqueArg && callerTop.inLoop) ||
      (callerTop.recFixpoint && (callerTop.recFixpoint.pass > 1 || callerTop.recFixpoint.cutoffHit))));
    if (callerTop && !callerInRecFp &&
        callerTop.callSiteId != null && !String(callerTop.callSiteId).startsWith('cb:')) {
      parentCs = callerTop.callSiteId;
    }
  }
  if (inCallback) {
    return ((needRoot || needParent || needDepth) ? 'cb' : '') +
      (parentCs !== null ? ('|p' + parentCs) : '') +
      (needAllowDeep ? (allowDeep ? '|1' : '|0') : '') +
      (isRec ? '|R' : '');
  }
  let key = (rootCs !== null ? ('r' + rootCs) : '') +
    (parentCs !== null && parentCs !== rootCs ? ('|p' + parentCs) : '') +
    (needAllowDeep ? (allowDeep ? '|1' : '|0') : '') +
    (isRec ? '|R' : '');
  if (recDepthMap && recDepthMap.size > 0) {
    const keys = Array.from(recDepthMap.keys()).sort();
    for (let i = 0; i < keys.length; i++) {
      key += '|' + keys[i] + ':' + recDepthMap.get(keys[i]);
    }
  }
  return key;
}

function currentEnvCellId(state, fnId, ctx) {
  if (ctx && ctx.epochs) {
    ctx.epochs.siteAlloc = (ctx.epochs.siteAlloc || 0) + 1;
    ctx.epochs.forInKeyUsed = (ctx.epochs.forInKeyUsed || 0) + 1;
  }
  let keySuffix = '';
  if (state && state.callStack && state.callStack.length > 0) {
    const top = state.callStack[state.callStack.length - 1];
    if (top && typeof top.forInKey === 'string') keySuffix = '#k:' + top.forInKey;
    else if (top && typeof top.finiteTableKey === 'string') keySuffix = '#t:' + top.finiteTableKey;
  }
  return 'env:' + fnId + keySuffix + siteContextSuffix(state, true, ctx);
}

// --- Site-keyed object id allocator (1-CFA) -----------------------------
//
// Per ABSTRACT-DOMAIN.md, ObjIds are stable per allocation site +
// immediate call site (1-CFA) rather than monotonically incremented per
// execution or unboundedly suffixed with the full call stack. Repeated
// iterations of a loop or whole-program callback fixpoint reuse the same
// ObjId (finite heap height), distinct direct call sites to a factory
// function (`makeObj()` at line 10 vs line 20) still get distinct ObjIds,
// and calling a shared UI/helper function (`renderTaint()`) from 40
// different event handlers does not mint 40 redundant copies of every
// internal allocation and registered callback.
function frameHasObjId(frame, id) {
  if (!frame) return false;
  if (frame.argObjIds && frame.argObjIds.has(id)) return true;
  const tv = frame.thisVal;
  if (tv) {
    if (tv.kind === D.V.OBJECT && tv.objId === id) return true;
    if (tv.kind === D.V.DISJUNCT) {
      for (let i = 0; i < tv.variants.length; i++) {
        if (tv.variants[i] && tv.variants[i].kind === D.V.OBJECT && tv.variants[i].objId === id) return true;
      }
    }
  }
  return false;
}

function callStackInOpaqueLoop(callStack, inLoopBlock) {
  if (!Array.isArray(callStack) || callStack.length === 0) return false;
  const topIdx = callStack.length - 1;
  for (let i = topIdx; i >= 0; i--) {
    const fr = callStack[i];
    if (!fr) continue;
    if (fr.hasOpaqueArg && (fr.isRecursive || fr.inLoop || (i === topIdx && inLoopBlock))) return true;
  }
  return false;
}

function callStackAllowsDeepPeerSlots(callStack, inLoopBlock) {
  if (!Array.isArray(callStack) || callStack.length === 0) return false;
  const topIdx = callStack.length - 1;
  for (let i = topIdx; i >= 0; i--) {
    const fr = callStack[i];
    if (!fr) continue;
    if (fr.hasOpaqueArg && (fr.isRecursive || fr.inLoop || (i === topIdx && inLoopBlock))) return false;
    if (fr.recFixpoint && (fr.recFixpoint.pass > 1 || fr.recFixpoint.cutoffHit)) return false;
  }
  return true;
}

const _stackDirectObjIdsCache = new WeakMap();
const _stackDeepObjIdsCache = new WeakMap();

function getStackDirectObjIds(callStack) {
  let set = _stackDirectObjIdsCache.get(callStack);
  if (set !== undefined) return set;
  set = new Set();
  const addVal = (v) => {
    if (!v || typeof v !== 'object') return;
    if (v.kind === D.V.OBJECT && v.objId) {
      set.add(v.objId);
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let vi = 0; vi < v.variants.length; vi++) {
        addVal(v.variants[vi]);
      }
    }
  };
  for (let i = callStack.length - 1; i >= 0; i--) {
    const fr = callStack[i];
    if (!fr) continue;
    if (fr.thisVal) addVal(fr.thisVal);
    if (fr.argObjIds && fr.argObjIds.size > 0) {
      for (const aid of fr.argObjIds) {
        if (aid) set.add(aid);
      }
    }
  }
  if (Object.isFrozen(callStack)) _stackDirectObjIdsCache.set(callStack, set);
  return set;
}

const _fieldsDirectObjIdsCache = new WeakMap();

function getFieldsDirectObjIds(fields) {
  if (!fields) return null;
  const cached = _fieldsDirectObjIdsCache.get(fields);
  if (cached !== undefined) return cached;
  let out = null;
  let seen = null;
  const pushId = (oid) => {
    if (!oid) return;
    if (!out) { out = [oid]; return; }
    if (out.length === 1) {
      if (out[0] === oid) return;
      out.push(oid);
      return;
    }
    if (!seen) {
      if (out.indexOf(oid) !== -1) return;
      if (out.length >= 8) { seen = new Set(out); seen.add(oid); }
      out.push(oid);
      return;
    }
    if (!seen.has(oid)) { seen.add(oid); out.push(oid); }
  };
  let stk = null;
  for (const fk in fields) {
    const v = fields[fk];
    if (!v || typeof v !== 'object') continue;
    if (v.kind === D.V.OBJECT && v.objId) {
      pushId(v.objId);
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      if (!stk) stk = [];
      for (let i = v.variants.length - 1; i >= 0; i--) stk.push(v.variants[i]);
      while (stk.length > 0) {
        const cur = stk.pop();
        if (!cur || typeof cur !== 'object') continue;
        if (cur.kind === D.V.OBJECT && cur.objId) pushId(cur.objId);
        else if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
          for (let j = cur.variants.length - 1; j >= 0; j--) stk.push(cur.variants[j]);
        }
      }
    }
  }
  const res = out ? Object.freeze(out) : null;
  if (Object.isFrozen(fields)) _fieldsDirectObjIdsCache.set(fields, res);
  return res;
}

function stackHasObjId(callStack, id, heap) {
  if (!Array.isArray(callStack) || callStack.length === 0) return false;
  const direct = getStackDirectObjIds(callStack);
  if (direct.has(id)) return true;
  if (heap && direct.size > 0 && callStackAllowsDeepPeerSlots(callStack) && D.overlayGetRaw(heap, id) !== undefined) {
    const useTrieKey = !!(heap._trie && !heap._mutable && (!heap.own || heap.own.size === 0));
    const cacheRoot = useTrieKey ? heap._trie : heap;
    const trie = heap._trie;
    const ver = useTrieKey ? 0 : (heap._ver || 0);
    const ownSize = useTrieKey ? 0 : (heap.own ? heap.own.size : 0);
    let entry = Object.isFrozen(callStack) ? _stackDeepObjIdsCache.get(callStack) : null;
    if (!entry || entry.cacheRoot !== cacheRoot || entry.trie !== trie ||
        entry.ver !== ver || entry.ownSize !== ownSize) {
      const seen = new Set(direct);
      const queue = Array.from(direct);
      let head = 0;
      let levelEnd = queue.length;
      let depth = 0;
      while (head < queue.length && depth < 2) {
        const cid = queue[head++];
        const cell = D.overlayGetRaw(heap, cid);
        if (cell && cell.fields) {
          const fIds = getFieldsDirectObjIds(cell.fields);
          if (fIds) {
            for (let fi = 0; fi < fIds.length; fi++) {
              const oid = fIds[fi];
              if (!seen.has(oid)) {
                seen.add(oid);
                queue.push(oid);
              }
            }
          }
        }
        if (head === levelEnd) {
          depth++;
          levelEnd = queue.length;
        }
      }
      entry = { cacheRoot, trie, ver, ownSize, seen };
      if (Object.isFrozen(callStack)) _stackDeepObjIdsCache.set(callStack, entry);
    }
    return entry.seen.has(id);
  }
  return false;
}

function receiverReachableHasObjIdInHeap(heap, thisValOrIds, targetId) {
  if (!heap || !thisValOrIds || !targetId) return false;
  const queue = [];
  const seen = new Set();
  const pushId = (oid) => {
    if (!oid) return false;
    if (oid === targetId) return true;
    if (!seen.has(oid) && seen.size < 24) {
      seen.add(oid);
      queue.push(oid);
    }
    return false;
  };
  const pushVal = (v) => {
    if (!v || typeof v !== 'object') return false;
    if (v.kind === D.V.OBJECT && v.objId) return pushId(v.objId);
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) {
        if (pushVal(v.variants[i])) return true;
      }
    }
    return false;
  };
  if (Array.isArray(thisValOrIds)) {
    for (let i = 0; i < thisValOrIds.length; i++) {
      if (pushId(thisValOrIds[i])) return true;
    }
  } else if (pushVal(thisValOrIds)) {
    return true;
  }
  if (D.overlayGetRaw(heap, targetId) === undefined) return false;
  let head = 0;
  let depthLimit = queue.length;
  let depth = 0;
  while (head < queue.length && depth < 3) {
    const cid = queue[head++];
    const cell = D.overlayGetRaw(heap, cid);
    if (!cell || D.cellMeta(cell, 'widened')) {
      if (head === depthLimit) {
        depth++;
        depthLimit = queue.length;
      }
      continue;
    }
    if (cell.fields) {
      const fIds = getFieldsDirectObjIds(cell.fields);
      if (fIds) {
        for (let fi = 0; fi < fIds.length; fi++) {
          if (pushId(fIds[fi])) return true;
        }
      }
    }
    if (cell.meta) {
      if (cell.meta.any && pushVal(cell.meta.any)) return true;
      if (cell.meta.computedWrite && pushVal(cell.meta.computedWrite)) return true;
    }
    if (cell.symbols) {
      for (const sk in cell.symbols) {
        if (pushVal(cell.symbols[sk])) return true;
      }
    }
    if (head === depthLimit) {
      depth++;
      depthLimit = queue.length;
    }
  }
  return false;
}

function receiverReachableHasObjId(state, thisVal, targetId) {
  if (!state || !state.heap || !thisVal || !targetId) return false;
  return receiverReachableHasObjIdInHeap(state.heap, thisVal, targetId);
}

function recvAllocMask(heap, thisObjIds, baseId) {
  if (!heap || !thisObjIds || thisObjIds.length === 0 || !baseId) return 0;
  let mask = 0;
  if (receiverReachableHasObjIdInHeap(heap, thisObjIds, baseId)) mask |= 1;
  if (receiverReachableHasObjIdInHeap(heap, thisObjIds, baseId + '~1')) mask |= 2;
  if (receiverReachableHasObjIdInHeap(heap, thisObjIds, baseId + '~2')) mask |= 4;
  if (receiverReachableHasObjIdInHeap(heap, thisObjIds, baseId + '~3')) mask |= 8;
  return mask;
}

function recordRecvAllocCheck(ctx, baseId, thisValOrIds) {
  if (!ctx || !ctx.frame || !baseId || !thisValOrIds) return;
  let tids = null;
  if (Array.isArray(thisValOrIds)) {
    tids = thisValOrIds;
  } else if (thisValOrIds.kind === D.V.OBJECT && thisValOrIds.objId) {
    tids = [thisValOrIds.objId];
  } else if (thisValOrIds.kind === D.V.DISJUNCT && Array.isArray(thisValOrIds.variants)) {
    for (let i = 0; i < thisValOrIds.variants.length; i++) {
      const v = thisValOrIds.variants[i];
      if (v && v.kind === D.V.OBJECT && v.objId) {
        if (!tids) tids = [];
        tids.push(v.objId);
      }
    }
  }
  if (!tids || tids.length === 0) return;
  if (!ctx.frame.recvAllocObjIds) ctx.frame.recvAllocObjIds = new Map();
  let s = ctx.frame.recvAllocObjIds.get(baseId);
  if (!s) { s = new Set(); ctx.frame.recvAllocObjIds.set(baseId, s); }
  for (let i = 0; i < tids.length; i++) s.add(tids[i]);
}

// Bounded 1-Arg-Kind Type Sensitivity (Smaragdakis et al., POPL 2011):
// when a non-top-level function allocates an object/array literal (`effTag === 'a'`)
// on a path where its first parameter is provably all-`Array` or all-plain-`Object`
// (either by caller type or after an `Array.isArray` branch refinement), tag the
// cell ID with `#ak:A` or `#ak:O` (strictly finite cardinality <= 2) so polymorphic
// wrapper factories never merge Array and plain-Object backing state cells.
function param0KindSuffix(ctx, state) {
  if (!ctx || !ctx.module || !state || !state.callStack || state.callStack.length === 0) return '';
  const top = state.callStack[state.callStack.length - 1];
  if (!top || !top.funcId || top.funcId === 'F1') return '';
  const fn = getFunctionById(ctx.module, top.funcId);
  if (!fn || !fn.params || fn.params.length === 0) return '';
  const p0Val = D.getReg(state, fn.params[0]);
  if (!p0Val || p0Val.kind === D.V.BOTTOM || p0Val.kind === D.V.TOP) return '';
  const vars = D.disjunctVariants(p0Val);
  if (vars.length === 0) return '';
  let allArr = true;
  let allObj = true;
  let hasNonNullish = false;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
    hasNonNullish = true;
    let isArr = false;
    let isObj = false;
    if (v.kind === D.V.OBJECT && v.objId) {
      const c = state.heap ? D.overlayGetRaw(state.heap, v.objId) : null;
      if (c) {
        if (c.kind === 'Array' || (c.kind === 'Proxy' && v.typeName === 'Array')) isArr = true;
        else if (c.kind === 'Object' || c.kind === 'object' || (c.kind === 'Proxy' && v.typeName === 'Object')) isObj = true;
      } else if (v.typeName === 'Array') {
        isArr = true;
      } else if (v.typeName === 'Object' || v.typeName === 'object') {
        isObj = true;
      }
    } else if (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1)) {
      if (v.typeName === 'Array') isArr = true;
      else if (v.typeName === 'Object' || v.typeName === 'object') isObj = true;
    }
    if (!isArr) allArr = false;
    if (!isObj) allObj = false;
    if (!allArr && !allObj) return '';
  }
  if (!hasNonNullish) return '';
  if (allArr) return '#ak:A';
  if (allObj) return '#ak:O';
  return '';
}

// Bounded 1-Param Static DOM-Identity Sensitivity: when a function allocates an
// object/array (`'a'` or `'oc'`) and all non-nullish variants of its first
// parameter share one static DOM identity (`window`, `document`, `body`, `head`,
// `documentElement`, `getElementById(id)`, `querySelector(sel)`), qualify the
// cell ID by that finite static DOM tag so per-node caches and event tables
// (e.g. `Data.cache(document)` vs `Data.cache(window)` vs `Data.cache(#tip)`)
// stay disjoint instead of merging across unrelated DOM targets.
function param0DomCellSuffix(ctx, state) {
  if (!ctx || !ctx.module || !state || !state.callStack || state.callStack.length === 0) return '';
  const top = state.callStack[state.callStack.length - 1];
  if (!top || !top.funcId || top.funcId === 'F1' || top.isRecursive) return '';
  const fn = getFunctionById(ctx.module, top.funcId);
  if (!fn || !fn.params || fn.params.length === 0) return '';
  const p0Val = D.getReg(state, fn.params[0]);
  if (!p0Val || p0Val.kind === D.V.BOTTOM || p0Val.kind === D.V.TOP) return '';
  const vars = D.disjunctVariants(p0Val);
  if (vars.length === 0) return '';
  let commonDc = null;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
    if (v.kind !== D.V.OPAQUE || typeof v.domCell !== 'string') return '';
    const dc = v.domCell;
    let tag = null;
    if (dc === 'dom:global:window') tag = 'win';
    else if (dc === 'dom:global:document') tag = 'doc';
    else if (dc === 'dom:Document.body') tag = 'body';
    else if (dc === 'dom:Document.head') tag = 'head';
    else if (dc === 'dom:Document.documentElement') tag = 'docEl';
    else if (dc.startsWith('dom:getElementById(') && dc.endsWith(')')) {
      const inner = dc.slice('dom:getElementById('.length, -1);
      if (inner.length > 0 && inner.length <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
        tag = 'id_' + inner.replace(/[@~#:\r\n]/g, '_');
      }
    } else if (dc.startsWith('dom:querySelector(') && dc.endsWith(')')) {
      const inner = dc.slice('dom:querySelector('.length, -1);
      if (inner.length > 0 && inner.length <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
        tag = 'qs_' + inner.replace(/[@~#:\r\n]/g, '_');
      }
    } else if (dc.startsWith('cel:') || dc.startsWith('celchild:')) {
      const m = /i\d+/.exec(dc);
      if (m) tag = 'cel_' + m[0];
    }
    if (!tag) return '';
    if (commonDc === null) commonDc = tag;
    else if (commonDc !== tag) return '';
  }
  return commonDc ? ('#dc:' + commonDc) : '';
}

// Concrete-`SET_INDEX`-Target Key Sensitivity: when an allocation (`[]`, `{}`,
// `Object.create(null)`) is immediately stored into a dynamic table via
// `obj[key] = alloc` in the same basic block with a concrete string key (e.g.
// event-handler buckets `handlers[eventType] = []` or map entries `m[k] = {}`),
// qualify the cell ID by that concrete key so distinct bucket keys do not alias.
function allocSetIndexKeySuffix(ctx, state, instr) {
  if (!ctx || !ctx.module || !ctx.step || !ctx.step.currentFnId ||
      !ctx.frame || !ctx.frame.blockId || !instr || !instr.dest) {
    return '';
  }
  const fn = getFunctionById(ctx.module, ctx.step.currentFnId);
  if (!fn || !fn.cfg || !fn.cfg.blocks) return '';
  const blk = fn.cfg.blocks.get(ctx.frame.blockId);
  if (!blk || !Array.isArray(blk.instructions)) return '';
  const liveInfo = getBlockLiveAfterIndex(fn, ctx.frame.blockId);
  const idx = liveInfo && liveInfo.instrIdx ? liveInfo.instrIdx.get(instr) : undefined;
  if (idx === undefined) return '';
  let aliasReg = instr.dest;
  let next = blk.instructions[idx + 1];
  if (next && next.op === OP.COPY && next.src === aliasReg && next.dest) {
    aliasReg = next.dest;
    next = blk.instructions[idx + 2];
  } else if (next && next.op === OP.CONST) {
    next = blk.instructions[idx + 2];
  }
  if (!next || next.op !== OP.SET_INDEX || next.value !== aliasReg || !next.key) return '';
  const kv = D.getReg(state, next.key);
  if (!kv || kv.kind !== D.V.CONCRETE || typeof kv.value !== 'string') return '';
  if (kv.value.length === 0 || kv.value.length > BOUNDS.MAX_EXACT_LOOP_ITERATIONS) return '';
  return '#sk:' + kv.value.replace(/[@~#:\r\n]/g, '_');
}

// Bounded Closure-Record Allocation Sensitivity: when an Object literal
// (`OP.ALLOC` with `instr.fields` or `instr.entries`) embeds a single concrete
// function closure (e.g. an event descriptor `{ type, selector, handler }`,
// route/middleware record `{ path, fn }`, or plugin/modifier entry `{ name, fn }`),
// qualify the cell ID by that closure's static `functionId` (plus a deterministic
// hash of any short concrete string fields on the literal). Because static
// `functionId`s are finite and loops widen concrete strings after
// `MAX_EXACT_LOOP_ITERATIONS`, distinct handler registrations stay disjoint.
function allocLitDiscriminantSuffix(ctx, state, instr) {
  if (!instr || instr.op !== OP.ALLOC) return '';
  const hasFields = instr.fields instanceof Map && instr.fields.size > 0;
  const hasEntries = Array.isArray(instr.entries) && instr.entries.length > 0;
  if (!hasFields && !hasEntries) return '';
  const top = (state && state.callStack && state.callStack.length > 0)
    ? state.callStack[state.callStack.length - 1]
    : null;
  if (top && top.isRecursive) return '';
  let fnTag = null;
  let strParts = null;
  const visitField = (k, vReg) => {
    if (typeof vReg !== 'string') return;
    const v = D.getReg(state, vReg);
    if (!v || v.kind === D.V.BOTTOM) return;
    if (v.kind === D.V.CLOSURE && v.functionId && fnTag === null) {
      fnTag = v.functionId;
    } else if (v.kind === D.V.CONCRETE && typeof v.value === 'string' &&
        v.value.length > 0 && v.value.length <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
      if (!strParts) strParts = [];
      strParts.push(k + '=' + v.value);
    }
  };
  if (hasFields) {
    for (const [k, vReg] of instr.fields) visitField(k, vReg);
  }
  if (hasEntries) {
    for (let i = 0; i < instr.entries.length; i++) {
      const en = instr.entries[i];
      if (en && en.kind === 'prop' && !en.accessorKind && typeof en.key === 'string') {
        visitField(en.key, en.valReg);
      }
    }
  }
  if (!fnTag) return '';
  if (!strParts || strParts.length === 0) return '#fn:' + fnTag;
  const joined = strParts.join('\x00');
  let h = 2166136261;
  for (let i = 0; i < joined.length; i++) {
    h ^= joined.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return '#fn:' + fnTag + '_' + h.toString(36);
}

function siteObjId(ctx, state, instr, tag) {
  if (ctx && ctx.epochs) ctx.epochs.siteAlloc = (ctx.epochs.siteAlloc || 0) + 1;
  const site = (instr && instr._id != null)
    ? ('i' + instr._id)
    : ('u' + (++ctx.nextObjId));
  const effTag = tag || 'a';
  // Bounded 1-Closure-Env Sensitivity: inside a closure that captures a
  // context-qualified mutable closure cell (`O:cc:...@c...@p...`), the
  // capture-cell owner tag (`@e:<site>_<c>_<p>`) already uniquely identifies
  // the closure instance across shared dispatch sites. Omit redundant outer
  // `@r`/`@p`/`@t:`, inherited caller `forInKey`, and `#ak:[AO]` suffixes so
  // one closure instance does not split into Cartesian duplicate ObjIds.
  const topStack = (state && state.callStack && state.callStack.length > 0)
    ? state.callStack[state.callStack.length - 1]
    : null;
  const envTag = (effTag !== 'cc' && topStack) ? frameEnvTag(topStack) : null;
  const includeRoot = (effTag !== 'fn' && effTag !== 'args' && !envTag);
  let keySuffix = '';
  if (effTag === 'a' || effTag === 'oc' || effTag === 'na' || effTag === 'n' || effTag === 'spl' ||
      effTag === 'rm' || effTag === 'rmo' || effTag === 'as' || effTag.startsWith('as_')) {
    let fk = (ctx && ctx.frame && typeof ctx.frame.activeForInKey === 'string') ? ctx.frame.activeForInKey : null;
    if (fk === null && topStack) {
      if (ctx && ctx.epochs) ctx.epochs.forInKeyUsed = (ctx.epochs.forInKeyUsed || 0) + 1;
      if (typeof topStack.forInKey === 'string' && (!envTag || topStack.forInKey.startsWith('ai:'))) {
        fk = topStack.forInKey;
      }
    }
    if (fk !== null) {
      keySuffix = '#k:' + fk.replace(/[@~\r\n]/g, '_');
    } else if (!envTag && topStack && typeof topStack.finiteTableKey === 'string') {
      keySuffix = '#t:' + topStack.finiteTableKey;
    }
    if (!envTag && (effTag === 'a' || effTag === 'oc')) {
      const ak = param0KindSuffix(ctx, state);
      if (ak) keySuffix += ak;
    }
    if (effTag === 'a' || effTag === 'oc') {
      const dc = param0DomCellSuffix(ctx, state);
      if (dc) keySuffix += dc;
      const sk = allocSetIndexKeySuffix(ctx, state, instr);
      if (sk) keySuffix += sk;
      if (effTag === 'a') {
        const ld = allocLitDiscriminantSuffix(ctx, state, instr);
        if (ld) keySuffix += ld;
      }
    }
  }
  let id = 'O:' + effTag + ':' + site + keySuffix + siteContextSuffix(state, includeRoot, ctx);
  if (envTag && id.indexOf('@e:') === -1) {
    id += '@e:' + envTag;
    if (ctx && ctx.walk && ctx.walk.closureEnvAllocLog) {
      ctx.walk.closureEnvAllocLog.push(id);
    }
  }
  // ECMA-262 §10.1.12 / §10.4.2.2: a freshly allocated JS object/array/instance
  // can never alias an existing object already live in any active call frame on
  // `state.callStack` (its incoming args/`this`/closure captures) or stored
  // inside `this`'s backing storage. When 1-CFA reuse collides `id` with a live
  // stack or receiver-owned object, pick a bounded peer slot (`~1`..`~3`) so
  // concurrent allocations stay disjoint while keeping the abstract heap finite.
  const isFreshCopyTag = effTag === 'rm' || effTag === 'rmo' || effTag === 'spl' || effTag === 'as' ||
    effTag.startsWith('as_') || effTag === 'ac' || effTag === 'am' || effTag === 'af' ||
    effTag === 'tr' || effTag === 'aw' || effTag === 'ts' || effTag === 'tsp' || effTag === 'sp';
  let wantBirthHeap = isFreshCopyTag || effTag === 'a' || effTag === 'oc' || effTag === 'na' || effTag === 'n' || id.indexOf('@t:') !== -1;
  if (effTag !== 'fn' && effTag !== 'args' && effTag !== 'cc' &&
      effTag !== 'cel' && effTag !== 'prom' && effTag !== 'thn') {
    const hasStack = !!(state && state.callStack && state.callStack.length > 0);
    const top = hasStack ? state.callStack[state.callStack.length - 1] : null;
    const inLoopSite = !!(ctx && ctx.step && ctx.step.inLoopBlock);
    const allowDeep = hasStack ? callStackAllowsDeepPeerSlots(state.callStack, inLoopSite) : true;
    const hasRecvTarget = !!(top && !top.isRecursive && top.usesThis && top.thisVal);
    const useRecvCheck = !!(allowDeep && hasRecvTarget);
    const checkRecv = !!(
      (isFreshCopyTag && (allowDeep || !inLoopSite) && (!top || !top.isRecursive)) ||
      (useRecvCheck && (effTag === 'a' || effTag === 'oc'))
    );
    if (!allowDeep && hasRecvTarget && (effTag === 'a' || effTag === 'oc' || isFreshCopyTag) && ctx && ctx.frame) {
      ctx.frame.usedRecvAllowDeepFalse = true;
    }
    if (checkRecv) wantBirthHeap = true;
    const baseId = id;
    const excludeReg = (instr && instr.dest) ? instr.dest : null;
    const blockLiveInfo = (isFreshCopyTag && ctx && ctx.module && ctx.step && ctx.step.currentFnId &&
      ctx.frame && ctx.frame.blockId && instr)
      ? getBlockLiveAfterIndex(getFunctionById(ctx.module, ctx.step.currentFnId), ctx.frame.blockId)
      : null;
    const stopInstrIdx = blockLiveInfo ? blockLiveInfo.instrIdx.get(instr) : undefined;
    const isSlotLive = (cand) => (top && frameHasObjId(top, cand)) ||
      (useRecvCheck && receiverReachableHasObjId(state, top.thisVal, cand)) ||
      (isFreshCopyTag && stateRegsMentionObjId(state, cand, excludeReg, blockLiveInfo, stopInstrIdx));
    if (checkRecv && useRecvCheck && ctx) {
      recordRecvAllocCheck(ctx, baseId, top.thisVal);
    }
    let didCollide = false;
    if (checkRecv && isSlotLive(id)) {
      didCollide = true;
      if (useRecvCheck && ctx && ctx.frame) {
        ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | 4;
      }
      let picked = id + '~3';
      for (let slot = 1; slot <= 3; slot++) {
        const cand = id + '~' + slot;
        if (!isSlotLive(cand)) {
          picked = cand;
          break;
        }
      }
      id = picked;
    } else if (hasStack) {
      if (allowDeep || !inLoopSite) {
        const rawHeap = (allowDeep && state.heap) ? D.overlayWithoutReadLog(state.heap) : null;
        const maxSlots = allowDeep ? 3 : 1;
        if (stackHasObjId(state.callStack, baseId, rawHeap)) {
          didCollide = true;
          let picked = baseId + '~' + maxSlots;
          for (let slot = 1; slot <= maxSlots; slot++) {
            const alt = baseId + '~' + slot;
            if (!stackHasObjId(state.callStack, alt, rawHeap)) {
              picked = alt;
              break;
            }
          }
          id = picked;
        }
        if (ctx) {
          if (!ctx.frame.stackAllocObjIds) ctx.frame.stackAllocObjIds = new Set();
          ctx.frame.stackAllocObjIds.add(inLoopSite ? ('\x01' + baseId) : baseId);
        }
      } else if (ctx && ctx.frame) {
        ctx.frame.usedRecvAllowDeepFalse = true;
        ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | 4;
      }
    }
    if (top && top.hasOpaqueArg && !top.isRecursive && !inLoopSite && ctx && ctx.frame &&
        (!allowDeep || (hasRecvTarget && (effTag === 'a' || isFreshCopyTag)) || didCollide)) {
      ctx.frame.siteCtxFlags = (ctx.frame.siteCtxFlags || 0) | 8;
    }
  }
  if (ctx && ctx.alloc && state && state.heap &&
      wantBirthHeap &&
      !ctx.alloc.birthHeap.has(id)) {
    const rawH = D.overlayWithoutReadLog(state.heap);
    if (!D.overlayGetRaw(rawH, id)) {
      ctx.alloc.birthHeap.set(id, D.overlayFreeze(rawH));
    }
  }
  return id;
}

function nextObjId(ctx) {
  if (ctx && ctx.epochs) ctx.epochs.siteAlloc = (ctx.epochs.siteAlloc || 0) + 1;
  ctx.nextObjId = (ctx.nextObjId || 0) + 1;
  return 'O' + ctx.nextObjId;
}

// --- Throw & nullishness classification ---------------------------------

function isGuaranteedNonNullOpaqueType(typeName) {
  if (!typeName) return false;
  return NON_NULL_PRIM_TYPES.has(typeName) || D.isTruthyOpaqueType(typeName);
}

function markMayThrow(state) {
  return D.setMayThrow(state, true);
}

function markDefiniteThrow(ctx, state, errVal, loc) {
  const ev = errVal || D.opaque([], 'Error', loc);
  state = D.addPendingThrown(state, ev);
  state = D.setDefiniteThrow(state, true);
  ctx.step.instrThrew = true;
  return state;
}

// Classify nullishness of a member-access receiver for runtime TypeError checks:
// returns 'definite' (always null/undefined), 'may' (nullable opaque/disjunct/top), or null.
// Strictly iterative over nested Disjunct trees.
function receiverNullishThrowKind(val) {
  if (!val || val.kind === D.V.BOTTOM) return null;
  const stack = [val];
  let anyNull = false;
  let allDef = true;
  let sawLeaf = false;
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || cur.kind === D.V.BOTTOM) {
      allDef = false;
      continue;
    }
    if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
      if (cur.variants.length === 0) {
        allDef = false;
      } else {
        for (let i = cur.variants.length - 1; i >= 0; i--) {
          stack.push(cur.variants[i]);
        }
      }
      continue;
    }
    sawLeaf = true;
    if (cur.kind === D.V.CONCRETE) {
      if (cur.value === null || cur.value === undefined) anyNull = true;
      else allDef = false;
    } else if (cur.kind === D.V.TOP) {
      anyNull = true;
      allDef = false;
    } else if (cur.kind === D.V.OPAQUE) {
      allDef = false;
      if (cur.objectOrNull) {
        anyNull = true;
      } else if (cur.typeNames && cur.typeNames.size > 0) {
        for (const tn of cur.typeNames) {
          if (!isGuaranteedNonNullOpaqueType(tn)) { anyNull = true; break; }
        }
      } else if (!isGuaranteedNonNullOpaqueType(cur.typeName)) {
        anyNull = true;
      }
    } else if (cur.kind === D.V.ONE_OF && Array.isArray(cur.values)) {
      let localAnyNull = false;
      let localAllNull = cur.values.length > 0;
      for (let i = 0; i < cur.values.length; i++) {
        if (cur.values[i] === null || cur.values[i] === undefined) localAnyNull = true;
        else localAllNull = false;
      }
      if (localAnyNull) anyNull = true;
      if (!localAllNull) allDef = false;
    } else {
      allDef = false;
    }
  }
  if (!sawLeaf) return null;
  if (allDef) return 'definite';
  if (anyNull) return 'may';
  return null;
}

// --- Escape tracking ----------------------------------------------------

function markEscapedObjIds(ctx, val) {
  if (!val || !ctx || !ctx.alloc || typeof val !== 'object') return;
  if (val.kind === D.V.OBJECT && val.objId) {
    ctx.alloc.escapedObjIds.add(val.objId);
    return;
  }
  if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
    for (let i = 0; i < val.variants.length; i++) {
      const v = val.variants[i];
      if (v && v.kind === D.V.OBJECT && v.objId) {
        ctx.alloc.escapedObjIds.add(v.objId);
      }
    }
  }
}

function regValMentionsObjId(v, objId) {
  if (!v) return false;
  if (v.kind === D.V.OBJECT) return v.objId === objId;
  if (v.kind === D.V.CLOSURE) {
    if (Array.isArray(v.captures)) {
      for (let ci = 0; ci < v.captures.length; ci++) {
        const cv = v.captures[ci] && v.captures[ci].value;
        if (!cv) continue;
        if (cv.kind === D.V.OBJECT && cv.objId === objId) return true;
        if (cv.kind === D.V.DISJUNCT && Array.isArray(cv.variants)) {
          for (let j = 0; j < cv.variants.length; j++) {
            if (cv.variants[j] && cv.variants[j].kind === D.V.OBJECT && cv.variants[j].objId === objId) return true;
          }
        }
      }
    }
    return false;
  }
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      const vv = v.variants[i];
      if (!vv) continue;
      if (vv.kind === D.V.OBJECT && vv.objId === objId) return true;
      if (vv.kind === D.V.CLOSURE && Array.isArray(vv.captures)) {
        for (let ci = 0; ci < vv.captures.length; ci++) {
          const cv = vv.captures[ci] && vv.captures[ci].value;
          if (cv && cv.kind === D.V.OBJECT && cv.objId === objId) return true;
        }
      }
    }
  }
  return false;
}

const _blockLiveAfterCache = new WeakMap();
const _lbFlatRegsCache = new WeakMap();

function getLbFlatRegs(lb) {
  let hit = _lbFlatRegsCache.get(lb);
  if (hit !== undefined) return hit;
  const chain = [];
  let cur = lb;
  while (cur && cur !== Object.prototype && !_lbFlatRegsCache.has(cur)) {
    chain.push(cur);
    cur = Object.getPrototypeOf(cur);
  }
  for (let ci = chain.length - 1; ci >= 0; ci--) {
    const node = chain[ci];
    const proto = Object.getPrototypeOf(node);
    const hasProto = !!(proto && proto !== Object.prototype);
    const ownKs = Object.keys(node);
    let arr = null;
    if (hasProto && _lbFlatRegsCache.has(proto)) {
      let shadows = false;
      for (let ki = 0; ki < ownKs.length; ki++) {
        if (proto[ownKs[ki]] !== undefined) { shadows = true; break; }
      }
      if (!shadows) {
        const pArr = _lbFlatRegsCache.get(proto);
        arr = pArr.slice();
        for (let ki = 0; ki < ownKs.length; ki++) {
          const r = node[ownKs[ki]];
          if (typeof r === 'string') arr.push(r);
        }
      }
    }
    if (!arr) {
      arr = [];
      const seenKeys = new Set();
      let p = node;
      while (p && p !== Object.prototype) {
        const pks = Object.keys(p);
        for (let ki = 0; ki < pks.length; ki++) {
          const k = pks[ki];
          if (seenKeys.has(k)) continue;
          seenKeys.add(k);
          const r = p[k];
          if (typeof r === 'string') arr.push(r);
        }
        p = Object.getPrototypeOf(p);
      }
    }
    _lbFlatRegsCache.set(node, arr);
  }
  return _lbFlatRegsCache.get(lb);
}

function getBlockLiveAfterIndex(fn, blockId) {
  if (!fn || fn.hasDirectEval || !fn._liveAfterPhis || !blockId) return null;
  const blk = fn.cfg && fn.cfg.blocks && fn.cfg.blocks.get(blockId);
  if (!blk || !Array.isArray(blk.instructions)) return null;
  let cached = _blockLiveAfterCache.get(blk);
  if (cached !== undefined) return cached;
  const ins = blk.instructions;
  const n = ins.length;
  const instrIdx = new Map();
  for (let i = 0; i < n; i++) {
    if (ins[i]) instrIdx.set(ins[i], i);
  }
  const recorded = new Set();
  const orderedRegs = [];
  const orderedLastUse = [];
  let curIdx = n;
  const addReg = (r) => {
    if (typeof r === 'string' && !recorded.has(r)) {
      recorded.add(r);
      orderedRegs.push(r);
      orderedLastUse.push(curIdx);
    }
  };
  if (fn._finalSlotRegs) {
    for (const sk in fn._finalSlotRegs) addReg(fn._finalSlotRegs[sk]);
  }
  if (fn._branchPhiRefRegs) {
    const refSet = fn._branchPhiRefRegs.get(blockId);
    if (refSet) for (const r of refSet) addReg(r);
  }
  const succs = blk.succs || [];
  for (let si = 0; si < succs.length; si++) {
    const sid = succs[si];
    const sLive = fn._liveAfterPhis.get(sid);
    if (!sLive) continue;
    const sBlk = fn.cfg.blocks.get(sid);
    let sPhiDefs = null;
    if (sBlk && Array.isArray(sBlk.instructions)) {
      for (let pi = 0; pi < sBlk.instructions.length; pi++) {
        const phi = sBlk.instructions[pi];
        if (!phi || phi.op !== OP.PHI) break;
        if (phi.dest != null) {
          if (!sPhiDefs) sPhiDefs = new Set();
          sPhiDefs.add(phi.dest);
          if (sLive.has(phi.dest) && Array.isArray(phi.incoming)) {
            for (let ki = 0; ki < phi.incoming.length; ki++) {
              const inc = phi.incoming[ki];
              if (inc && inc.pred === blockId) addReg(inc.value);
            }
          }
        }
      }
    }
    for (const r of sLive) {
      if (!sPhiDefs || !sPhiDefs.has(r)) addReg(r);
    }
  }
  const term = blk.terminator;
  if (term) {
    addReg(term.cond);
    addReg(term.value);
    addReg(term.discriminant);
    if (term.exitSlotCopies) {
      for (let ci = 0; ci < term.exitSlotCopies.length; ci++) addReg(term.exitSlotCopies[ci][1]);
    }
    if (fn._defs && ((term.op === OP.BRANCH && typeof term.cond === 'string') ||
        (term.op === OP.RETURN && typeof term.value === 'string'))) {
      const rootR = term.op === OP.BRANCH ? term.cond : term.value;
      const seen = new Set([rootR]);
      const stk = [rootR];
      while (stk.length > 0) {
        const r = stk.pop();
        addReg(r);
        const d = fn._defs.get(r);
        if (!d) continue;
        if (d.op === OP.UN_OP) {
          if (typeof d.operand === 'string' && !seen.has(d.operand)) { seen.add(d.operand); stk.push(d.operand); }
        } else if (d.op === OP.BIN_OP) {
          if (typeof d.left === 'string' && !seen.has(d.left)) { seen.add(d.left); stk.push(d.left); }
          if (typeof d.right === 'string' && !seen.has(d.right)) { seen.add(d.right); stk.push(d.right); }
        } else if (d.op === OP.GET_PROP) {
          if (typeof d.object === 'string' && !seen.has(d.object)) { seen.add(d.object); stk.push(d.object); }
        } else if (d.op === OP.GET_INDEX) {
          if (typeof d.object === 'string' && !seen.has(d.object)) { seen.add(d.object); stk.push(d.object); }
          if (typeof d.key === 'string' && !seen.has(d.key)) { seen.add(d.key); stk.push(d.key); }
        } else if (d.op === OP.CALL) {
          if (typeof d.callee === 'string' && !seen.has(d.callee)) { seen.add(d.callee); stk.push(d.callee); }
          if (typeof d.thisArg === 'string' && !seen.has(d.thisArg)) { seen.add(d.thisArg); stk.push(d.thisArg); }
          if (d.args) {
            for (let ai = 0; ai < d.args.length; ai++) {
              const a = d.args[ai];
              if (typeof a === 'string' && !seen.has(a)) { seen.add(a); stk.push(a); }
            }
          }
        }
      }
    }
  }
  const seenLb = new Set();
  const processedChildOf = new Map();
  for (let j = n - 1; j >= 0; j--) {
    const ci = ins[j];
    if (!ci) continue;
    curIdx = j;
    addReg(ci.operand);
    addReg(ci.left);
    addReg(ci.right);
    addReg(ci.object);
    addReg(ci.key);
    addReg(ci.value);
    addReg(ci.src);
    addReg(ci.source);
    addReg(ci.callee);
    addReg(ci.thisArg);
    addReg(ci.ctor);
    addReg(ci.restSource);
    addReg(ci.catchFallbackReg);
    addReg(ci.savedThrowReg);
    addReg(ci.savedDefReg);
    if (ci.args) for (let k = 0; k < ci.args.length; k++) addReg(ci.args[k]);
    if (ci.elements) for (let k = 0; k < ci.elements.length; k++) addReg(ci.elements[k]);
    if (ci.properties) for (const pk in ci.properties) addReg(ci.properties[pk]);
    if (ci.liveBindings) {
      const lb = ci.liveBindings;
      if (!seenLb.has(lb)) {
        seenLb.add(lb);
        const shadowedKeys = processedChildOf.get(lb);
        if (shadowedKeys !== undefined) {
          for (let ki = 0; ki < shadowedKeys.length; ki++) addReg(lb[shadowedKeys[ki]]);
        } else {
          const flatRegs = getLbFlatRegs(lb);
          for (let ri = 0; ri < flatRegs.length; ri++) addReg(flatRegs[ri]);
        }
        const proto = Object.getPrototypeOf(lb);
        if (proto && proto !== Object.prototype && !seenLb.has(proto) && !processedChildOf.has(proto)) {
          processedChildOf.set(proto, Object.keys(lb));
        }
      }
    }
    if (ci.captures) {
      for (let k = 0; k < ci.captures.length; k++) {
        const cap = ci.captures[k];
        if (cap) { addReg(cap.outerReg); addReg(cap.finalOuterReg); }
      }
    }
    if (ci.fields) for (let k = 0; k < ci.fields.length; k++) if (Array.isArray(ci.fields[k])) addReg(ci.fields[k][1]);
    if (ci.getters) for (let k = 0; k < ci.getters.length; k++) if (Array.isArray(ci.getters[k])) addReg(ci.getters[k][1]);
    if (ci.setters) for (let k = 0; k < ci.setters.length; k++) if (Array.isArray(ci.setters[k])) addReg(ci.setters[k][1]);
    if (ci.meta) for (let k = 0; k < ci.meta.length; k++) if (Array.isArray(ci.meta[k])) addReg(ci.meta[k][1]);
    if (ci.entries) {
      for (let k = 0; k < ci.entries.length; k++) {
        const e = ci.entries[k];
        if (e) { addReg(e.valReg); addReg(e.keyReg); addReg(e.reg); }
      }
    }
    if (ci.computed) {
      for (let k = 0; k < ci.computed.length; k++) {
        const p = ci.computed[k];
        if (p) { addReg(p.keyReg); addReg(p.valReg); }
      }
    }
    if (ci.spreads) {
      for (let k = 0; k < ci.spreads.length; k++) {
        const sp = ci.spreads[k];
        if (typeof sp === 'string') addReg(sp);
        else if (sp) addReg(sp.reg);
      }
    }
  }
  cached = {
    instrIdx,
    orderedRegs,
    orderedLastUse: Int32Array.from(orderedLastUse),
  };
  _blockLiveAfterCache.set(blk, cached);
  return cached;
}

function stateRegsMentionObjId(state, objId, excludeReg, blockLiveInfo, stopInstrIdx) {
  if (!state || !state.regs) return false;
  if (blockLiveInfo && stopInstrIdx !== undefined) {
    const regs = blockLiveInfo.orderedRegs;
    const lastUse = blockLiveInfo.orderedLastUse;
    const len = regs.length;
    for (let k = 0; k < len; k++) {
      if (lastUse[k] <= stopInstrIdx) break;
      const reg = regs[k];
      if (excludeReg && reg === excludeReg) continue;
      const v = D.overlayGetRaw(state.regs, reg);
      if (v && regValMentionsObjId(v, objId)) return true;
    }
    return false;
  }
  return D.overlaySome(state.regs, (reg, v) => {
    if (excludeReg && reg === excludeReg) return false;
    return !!(v && regValMentionsObjId(v, objId));
  });
}

function valueMentionsObjId(val, objId, sharedSeen) {
  if (!val || typeof val !== 'object') return false;
  if (val.kind !== D.V.OBJECT && val.kind !== D.V.CLOSURE && val.kind !== D.V.DISJUNCT &&
      !val.boundCall && !val.fnCell && !val.domCell && !val._promiseBox &&
      !val.resolutionValue && !val.rejectionValue && !val.refinedProps) {
    return false;
  }
  if (val.kind === D.V.OBJECT && !val.refinedProps && !val._promiseBox &&
      !val.resolutionValue && !val.rejectionValue && !val.boundCall && !val.fnCell && !val.domCell) {
    return val.objId === objId;
  }
  if (sharedSeen && sharedSeen.has(val)) return false;
  const stack = [val];
  const seen = sharedSeen || new Set();
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object') continue;
    if (v.kind === D.V.OBJECT && !v.refinedProps && !v._promiseBox &&
        !v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.fnCell && !v.domCell) {
      if (v.objId === objId) return true;
      continue;
    }
    if (v.kind !== D.V.OBJECT && v.kind !== D.V.CLOSURE && v.kind !== D.V.DISJUNCT &&
        !v.boundCall && !v.fnCell && !v.domCell && !v._promiseBox &&
        !v.resolutionValue && !v.rejectionValue && !v.refinedProps) {
      continue;
    }
    if (seen.has(v)) continue;
    seen.add(v);
    if (v.kind === D.V.OBJECT) {
      if (v.objId === objId) return true;
    } else if (v.kind === D.V.CLOSURE) {
      if (v.fnCell === objId) return true;
      if (Array.isArray(v.captures)) {
        for (let ci = 0; ci < v.captures.length; ci++) {
          const cap = v.captures[ci];
          if (!cap) continue;
          if (cap.envCellId === objId) return true;
          if (cap.envCellIds && cap.envCellIds.has(objId)) return true;
          if (cap.value) stack.push(cap.value);
        }
      }
    } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
    }
    if (v.boundCall) {
      if (v.boundCall.target) stack.push(v.boundCall.target);
      if (v.boundCall.thisArg) stack.push(v.boundCall.thisArg);
      if (v.boundCall.boundThis) stack.push(v.boundCall.boundThis);
      if (Array.isArray(v.boundCall.args)) {
        for (let bi = 0; bi < v.boundCall.args.length; bi++) stack.push(v.boundCall.args[bi]);
      }
      if (Array.isArray(v.boundCall.boundArgs)) {
        for (let bi = 0; bi < v.boundCall.boundArgs.length; bi++) stack.push(v.boundCall.boundArgs[bi]);
      }
    }
    if (v.fnCell === objId) return true;
    if (v.domCell === objId) return true;
    if (v._promiseBox && v._promiseBox.objId === objId) return true;
    if (v.resolutionValue) stack.push(v.resolutionValue);
    if (v.rejectionValue) stack.push(v.rejectionValue);
    if (v.refinedProps && typeof v.refinedProps === 'object') {
      for (const pk in v.refinedProps) {
        if (pk !== '_epoch') stack.push(v.refinedProps[pk]);
      }
    }
  }
  return false;
}

const _cellObjIdsCache = new WeakMap();
const _NO_OBJ_IDS = Object.freeze({});

function hasExtraValIdFacets(v) {
  return !!(v.fnCell || v.domCell || v._promiseBox || v.boundCall ||
    v.resolutionValue || v.rejectionValue || v.refinedProps ||
    v.ownKeyOf || v.forInOf || v.inBoundsOf || v.inBoundsNextOf);
}

function collectValObjIds(root, outSet, seen, stk) {
  if (!root || typeof root !== 'object') return;
  const rk = root.kind;
  if (rk === D.V.BOTTOM) return;
  if (rk === D.V.OBJECT || rk === D.V.KEY_LIST) {
    if (root.objId) outSet.add(root.objId);
    if (!hasExtraValIdFacets(root)) return;
  } else if (rk !== D.V.DISJUNCT && rk !== D.V.CLOSURE) {
    if (!hasExtraValIdFacets(root)) return;
  } else if (rk === D.V.CLOSURE) {
    if ((!root.captures || root.captures.length === 0) && !hasExtraValIdFacets(root)) return;
  }
  const vSeen = seen || new Set();
  if (vSeen.has(root)) return;
  const stack = stk || [];
  const baseLen = stack.length;
  stack.push(root);
  while (stack.length > baseLen) {
    const cur = stack.pop();
    if (!cur || typeof cur !== 'object') continue;
    const ck = cur.kind;
    if (ck === D.V.BOTTOM) continue;
    if (ck === D.V.OBJECT || ck === D.V.KEY_LIST) {
      if (cur.objId) outSet.add(cur.objId);
      if (!hasExtraValIdFacets(cur)) continue;
    } else if (ck !== D.V.DISJUNCT && ck !== D.V.CLOSURE) {
      if (!hasExtraValIdFacets(cur)) continue;
    }
    if (vSeen.has(cur)) continue;
    vSeen.add(cur);
    if (cur.fnCell) outSet.add(cur.fnCell);
    if (cur.domCell) outSet.add(cur.domCell);
    if (cur._promiseBox && cur._promiseBox.objId) outSet.add(cur._promiseBox.objId);
    if (cur.ownKeyOf) for (const k of cur.ownKeyOf) outSet.add(k);
    if (cur.forInOf) for (const k of cur.forInOf) outSet.add(k);
    if (cur.inBoundsOf) for (const k of cur.inBoundsOf) outSet.add(k);
    if (cur.inBoundsNextOf) for (const k of cur.inBoundsNextOf) outSet.add(k);
    if (cur.refinedProps && typeof cur.refinedProps === 'object') {
      for (const pk in cur.refinedProps) {
        if (pk !== '_epoch' && cur.refinedProps[pk] && typeof cur.refinedProps[pk] === 'object') {
          stack.push(cur.refinedProps[pk]);
        }
      }
    }
    if (ck === D.V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    } else if (ck === D.V.CLOSURE && Array.isArray(cur.captures)) {
      for (let i = 0; i < cur.captures.length; i++) {
        const cap = cur.captures[i];
        if (!cap) continue;
        if (cap.envCellId) outSet.add(cap.envCellId);
        if (cap.envCellIds) for (const eid of cap.envCellIds) outSet.add(eid);
        if (cap.value) stack.push(cap.value);
      }
    }
    if (cur.resolutionValue) stack.push(cur.resolutionValue);
    if (cur.rejectionValue) stack.push(cur.rejectionValue);
    if (cur.boundCall) {
      if (cur.boundCall.target) stack.push(cur.boundCall.target);
      if (cur.boundCall.thisArg) stack.push(cur.boundCall.thisArg);
      if (cur.boundCall.boundThis) stack.push(cur.boundCall.boundThis);
      if (Array.isArray(cur.boundCall.args)) {
        for (let i = 0; i < cur.boundCall.args.length; i++) stack.push(cur.boundCall.args[i]);
      }
      if (Array.isArray(cur.boundCall.boundArgs)) {
        for (let i = 0; i < cur.boundCall.boundArgs.length; i++) stack.push(cur.boundCall.boundArgs[i]);
      }
    }
  }
}

// Collect all objIds reachable from a HeapCell `rc`. Large or compound cells
// (frozen cells with >= 8 visited slots or closure/disjunct children) are
// cached as a shared Set in `_cellObjIdsCache` so repeatedly-read shared cells
// (global env, namespace objects, prototypes) pay O(1) per summary store and
// dead-GC negative filter.
function visitCellObjIds(rc, onSet, onId) {
  if (!rc) return true;
  const frozen = Object.isFrozen(rc);
  if (frozen) {
    const cached = _cellObjIdsCache.get(rc);
    if (cached !== undefined) {
      return cached === _NO_OBJ_IDS ? true : onSet(cached);
    }
  }
  const small = [];
  let out = null;
  let seen = null;
  let stk = null;
  let slots = 0;
  const pushId = (id) => {
    if (typeof id !== 'string') return;
    if (out) { out.add(id); return; }
    for (let i = 0; i < small.length; i++) if (small[i] === id) return;
    if (small.length < 6) {
      small.push(id);
    } else {
      out = new Set(small);
      out.add(id);
    }
  };
  const ps = D.cellProtos(rc);
  for (let pi = 0; pi < ps.length; pi++) {
    if (typeof ps[pi] === 'string') pushId(ps[pi]);
  }
  if (rc.copiedFrom && rc.copiedFrom.srcId) pushId(rc.copiedFrom.srcId);
  if (rc.cwCopiedFrom && rc.cwCopiedFrom.srcId) pushId(rc.cwCopiedFrom.srcId);
  if (Array.isArray(rc.classChain)) {
    for (let ci = 0; ci < rc.classChain.length; ci++) pushId(rc.classChain[ci]);
  }
  if (rc.kind === 'Map' || rc.kind === 'WeakMap' || rc.kind === 'WeakSet') {
    if (rc.entries) {
      for (const ek in rc.entries) {
        if (ek.startsWith('obj:')) pushId(ek.slice(4));
        else if (ek.startsWith('fn:')) pushId(ek.slice(3));
      }
    }
    if (rc.maybeAbsentEntries) {
      for (const ek of rc.maybeAbsentEntries) {
        if (ek.startsWith('obj:')) pushId(ek.slice(4));
        else if (ek.startsWith('fn:')) pushId(ek.slice(3));
      }
    }
  }
  const maps = D.CELL_VALUE_MAPS;
  for (let mi = 0; mi < maps.length; mi++) {
    const cm = rc[maps[mi]];
    if (!cm) continue;
    for (const ck in cm) {
      slots++;
      const v = cm[ck];
      if (!v || typeof v !== 'object') continue;
      const vk = v.kind;
      if (vk === D.V.BOTTOM) continue;
      if (vk === D.V.OBJECT || vk === D.V.KEY_LIST) {
        if (v.objId) pushId(v.objId);
        if (!hasExtraValIdFacets(v)) continue;
      } else if (vk !== D.V.DISJUNCT && vk !== D.V.CLOSURE) {
        if (!hasExtraValIdFacets(v)) continue;
      } else if (vk === D.V.CLOSURE && (!v.captures || v.captures.length === 0) && !hasExtraValIdFacets(v)) {
        continue;
      }
      if (!out) out = new Set(small);
      if (!seen) { seen = new Set(); stk = []; }
      collectValObjIds(v, out, seen, stk);
    }
  }
  const shouldCache = frozen && (out !== null || slots >= 8);
  if (shouldCache) {
    const finalSet = out || (small.length > 0 ? new Set(small) : null);
    _cellObjIdsCache.set(rc, finalSet || _NO_OBJ_IDS);
    return finalSet ? onSet(finalSet) : true;
  }
  if (out) return onSet(out);
  for (let i = 0; i < small.length; i++) {
    if (!onId(small[i])) return false;
  }
  return true;
}

function cellMentionsObjId(cell, objId, sharedSeen) {
  if (!cell || typeof cell !== 'object') return false;
  if (sharedSeen && sharedSeen.has(cell)) return false;
  const cachedIds = _cellObjIdsCache.get(cell);
  if (cachedIds !== undefined && (cachedIds === _NO_OBJ_IDS || !cachedIds.has(objId))) {
    if (sharedSeen) sharedSeen.add(cell);
    return false;
  }
  if (cell.proto === objId) return true;
  if (cell.copiedFrom && cell.copiedFrom.srcId === objId) return true;
  if (cell.cwCopiedFrom && cell.cwCopiedFrom.srcId === objId) return true;
  if (cell.protos) {
    if (typeof cell.protos.has === 'function') {
      if (cell.protos.has(objId)) return true;
    } else if (Array.isArray(cell.protos)) {
      for (let i = 0; i < cell.protos.length; i++) {
        if (cell.protos[i] === objId) return true;
      }
    }
  }
  if (Array.isArray(cell.classChain)) {
    for (let i = 0; i < cell.classChain.length; i++) {
      if (cell.classChain[i] === objId) return true;
    }
  }
  const maps = D.CELL_VALUE_MAPS;
  for (let mi = 0; mi < maps.length; mi++) {
    const m = cell[maps[mi]];
    if (!m) continue;
    for (const k in m) {
      if (valueMentionsObjId(m[k], objId, sharedSeen)) return true;
    }
  }
  if (sharedSeen) sharedSeen.add(cell);
  return false;
}

// Diff-aware check for a cell `cell` against its `birthCell` snapshot taken
// before `objId` existed: any field/compartment pointer-identical to `birthCell`
// cannot mention `objId`.
function cellDiffMentionsObjId(cell, birthCell, objId, sharedSeen) {
  if (!birthCell) return cellMentionsObjId(cell, objId, sharedSeen);
  if (!cell || typeof cell !== 'object' || cell === birthCell) return false;
  if (sharedSeen && sharedSeen.has(cell)) return false;
  const cachedIds = _cellObjIdsCache.get(cell);
  if (cachedIds !== undefined && (cachedIds === _NO_OBJ_IDS || !cachedIds.has(objId))) {
    if (sharedSeen) sharedSeen.add(cell);
    return false;
  }
  if (cell.proto !== birthCell.proto && cell.proto === objId) return true;
  if (cell.copiedFrom !== birthCell.copiedFrom && cell.copiedFrom && cell.copiedFrom.srcId === objId) return true;
  if (cell.cwCopiedFrom !== birthCell.cwCopiedFrom && cell.cwCopiedFrom && cell.cwCopiedFrom.srcId === objId) return true;
  if (cell.protos !== birthCell.protos && cell.protos) {
    if (typeof cell.protos.has === 'function') {
      if (cell.protos.has(objId)) return true;
    } else if (Array.isArray(cell.protos)) {
      for (let i = 0; i < cell.protos.length; i++) {
        if (cell.protos[i] === objId) return true;
      }
    }
  }
  if (cell.classChain !== birthCell.classChain && Array.isArray(cell.classChain)) {
    for (let i = 0; i < cell.classChain.length; i++) {
      if (cell.classChain[i] === objId) return true;
    }
  }
  const f = cell.fields;
  const bf = birthCell.fields;
  if (f && f !== bf) {
    const diffKeys = bf ? D.findFieldMapDiffKeys(bf, f) : null;
    if (diffKeys !== null) {
      for (let di = 0; di < diffKeys.length; di++) {
        const dk = diffKeys[di];
        if (Object.prototype.hasOwnProperty.call(f, dk) && valueMentionsObjId(f[dk], objId, sharedSeen)) {
          return true;
        }
      }
    } else {
      for (const k in f) {
        const v = f[k];
        if (bf && bf[k] === v) continue;
        if (valueMentionsObjId(v, objId, sharedSeen)) return true;
      }
    }
  }
  const maps = D.CELL_VALUE_MAPS;
  for (let mi = 1; mi < maps.length; mi++) {
    const mName = maps[mi];
    const m = cell[mName];
    const bm = birthCell[mName];
    if (!m || m === bm) continue;
    for (const k in m) {
      const v = m[k];
      if (bm && bm[k] === v) continue;
      if (valueMentionsObjId(v, objId, sharedSeen)) return true;
    }
  }
  if (sharedSeen) sharedSeen.add(cell);
  return false;
}

// Sound GC-unreachability check: returns true only when `objId` is provably
// unreachable from current registers, every enclosing caller frame's registers /
// `this` / arguments / callStack, pending throws, dynIdx entries, generator
// yields, registered callbacks, opaque JSON escape sets, and every other heap
// cell in `state.heap`. Used to permit strong-overwrite when a fresh allocation
// reuses a dead slot instead of joining with unreachable garbage.
function isObjIdDeadGarbage(ctx, state, objId, excludeReg) {
  if (!ctx || !state || !objId) return false;
  if (ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(objId)) return false;
  if (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(objId)) return false;
  const seen = new Set();
  let rawHeap = null;
  const hint = (state.heap && ctx.alloc && ctx.alloc.lastLiveHolder)
    ? ctx.alloc.lastLiveHolder.get(objId)
    : null;
  if (hint && hint !== objId) {
    rawHeap = D.overlayWithoutReadLog(state.heap);
    const hc = D.overlayGetRaw(rawHeap, hint);
    if (hc && cellMentionsObjId(hc, objId, seen)) return false;
  }
  if (state.callStack && stackHasObjId(state.callStack, objId)) return false;
  if (state.regs) {
    if (D.overlaySome(state.regs, (reg, v) => (!excludeReg || reg !== excludeReg) && valueMentionsObjId(v, objId, seen))) {
      return false;
    }
  }
  const callerStack = ctx.walk.callerRegsStack;
  if (Array.isArray(callerStack)) {
    for (let fi = 0; fi < callerStack.length; fi++) {
      const fr = callerStack[fi];
      if (!fr) continue;
      if (fr.thisVal && valueMentionsObjId(fr.thisVal, objId, seen)) return false;
      if (Array.isArray(fr.args)) {
        for (let ai = 0; ai < fr.args.length; ai++) {
          if (valueMentionsObjId(fr.args[ai], objId, seen)) return false;
        }
      }
      if (fr.regs) {
        if (D.overlaySome(fr.regs, (_reg, v) => valueMentionsObjId(v, objId, seen))) return false;
      }
    }
  }
  if (state.throws) {
    if (state.throws.pending && valueMentionsObjId(state.throws.pending, objId, seen)) return false;
    if (state.throws.value && valueMentionsObjId(state.throws.value, objId, seen)) return false;
  }
  if (state.dynIdx) {
    for (const dk in state.dynIdx) {
      const entry = state.dynIdx[dk];
      if (!entry) continue;
      if (entry.val && valueMentionsObjId(entry.val, objId, seen)) return false;
      if (Array.isArray(entry.objIds) && entry.objIds.indexOf(objId) !== -1) return false;
      if (Array.isArray(entry.cells) && entry.cells.indexOf(objId) !== -1) return false;
    }
  }
  if (Array.isArray(ctx.frame.generatorYields) && ctx.frame.generatorYields.length > 0) {
    for (let gi = 0; gi < ctx.frame.generatorYields.length; gi++) {
      if (valueMentionsObjId(ctx.frame.generatorYields[gi], objId, seen)) return false;
    }
  }
  const cbs = ctx.events.registeredCallbacks;
  if (Array.isArray(cbs) && cbs.length > 0) {
    for (let ci = 0; ci < cbs.length; ci++) {
      const cb = cbs[ci];
      if (!cb) continue;
      if (cb.thisVal && valueMentionsObjId(cb.thisVal, objId, seen)) return false;
      if (cb.fnCell === objId) return false;
      if (Array.isArray(cb.boundArgs)) {
        for (let bi = 0; bi < cb.boundArgs.length; bi++) {
          if (valueMentionsObjId(cb.boundArgs[bi], objId, seen)) return false;
        }
      }
      if (Array.isArray(cb.captures)) {
        for (let ki = 0; ki < cb.captures.length; ki++) {
          const cap = cb.captures[ki];
          if (!cap) continue;
          if (cap.envCellId === objId) return false;
          if (cap.envCellIds && cap.envCellIds.has(objId)) return false;
          if (cap.value && valueMentionsObjId(cap.value, objId, seen)) return false;
        }
      }
    }
  }
  if (state.heap) {
    // Strip any active callee readLog: dead-GC validity is already tracked
    // explicitly via `deadGcObjIds` on call summaries and re-checked on replay,
    // so scanning the heap here must never poison `_readLog._fullScan`.
    if (!rawHeap) rawHeap = D.overlayWithoutReadLog(state.heap);
    const birth = ctx.alloc && ctx.alloc.birthHeap ? ctx.alloc.birthHeap.get(objId) : null;
    if (birth) {
      // Every cell identical (by HAMT structural sharing) to the snapshot taken
      // before `objId` was first created cannot possibly contain `objId`.
      let foundHolder = null;
      D.trieForEachDiff(D.overlayToTrie(birth), D.overlayToTrie(rawHeap), (k, birthC, c) => {
        if (k === objId || k === hint || !c) return true;
        if (cellDiffMentionsObjId(c, birthC, objId, seen)) {
          foundHolder = k;
          return false;
        }
        return true;
      });
      if (foundHolder !== null) {
        if (ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, foundHolder);
        return false;
      }
    } else {
      let holder = null;
      D.overlaySome(rawHeap, (k, c) => {
        if (k === objId || k === hint) return false;
        if (cellMentionsObjId(c, objId, seen)) { holder = k; return true; }
        return false;
      });
      if (holder !== null) {
        if (ctx.alloc && ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, holder);
        return false;
      }
    }
  }
  return true;
}

// Pure read-log-free check: returns the key of a heap cell (`!== objId`) in
// `rawHeap` that mentions `objId`, or `null` if none exists. Uses the
// `lastLiveHolder` hint and `birthHeap` HAMT delta so summary-replay
// `unaliasedObjIds` guards run in O(delta) without scanning unchanged cells.
function findHeapCellMentioningObjId(ctx, rawHeap, objId) {
  if (!rawHeap || !objId) return null;
  const seen = new Set();
  const hint = ctx && ctx.alloc && ctx.alloc.lastLiveHolder ? ctx.alloc.lastLiveHolder.get(objId) : null;
  if (hint && hint !== objId) {
    const hc = D.overlayGetRaw(rawHeap, hint);
    if (hc && cellMentionsObjId(hc, objId, seen)) return hint;
  }
  const birth = ctx && ctx.alloc && ctx.alloc.birthHeap ? ctx.alloc.birthHeap.get(objId) : null;
  if (birth) {
    let foundHolder = null;
    D.trieForEachDiff(D.overlayToTrie(birth), D.overlayToTrie(rawHeap), (k, birthC, c) => {
      if (k === objId || k === hint || !c) return true;
      if (cellDiffMentionsObjId(c, birthC, objId, seen)) {
        foundHolder = k;
        return false;
      }
      return true;
    });
    if (foundHolder !== null) {
      if (ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, foundHolder);
      return foundHolder;
    }
    return null;
  }
  let holder = null;
  D.overlaySome(rawHeap, (k, c) => {
    if (k === objId || k === hint) return false;
    if (cellMentionsObjId(c, objId, seen)) { holder = k; return true; }
    return false;
  });
  if (holder !== null) {
    if (ctx && ctx.alloc && ctx.alloc.lastLiveHolder) ctx.alloc.lastLiveHolder.set(objId, holder);
    return holder;
  }
  return null;
}

function markEscapedArgsValue(ctx, val, onlyInactive) {
  if (!val || !ctx) return;
  markEscapedObjIds(ctx, val);
  const stack = [val];
  const seen = new Set();
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || typeof v !== 'object' || seen.has(v)) continue;
    seen.add(v);
    if (v.kind === D.V.OBJECT && v.objId && v.objId.startsWith('O:args:')) {
      if (!onlyInactive || !(ctx.walk.activeArgsCount && ctx.walk.activeArgsCount.get(v.objId) > 0)) {
        if (ctx.alloc) ctx.alloc.escapedArgsIds.add(v.objId);
      }
      continue;
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
    }
    if (v.resolutionValue) stack.push(v.resolutionValue);
    if (v.rejectionValue) stack.push(v.rejectionValue);
  }
}

function exactStrOfOpaque(v) {
  if (v && v.kind === D.V.OPAQUE && v.strPattern &&
      typeof v.strPattern.exactLength === 'number') {
    const p = v.strPattern.prefix || '';
    if (p.length === v.strPattern.exactLength) return p;
    const s = v.strPattern.suffix || '';
    if (s.length === v.strPattern.exactLength) return s;
  }
  return null;
}

// Extract all concrete string candidates from a Value (CONCRETE, ONE_OF,
// exact-length strPattern Opaque, or DISJUNCT of those) for conditional
// call-arg sink matching and property-key resolution.
function extractStringCandidates(val) {
  const out = [];
  if (!val || val.kind === D.V.BOTTOM) return out;
  const primToStr = (x) => (x === null || typeof x !== 'object') ? String(x) : null;
  for (const v of D.disjunctVariants(val)) {
    if (!v) continue;
    if (v.kind === D.V.CONCRETE) {
      const s = primToStr(v.value);
      if (s !== null) out.push(s);
    } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
      for (let i = 0; i < v.values.length; i++) {
        const s = primToStr(v.values[i]);
        if (s !== null) out.push(s);
      }
    } else {
      const es = exactStrOfOpaque(v);
      if (es !== null) out.push(es);
    }
  }
  return out;
}

function noteObjectAllocation(ctx, state, objId) {
  if (!ctx || !ctx.alloc || !objId) return;
  const existed = !!(state && state.heap && D.overlayGetRaw(state.heap, objId));
  if (existed) {
    ctx.alloc.singletonObjIds.delete(objId);
    ctx.alloc.multiAllocObjIds.add(objId);
  } else if (!ctx.alloc.multiAllocObjIds.has(objId)) {
    ctx.alloc.singletonObjIds.add(objId);
  }
}

// True iff `cell` is a non-summary, non-Proxy, extensible plain object cell
// whose `prop` is a definite own writable data property with no getters/setters.
function isCleanOwnWritableDataProp(cell, prop) {
  return !!(cell &&
    (cell.kind === 'Object' || cell.kind === 'object') &&
    !cell.isSummary && !cell.nonExtensible &&
    !D.cellMeta(cell, 'hasAccessor') &&
    !(cell.getters && hasOwn(cell.getters, prop)) &&
    !(cell.setters && hasOwn(cell.setters, prop)) &&
    cell.fields && hasOwn(cell.fields, prop) &&
    !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(prop)) &&
    !(cell.absentOwn && cell.absentOwn.has(prop)) &&
    !(cell.nonWritable && cell.nonWritable.has(prop)));
}

// Statically identify `OP.GET_PROP` instructions whose destination register is
// used exclusively as the `value` operand of `OP.SET_PROP` with the exact same
// property name (the save-and-restore pattern `const s = o.p; o.p = x; ...; o.p = s`).
function getSaveOnlyGetProps(fn) {
  if (!fn || !fn.cfg || !fn.cfg.blocks) return null;
  if (fn._saveOnlyGetProps !== undefined) return fn._saveOnlyGetProps;
  if (fn.hasDirectEval || fn.hasWith) {
    fn._saveOnlyGetProps = null;
    return null;
  }
  const cands = new Map();
  for (const [, blk] of fn.cfg.blocks) {
    const ins = blk && blk.instructions;
    if (!Array.isArray(ins)) continue;
    for (let i = 0; i < ins.length; i++) {
      const it = ins[i];
      if (!it || it.op !== OP.GET_PROP || it.superProp || it.propKind != null ||
          typeof it.propName !== 'string' || typeof it.dest !== 'string' ||
          it.dest.startsWith('__')) continue;
      if (cands.has(it.dest)) {
        cands.get(it.dest).valid = false;
      } else {
        cands.set(it.dest, { instr: it, propName: it.propName, usedCount: 0, valid: true });
      }
    }
  }
  if (cands.size === 0) {
    fn._saveOnlyGetProps = null;
    return null;
  }
  const kill = (r) => {
    if (typeof r === 'string') {
      const c = cands.get(r);
      if (c) c.valid = false;
    }
  };
  if (Array.isArray(fn.params)) {
    for (let i = 0; i < fn.params.length; i++) kill(fn.params[i]);
  }
  if (fn._finalSlotRegs) {
    for (const sk in fn._finalSlotRegs) kill(fn._finalSlotRegs[sk]);
  }
  if (fn._finalScope) {
    for (const vn in fn._finalScope) kill(fn._finalScope[vn]);
  }
  const seenObj = new Set();
  const seenLb = new Set();
  const killLiveBindings = (lb) => {
    let cur = lb;
    while (cur && typeof cur === 'object' && cur !== Object.prototype && !seenLb.has(cur)) {
      seenLb.add(cur);
      const ks = Object.keys(cur);
      for (let ki = 0; ki < ks.length; ki++) kill(cur[ks[ki]]);
      cur = Object.getPrototypeOf(cur);
    }
  };
  const scanAnyKill = (root) => {
    if (root == null) return;
    if (typeof root === 'string') { kill(root); return; }
    if (typeof root !== 'object' || seenObj.has(root)) return;
    const stk = [root];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (cur == null) continue;
      if (typeof cur === 'string') { kill(cur); continue; }
      if (typeof cur !== 'object' || seenObj.has(cur)) continue;
      seenObj.add(cur);
      if (Array.isArray(cur)) {
        for (let i = 0; i < cur.length; i++) stk.push(cur[i]);
      } else if (cur instanceof Map) {
        for (const [mk, mv] of cur) { stk.push(mk); stk.push(mv); }
      } else if (cur instanceof Set) {
        for (const mv of cur) stk.push(mv);
      } else {
        for (const k in cur) {
          if (k === '_id' || k === 'op' || k === 'loc' || k === 'propName' || k === 'operator' ||
              k === 'methodName' || k === 'blockId' || k === 'pred' || k === 'target' ||
              k === 'trueTarget' || k === 'falseTarget' || k === 'funcId' || k === 'name') continue;
          if (k === 'liveBindings') { killLiveBindings(cur[k]); continue; }
          stk.push(cur[k]);
        }
      }
    }
  };
  for (const [, blk] of fn.cfg.blocks) {
    const ins = blk && blk.instructions;
    if (Array.isArray(ins)) {
      for (let i = 0; i < ins.length; i++) {
        const it = ins[i];
        if (!it) continue;
        const isPlainSet = it.op === OP.SET_PROP && !it.superProp &&
          it.propKind == null && typeof it.propName === 'string';
        if (isPlainSet && typeof it.value === 'string') {
          const vc = cands.get(it.value);
          if (vc) {
            if (vc.propName === it.propName && it.object !== it.value) {
              vc.usedCount++;
            } else {
              vc.valid = false;
            }
          }
        }
        for (const k in it) {
          if (k === 'dest' || k === '_id' || k === 'op' || k === 'loc' || k === 'propName' ||
              k === 'operator' || k === 'methodName' || k === 'funcId' || k === 'name' ||
              k === 'isDefineField' || k === 'superProp' || k === 'propKind') continue;
          if (isPlainSet && k === 'value') continue;
          if (k === 'liveBindings') { killLiveBindings(it[k]); continue; }
          scanAnyKill(it[k]);
        }
      }
    }
    if (blk && blk.terminator) {
      scanAnyKill(blk.terminator);
    }
  }
  let getProps = null;
  let restoreRegs = null;
  for (const [reg, c] of cands) {
    if (!c.valid || c.usedCount < 1) continue;
    if (!getProps) {
      getProps = new Map();
      restoreRegs = new Map();
    }
    getProps.set(c.instr, c.propName);
    restoreRegs.set(reg, c.propName);
  }
  const out = getProps ? Object.freeze({ getProps, restoreRegs }) : null;
  fn._saveOnlyGetProps = out;
  return out;
}

module.exports = {
  ERROR_CTORS,
  isCleanOwnWritableDataProp,
  getSaveOnlyGetProps,
  CLASS_PROTO_SUFFIX,
  DEFAULT_ITERATOR_METHOD,
  RAW_TEXT_DOM_TYPES,
  RAW_TEXT_TAG_NAMES,
  isStringLikeValue,
  extractStringCandidates,
  hasOwn,
  dbRoot,
  dbType,
  dbEvent,
  mergeLabelSets,
  unwrapPromiseVariant,
  unwrapPromiseValue,
  collectReachableHeapTaint,
  collectReachableHeapTaintRaw,
  taintReachFingerprint,
  collectReachableHeapTaintForCutoff,
  propagateTaintReachCheckToParent,
  getAnalyseFunction,
  getFunctionById,
  accessorClosures,
  classPrototypeCells,
  classBodyMember,
  classProtoParentId,
  intrinsicDefaultParentId,
  builtinCtorDefaultParent,
  materializeProtoTargetCell,
  implicitCallInstr,
  iteratedElementType,
  iteratedElementTypeForValue,
  raiseGeneratorThrow,
  getCapturedSlotKeySet,
  frameMatchesAllocObjId,
  calleeSiteContextKey,
  currentEnvCellId,
  callStackInOpaqueLoop,
  callStackAllowsDeepPeerSlots,
  stackHasObjId,
  recvAllocMask,
  recordRecvAllocCheck,
  siteObjId,
  nextObjId,
  markMayThrow,
  markDefiniteThrow,
  receiverNullishThrowKind,
  markEscapedObjIds,
  stateRegsMentionObjId,
  valueMentionsObjId,
  hasExtraValIdFacets,
  collectValObjIds,
  visitCellObjIds,
  cellMentionsObjId,
  isObjIdDeadGarbage,
  findHeapCellMentioningObjId,
  markEscapedArgsValue,
  noteObjectAllocation,
  noteArrayLengthShrunk(ctx) {
    if (!ctx) return;
    ctx.epochs.arrShrink = (ctx.epochs.arrShrink || 0) + 1;
    ctx.frame.shrunkArrLength = true;
  },
};
