// transfer/builtins/collections.js — Map, WeakMap, Set, WeakSet & Generator builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');

function createCollectionBuiltins(deps) {
  const {
    DEFAULT_ITERATOR_METHOD,
    hasOwn, unwrapPromiseValue,
    collectReachableHeapTaint, formulaForValue,
    propLookupForVariant, replaceHeapCell, writeHeapCell,
    raiseGeneratorThrow, invokeCalleeValue, siteObjId,
    invokeUserFunction, materializeCustomIterable, resolveProxyChain,
    isMapCell, isSetCell, isWeakSetCell, isGeneratorCell, mapKeyForValue, weakKeyForValue,
    collectSetElements, collectMapEntries, collectWebPairEntries,
    isConcretePrim, sameValueZero, dedupPushSetItem, computeSetSize, computeMapSize,
    isArrayCell, inspectArrayCell, allocArrayFromValues, isCallableValue,
  } = deps;

  // The sequence an iterable yields, as far as the heap shows it:
  // `{ state, items, exact }`. `exact` is false when the elements are
  // only known as a join (widened array, opaque source).
  async function collectIterableItems(ctx, state, instr, srcArg, loc) {
      const items = [];
      let exact = true;
      const web = collectWebPairEntries(ctx, state, srcArg, loc);
      if (web) {
        for (let i = 0; i < web.entries.length; i++) {
          const pair = allocArrayFromValues(
            ctx, state, instr, 'ifw' + i, [web.entries[i].key, web.entries[i].val], 2, loc
          );
          state = pair.state;
          items.push(pair.ref);
        }
        if (web.hasTainted) {
          exact = false;
          const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
          const pair = allocArrayFromValues(ctx, state, instr, 'ifwt', [tv, tv], 2, loc);
          state = pair.state;
          items.push(pair.ref);
        }
        const wc = (srcArg && srcArg.kind === D.V.OBJECT && srcArg.objId)
          ? D.overlayGet(state.heap, srcArg.objId) : null;
        if (wc && ((wc.maybeAbsentEntries && wc.maybeAbsentEntries.size > 0) || D.cellMeta(wc, 'any'))) {
          exact = false;
        }
        return { state, items, exact };
      }
      if (srcArg && srcArg.kind === D.V.CONCRETE && typeof srcArg.value === 'string') {
        for (const ch of Array.from(srcArg.value)) items.push(D.concrete(ch, 'string', loc, srcArg.labels));
      } else if (srcArg && srcArg.kind === D.V.OBJECT && srcArg.objId) {
        const sc = D.overlayGet(state.heap, srcArg.objId);
        if (sc && isArrayCell(srcArg, sc)) {
          const info = inspectArrayCell(sc);
          if (info.exactLen !== null && !D.cellMeta(sc, 'widened')) {
            for (let i = 0; i < info.exactLen; i++) {
              items.push(hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc));
            }
          } else {
            exact = false;
            if (info.joinedElems) items.push(info.joinedElems);
          }
        } else if (sc && (isSetCell(srcArg, sc) || isGeneratorCell(srcArg, sc))) {
          const se = collectSetElements(sc);
          exact = se.exact;
          for (const it of se.items) items.push(it);
        } else if (sc && isMapCell(srcArg, sc)) {
          const me = collectMapEntries(sc, loc);
          exact = !me.hasDynamic && !(sc.maybeAbsentEntries && sc.maybeAbsentEntries.size > 0);
          for (let i = 0; i < me.entries.length; i++) {
            const pair = allocArrayFromValues(ctx, state, instr, 'ifm' + i, [me.entries[i].key, me.entries[i].val], 2, loc);
            state = pair.state;
            items.push(pair.ref);
          }
        } else {
          const customIt = await materializeCustomIterable(ctx, state, instr, srcArg, false, loc);
          if (customIt) {
            state = customIt.state;
            exact = customIt.exact;
            for (const it of customIt.items) items.push(it);
          } else {
            exact = false;
            const reached = collectReachableHeapTaint(state, [srcArg]);
            items.push(D.opaque(reached.chainIds, null, loc, reached.labels));
          }
        }
      } else if (srcArg && srcArg.kind !== D.V.BOTTOM) {
        exact = false;
        const reached = collectReachableHeapTaint(state, [srcArg]);
        items.push(D.opaque(reached.chainIds, srcArg.typeName === 'String' ? 'String' : null, loc, reached.labels));
      }
      return { state, items, exact };
  }

  function allocIteratorCell(ctx, state, instr, tag, items, exact, loc) {
      const itId = siteObjId(ctx, state, instr, tag);
      const itEntries = Object.create(null);
      for (let i = 0; i < items.length; i++) itEntries[String(i)] = items[i];
      const itMeta = Object.create(null);
      itMeta.genCursor = D.concrete(0, 'number', loc);
      if (!exact) itMeta.widened = D.concrete(true, 'boolean', loc);
      const cellObj = {
        kind: 'Iterator',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze(itMeta),
        typeName: 'Iterator',
        origin: loc,
      };
      if (items.length > 0) cellObj.entries = Object.freeze(itEntries);
      state = writeHeapCell(state, itId, Object.freeze(cellObj));
      return { state, value: D.objectRef(itId, 'Iterator', loc) };
  }

  // --- 4a1. Default iterators ---
  // `x[Symbol.iterator]()` of a built-in iterable, and the Array
  // iterator factories `values()` / `keys()` / `entries()`: an Iterator
  // over the elements the heap shows, stepped by `next()` like a
  // generator object.
  async function handleDefaultIterators(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    const isDefault = m === DEFAULT_ITERATOR_METHOD;
    if (!isDefault && m !== 'values' && m !== 'keys' && m !== 'entries') return null;
    const cell = (tv.kind === D.V.OBJECT && tv.objId) ? D.overlayGet(state.heap, tv.objId) : null;
    if (isDefault && cell && isGeneratorCell(tv, cell)) return { state, value: tv };
    let isArr = !!(cell && isArrayCell(tv, cell));
    if (!isArr && cell && cell.kind === 'Proxy') {
      const chain = resolveProxyChain(state, tv, null);
      isArr = chain.targets.some(pt => pt && pt.kind === D.V.OBJECT && pt.objId &&
        isArrayCell(pt, D.overlayGet(state.heap, pt.objId)));
    }
    if (!isDefault && !isArr) return null;
    const col = await collectIterableItems(ctx, state, instr, tv, loc);
    state = col.state;
    let items = col.items;
    if (isArr && (m === 'keys' || m === 'entries')) {
      const out = [];
      for (let i = 0; i < items.length; i++) {
        const idx = col.exact ? D.concrete(i, 'number', loc) : D.interval(0, Infinity, loc, undefined, true);
        if (m === 'keys') { out.push(idx); continue; }
        const pair = allocArrayFromValues(ctx, state, instr, 'aie' + i, [idx, items[i]], 2, loc);
        state = pair.state;
        out.push(pair.ref);
      }
      items = out;
    }
    return allocIteratorCell(ctx, state, instr, 'dit', items, col.exact, loc);
  }

  async function handleGroupBy(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 4a2. Map.groupBy (ES2024) & Iterator.from (ES2025) ---
    const colBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    if (colBuiltin === 'Iterator' && m === 'from') {
      const col = await collectIterableItems(ctx, state, instr, unwrapPromiseValue(effectiveArgs[0]), loc);
      return allocIteratorCell(ctx, col.state, instr, 'itf', col.items, col.exact, loc);
    }
    if (colBuiltin === 'Map' && m === 'groupBy') {
      const itemsArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      const cb = effectiveArgs.length >= 2 ? effectiveArgs[1] : D.concrete(undefined, undefined, loc);
      const isDefNonIterableGb = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return true;
        if (v.kind === D.V.CONCRETE) return typeof v.value !== 'string';
        if (v.kind === D.V.INTERVAL || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return true;
        if (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol')) return true;
        return false;
      };
      const itemVars = itemsArg ? D.disjunctVariants(itemsArg) : [];
      if (itemVars.length === 0 || itemVars.every(isDefNonIterableGb)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const cbVars = cb ? D.disjunctVariants(cb) : [];
      const cbCanBeCallable = cbVars.some(v => v && (isCallableValue(ctx, v) ||
        (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown' || v.typeName === 'Function')) ||
        (v.kind === D.V.OBJECT && v.objId && (() => { const c = D.overlayGet(state.heap, v.objId); return !!(c && c.kind === 'Proxy'); })())));
      if (!cbCanBeCallable) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const mapId = siteObjId(ctx, state, instr, 'mgb');
      const fields = Object.create(null);
      const entries = Object.create(null);
      const meta = Object.create(null);
      const groupBuckets = new Map();
      let dynamicElems = null;
      let iterExact = true;
      const addBucket = (slotKey, kVal, elem) => {
        let b = groupBuckets.get(slotKey);
        if (!b) { b = { kVal, elems: [] }; groupBuckets.set(slotKey, b); }
        b.elems.push(elem);
      };
      const processElem = async (elem, idxVal) => {
        if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
          const r = await invokeCalleeValue(ctx, state, instr, cb, D.concrete(undefined, undefined, loc), [elem, idxVal], loc);
          state = r.state;
          const slot = mapKeyForValue(r.value);
          if (slot) addBucket(slot, r.value, elem);
          else dynamicElems = dynamicElems ? D.join(dynamicElems, elem) : elem;
        } else {
          dynamicElems = dynamicElems ? D.join(dynamicElems, elem) : elem;
        }
      };
      if (itemsArg && itemsArg.kind === D.V.CONCRETE && typeof itemsArg.value === 'string') {
        const chars = Array.from(itemsArg.value);
        for (let i = 0; i < chars.length; i++) {
          let ch = D.withFormula(D.concrete(chars[i], 'string', loc, itemsArg.labels), SMT.mkConst(chars[i]));
          if (itemsArg.assumptionIds && itemsArg.assumptionIds.length > 0) ch = D.withAssumptionIds(ch, itemsArg.assumptionIds);
          await processElem(ch, D.concrete(i, 'number', loc));
        }
      } else if (itemsArg && itemsArg.kind === D.V.OBJECT && itemsArg.objId) {
        const ic = D.overlayGet(state.heap, itemsArg.objId);
        if (ic && isArrayCell(itemsArg, ic)) {
          const info = inspectArrayCell(ic);
          if (info.exactLen !== null) {
            for (let i = 0; i < info.exactLen; i++) {
              const elem = hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc);
              await processElem(elem, D.concrete(i, 'number', loc));
            }
          } else {
            iterExact = false;
            if (info.joinedElems) {
              await processElem(info.joinedElems, D.interval(0, Infinity, loc, undefined, true));
            }
          }
        } else if (ic) {
          const col = await collectIterableItems(ctx, state, instr, itemsArg, loc);
          state = col.state;
          if (!col.exact) iterExact = false;
          if (col.exact) {
            for (let i = 0; i < col.items.length; i++) {
              await processElem(col.items[i], D.concrete(i, 'number', loc));
            }
          } else {
            for (let i = 0; i < col.items.length; i++) {
              await processElem(col.items[i], D.interval(0, Infinity, loc, undefined, true));
            }
          }
        }
      } else if (itemsArg && (itemsArg.kind === D.V.OPAQUE || itemsArg.kind === D.V.TOP || itemsArg.kind === D.V.DISJUNCT)) {
        iterExact = false;
        const elem = (itemsArg.formula && itemsArg.formula.symName && itemsArg.labels && itemsArg.labels.size > 0)
          ? propLookupForVariant(ctx, state, itemsArg, { propName: '0' }, loc)
          : D.opaque(itemsArg.assumptionIds || [], null, loc, itemsArg.labels);
        await processElem(elem, D.interval(0, Infinity, loc, undefined, true));
      }
      let bIdx = 0;
      let joinedKeys = null;
      const bucketExact = iterExact && !dynamicElems;
      for (const [slot, b] of groupBuckets.entries()) {
        const finalElems = dynamicElems ? b.elems.concat([dynamicElems]) : b.elems;
        const arr = allocArrayFromValues(ctx, state, instr, 'mgba' + (bIdx++), finalElems, bucketExact ? finalElems.length : null, loc);
        state = arr.state;
        entries[slot] = arr.ref;
        joinedKeys = joinedKeys ? D.join(joinedKeys, b.kVal) : b.kVal;
      }
      if (joinedKeys) meta.keys = joinedKeys;
      if (dynamicElems) {
        const dArr = allocArrayFromValues(ctx, state, instr, 'mgbd', [dynamicElems], null, loc);
        state = dArr.state;
        meta.any = dArr.ref;
      }
      fields.size = (!iterExact || dynamicElems)
        ? D.interval(iterExact ? groupBuckets.size : 0, Infinity, loc, undefined, true)
        : D.withFormula(D.concrete(groupBuckets.size, 'number', loc), SMT.mkConst(groupBuckets.size));
      const cellObj = {
        kind: 'Map', fields: Object.freeze(fields), typeName: 'Map', origin: loc,
      };
      if (Object.keys(entries).length > 0) cellObj.entries = Object.freeze(entries);
      if (Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
      state = writeHeapCell(state, mapId, Object.freeze(cellObj));
      return { state, value: D.objectRef(mapId, 'Map', loc) };
    }
    return null;
  }

  const isInvalidWeakKeyAtom = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    // ECMA-262 §24.3.3.5 / §27.2.3: a Promise is an ordinary Object and is
    // always valid as a WeakMap/WeakSet key regardless of its resolved value.
    if (v.promiseInner || v.promiseCell || v.typeName === 'Promise') return false;
    if (v.kind === D.V.CONCRETE) return v.value === null || typeof v.value !== 'object';
    if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      return v.values.every(x => x === null || typeof x !== 'object');
    }
    if (v.kind === D.V.OPAQUE) {
      if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt') {
        return true;
      }
      if (v.typeName === 'Symbol' && v.symbolName && v.symbolName.startsWith('for:')) return true;
    }
    return false;
  };
  const weakKeyThrowKind = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return null;
    const vars = D.disjunctVariants(v);
    if (vars.length === 0) return null;
    let anyInvalid = false;
    let allInvalid = true;
    for (let i = 0; i < vars.length; i++) {
      if (isInvalidWeakKeyAtom(vars[i])) anyInvalid = true;
      else allInvalid = false;
    }
    if (!anyInvalid) return null;
    return allInvalid ? 'definite' : 'may';
  };

  async function handleInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    if (tv.kind === D.V.OBJECT && tv.objId) {
      let mCell = D.overlayGet(state.heap, tv.objId);
      if (isMapCell(tv, mCell)) {
        const isWeakMap = mCell.kind === 'WeakMap' || mCell.typeName === 'WeakMap' ||
          (tv && tv.typeName === 'WeakMap');
        const entries = (mCell && mCell.entries) || Object.create(null);
        const anyVal = D.cellMeta(mCell, 'any');
        const keySlotOf = (kv) => isWeakMap ? weakKeyForValue(kv) : mapKeyForValue(kv);
        const rawKeyArg = () => (effectiveArgs.length >= 1
          ? (isWeakMap ? effectiveArgs[0] : unwrapPromiseValue(effectiveArgs[0]))
          : D.concrete(undefined, undefined, loc));
        switch (m) {
          case 'set': {
            const keyVal = rawKeyArg();
            if (isWeakMap) {
              const tk = weakKeyThrowKind(keyVal);
              if (tk === 'definite') {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (tk === 'may') state = D.addPendingThrown(state, D.opaque([], 'TypeError', loc));
            }
            const val = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
            const slot = keySlotOf(keyVal);
            const entryPatch = Object.create(null);
            const metaPatch = Object.create(null);
            let hasEntry = false, hasMeta = false;
            if (slot) {
              entryPatch[slot] = (weak && hasOwn(entries, slot)) ? D.join(entries[slot], val) : val;
              hasEntry = true;
            } else {
              metaPatch.any = anyVal ? D.join(anyVal, val) : val;
              hasMeta = true;
            }
            if (keyVal) {
              const prevKeys = D.cellMeta(mCell, 'keys');
              metaPatch.keys = prevKeys ? D.join(prevKeys, keyVal) : keyVal;
              hasMeta = true;
            }
            const updates = {};
            if (hasEntry) updates.entries = entryPatch;
            if (hasMeta) updates.meta = metaPatch;
            let nc = D.cellPatchMaps(mCell, updates);
            if (!isWeakMap) {
              nc = D.cellWithMap(
                nc, 'fields', 'size',
                computeMapSize(nc.entries, D.cellMeta(nc, 'any'), nc.maybeAbsentEntries, loc)
              );
            }
            state = replaceHeapCell(state, tv.objId, nc, weak);
            return { state, value: tv };
          }
          case 'get': {
            const keyVal = rawKeyArg();
            const undef = D.concrete(undefined, undefined, loc);
            if (isWeakMap && weakKeyThrowKind(keyVal) === 'definite') {
              return { state, value: undef };
            }
            const slot = keySlotOf(keyVal);
            if (slot) {
              if (hasOwn(entries, slot)) {
                let res = entries[slot];
                if (anyVal) res = D.join(res, anyVal);
                if (mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(slot)) {
                  res = D.join(res, undef);
                }
                return { state, value: res };
              }
              if (anyVal) {
                return { state, value: D.join(anyVal, undef) };
              }
              return { state, value: undef };
            }
            const info = collectMapEntries(mCell, loc);
            if (info.joinedVals) {
              return { state, value: D.join(info.joinedVals, undef) };
            }
            return { state, value: undef };
          }
          case 'getOrInsert':
          case 'getOrInsertComputed': {
            const keyVal = rawKeyArg();
            if (isWeakMap) {
              const tk = weakKeyThrowKind(keyVal);
              if (tk === 'definite') {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (tk === 'may') state = D.addPendingThrown(state, D.opaque([], 'TypeError', loc));
            }
            const slot = keySlotOf(keyVal);
            const hasExact = !!(slot && hasOwn(entries, slot));
            const isMaybeAbsent = !!(slot && mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(slot));
            if (hasExact && !weak && !anyVal && !isMaybeAbsent) {
              return { state, value: entries[slot] };
            }
            let insVal;
            if (m === 'getOrInsertComputed') {
              const cb = effectiveArgs[1];
              if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
                const r = await invokeCalleeValue(
                  ctx, state, instr, cb, D.concrete(undefined, undefined, loc),
                  [keyVal || D.concrete(undefined, undefined, loc)], loc
                );
                state = r.state;
                insVal = r.value;
              } else {
                insVal = D.concrete(undefined, undefined, loc);
              }
            } else {
              insVal = effectiveArgs.length >= 2 ? effectiveArgs[1] : D.concrete(undefined, undefined, loc);
            }
            const curCell = D.overlayGet(state.heap, tv.objId) || mCell;
            const curEntries = curCell.entries || Object.create(null);
            const curAny = D.cellMeta(curCell, 'any');
            const entryPatch = Object.create(null);
            const metaPatch = Object.create(null);
            let hasEntry = false, hasMeta = false;
            if (slot) {
              entryPatch[slot] = ((weak || hasOwn(curEntries, slot)) && hasOwn(curEntries, slot))
                ? D.join(curEntries[slot], insVal)
                : insVal;
              hasEntry = true;
            } else {
              metaPatch.any = curAny ? D.join(curAny, insVal) : insVal;
              hasMeta = true;
            }
            if (keyVal) {
              const prevKeys = D.cellMeta(curCell, 'keys');
              metaPatch.keys = prevKeys ? D.join(prevKeys, keyVal) : keyVal;
              hasMeta = true;
            }
            const updates = {};
            if (hasEntry) updates.entries = entryPatch;
            if (hasMeta) updates.meta = metaPatch;
            let nc = D.cellPatchMaps(curCell, updates);
            if (!isWeakMap) {
              nc = D.cellWithMap(
                nc, 'fields', 'size',
                computeMapSize(nc.entries, D.cellMeta(nc, 'any'), nc.maybeAbsentEntries, loc)
              );
            }
            state = replaceHeapCell(state, tv.objId, nc, weak);
            let retVal = insVal;
            if (hasExact) retVal = D.join(entries[slot], retVal);
            if (curAny) retVal = D.join(curAny, retVal);
            return { state, value: retVal };
          }
          case 'has': {
            const keyVal = rawKeyArg();
            if (isWeakMap && weakKeyThrowKind(keyVal) === 'definite') {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
            const slot = keySlotOf(keyVal);
            if (slot && !anyVal) {
              if (!hasOwn(entries, slot)) {
                return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
              }
              if (!(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(slot))) {
                return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
              }
              return { state, value: D.opaque([], 'Boolean', loc) };
            }
            if (!anyVal && !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.size > 0)) {
              const argF = keyVal ? formulaForValue(ctx, keyVal, loc) : null;
              if (argF && argF.expr && !argF.incompatible) {
                const info = collectMapEntries(mCell, loc);
                const allConcreteKeys = info.entries.every(e =>
                  e.key && e.key.kind === D.V.CONCRETE && (typeof e.key.value !== 'object' || e.key.value === null)
                );
                if (allConcreteKeys) {
                  if (info.entries.length === 0) {
                    return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
                  }
                  let disj = null;
                  for (let ei = 0; ei < info.entries.length; ei++) {
                    const eqF = SMT.mkCmp('===', argF, SMT.mkConst(info.entries[ei].key.value));
                    if (!eqF || eqF.incompatible) { disj = null; break; }
                    disj = disj ? SMT.mkOr(disj, eqF) : eqF;
                  }
                  if (disj && !disj.incompatible) {
                    return { state, value: D.withFormula(D.opaque([], 'Boolean', loc), disj) };
                  }
                }
              }
            }
            return { state, value: D.opaque([], 'Boolean', loc) };
          }
          case 'delete': {
            const keyVal = rawKeyArg();
            if (isWeakMap && weakKeyThrowKind(keyVal) === 'definite') {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
            const slot = keySlotOf(keyVal);
            if (slot && hasOwn(entries, slot)) {
              const wasMust = !weak && !anyVal && !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(slot));
              let nc = D.cellDeleteMap(mCell, 'entries', slot);
              if (!isWeakMap) {
                nc = D.cellWithMap(
                  nc, 'fields', 'size',
                  computeMapSize(nc.entries, D.cellMeta(nc, 'any'), nc.maybeAbsentEntries, loc)
                );
              }
              state = replaceHeapCell(state, tv.objId, nc, weak);
              if (wasMust) {
                return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
              }
            } else if (slot && !anyVal && !hasOwn(entries, slot)) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            } else if (!slot) {
              const existingKeys = Object.keys(entries);
              if (existingKeys.length > 0) {
                const allMaybe = D.freezeSet(new Set(existingKeys));
                const fieldUpd = isWeakMap ? null : {
                  fields: { size: D.interval(0, anyVal ? Infinity : existingKeys.length, loc, undefined, true) },
                };
                const nc = D.cellPatchMaps(mCell, fieldUpd, { maybeAbsentEntries: allMaybe });
                state = replaceHeapCell(state, tv.objId, nc, weak);
              }
            }
            return { state, value: D.opaque([], 'Boolean', loc) };
          }
          case 'clear': {
            const updates = {
              entries: null,
              meta: { any: undefined, keys: undefined, widened: undefined },
            };
            if (!isWeakMap) {
              updates.fields = { size: D.withFormula(D.concrete(0, 'number', loc), SMT.mkConst(0)) };
            }
            const nc = D.cellPatchMaps(mCell, updates);
            state = replaceHeapCell(state, tv.objId, nc, weak);
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          case 'values':
          case 'keys':
          case 'entries': {
            const info = collectMapEntries(mCell, loc);
            const out = [];
            for (let i = 0; i < info.entries.length; i++) {
              const e = info.entries[i];
              if (m === 'values') out.push(e.val);
              else if (m === 'keys') out.push(e.key);
              else {
                const pair = allocArrayFromValues(ctx, state, instr, 'me' + i, [e.key, e.val], 2, loc);
                state = pair.state;
                out.push(pair.ref);
              }
            }
            const hasDyn = info.hasDynamic || !!(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.size > 0);
            const res = allocArrayFromValues(ctx, state, instr, 'mv', out, hasDyn ? null : out.length, loc);
            return { state: res.state, value: res.ref };
          }
          case 'forEach': {
            const cb = effectiveArgs[0];
            const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
            if (cb && cb.kind !== D.V.BOTTOM) {
              const info = collectMapEntries(mCell, loc);
              for (let i = 0; i < info.entries.length; i++) {
                const e = info.entries[i];
                const r = await invokeCalleeValue(ctx, state, instr, cb, cbThis, [e.val, e.key, tv], loc);
                state = r.state;
              }
            }
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          default:
            break;
        }
      }

      // --- 4c2. WeakSet instance methods (`add`, `has`, `delete`) ---
      if (isWeakSetCell(tv, mCell)) {
        const entries = (mCell && mCell.entries) || Object.create(null);
        const anyVal = D.cellMeta(mCell, 'any');
        const keyArg = effectiveArgs.length >= 1 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
        switch (m) {
          case 'add': {
            const tk = weakKeyThrowKind(keyArg);
            if (tk === 'definite') {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (tk === 'may') state = D.addPendingThrown(state, D.opaque([], 'TypeError', loc));
            const slot = weakKeyForValue(keyArg);
            let nc;
            if (slot) {
              nc = D.cellPatchMaps(mCell, { entries: { [slot]: D.concrete(true, 'boolean', loc) } });
            } else {
              nc = D.cellWithMeta(mCell, 'any', D.concrete(true, 'boolean', loc));
            }
            state = replaceHeapCell(state, tv.objId, nc, weak);
            return { state, value: tv };
          }
          case 'has': {
            if (weakKeyThrowKind(keyArg) === 'definite') {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
            const slot = weakKeyForValue(keyArg);
            if (slot && !anyVal) {
              if (!hasOwn(entries, slot)) {
                return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
              }
              if (!(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(slot))) {
                return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
              }
            }
            return { state, value: D.opaque([], 'Boolean', loc) };
          }
          case 'delete': {
            if (weakKeyThrowKind(keyArg) === 'definite') {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
            const slot = weakKeyForValue(keyArg);
            if (slot && hasOwn(entries, slot)) {
              const wasMust = !weak && !anyVal && !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(slot));
              const nc = D.cellDeleteMap(mCell, 'entries', slot);
              state = replaceHeapCell(state, tv.objId, nc, weak);
              if (wasMust) {
                return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
              }
            } else if (slot && !anyVal && !hasOwn(entries, slot)) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            } else if (!slot) {
              const existingKeys = Object.keys(entries);
              if (existingKeys.length > 0) {
                const allMaybe = D.freezeSet(new Set(existingKeys));
                const nc = D.cellPatchMaps(mCell, null, { maybeAbsentEntries: allMaybe });
                state = replaceHeapCell(state, tv.objId, nc, weak);
              }
            }
            return { state, value: D.opaque([], 'Boolean', loc) };
          }
          default:
            break;
        }
      }

      // --- 4d. Set instance methods ---
      if (isSetCell(tv, mCell)) {
        switch (m) {
          case 'add': {
            const val = effectiveArgs[0] || D.concrete(undefined, undefined, loc);
            const se = collectSetElements(mCell);
            let nc;
            if (!weak && se.exact) {
              const items = se.items.slice();
              const wasDup = dedupPushSetItem(items, val, loc);
              const entryPatch = Object.create(null);
              if (wasDup) {
                for (let i = 0; i < items.length; i++) {
                  if (items[i] !== se.items[i]) entryPatch[String(i)] = items[i];
                }
              } else {
                entryPatch[String(items.length - 1)] = items[items.length - 1];
              }
              const patch = { fields: { size: computeSetSize(items, true, loc) } };
              if (Object.keys(entryPatch).length > 0) patch.entries = entryPatch;
              nc = D.cellPatchMaps(mCell, patch);
            } else {
              const prevAny = D.cellMeta(mCell, 'any');
              let anyVal = prevAny ? D.join(prevAny, val) : val;
              if (se.joined) anyVal = D.join(anyVal, se.joined);
              nc = D.cellPatchMaps(mCell, {
                entries: null,
                meta: { any: anyVal, widened: D.concrete(true, 'boolean', loc) },
                fields: { size: D.interval(0, Infinity, loc, undefined, true) },
              });
            }
            state = replaceHeapCell(state, tv.objId, nc, weak);
            return { state, value: tv };
          }
          case 'has': {
            const arg = unwrapPromiseValue(effectiveArgs[0]);
            const se = collectSetElements(mCell);
            const allConcretePrim = se.exact && se.items.every(isConcretePrim);
            if (allConcretePrim) {
              if (isConcretePrim(arg)) {
                const av = arg.value;
                const found = se.items.some(it => sameValueZero(it.value, av));
                return { state, value: D.withFormula(D.concrete(found, 'boolean', loc), SMT.mkConst(found)) };
              }
              const argF = arg ? formulaForValue(ctx, arg, loc) : null;
              if (argF && argF.expr && !argF.incompatible) {
                if (se.items.length === 0) {
                  return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
                }
                let disj = null;
                for (let si = 0; si < se.items.length; si++) {
                  const eqF = SMT.mkCmp('===', argF, SMT.mkConst(se.items[si].value));
                  if (!eqF || eqF.incompatible) { disj = null; break; }
                  disj = disj ? SMT.mkOr(disj, eqF) : eqF;
                }
                if (disj && !disj.incompatible) {
                  return { state, value: D.withFormula(D.opaque([], 'Boolean', loc), disj) };
                }
              }
            }
            return { state, value: D.opaque([], 'Boolean', loc) };
          }
          case 'delete': {
            const arg = unwrapPromiseValue(effectiveArgs[0]);
            const se = collectSetElements(mCell);
            if (se.exact && se.items.length === 0) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
            const allConcretePrim = se.exact && se.items.every(isConcretePrim);
            if (allConcretePrim && isConcretePrim(arg)) {
              const av = arg.value;
              const matchIdx = se.items.findIndex(it => sameValueZero(it.value, av));
              if (matchIdx === -1) {
                return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
              }
              const kept = se.items.filter((_, idx) => idx !== matchIdx);
              if (!weak) {
                let entryUpd = null;
                if (kept.length > 0) {
                  entryUpd = Object.create(null);
                  if (mCell.entries) {
                    for (const k in mCell.entries) entryUpd[k] = undefined;
                  }
                  for (let i = 0; i < kept.length; i++) entryUpd[String(i)] = kept[i];
                }
                const nc = D.cellPatchMaps(mCell, {
                  entries: entryUpd,
                  fields: { size: D.withFormula(D.concrete(kept.length, 'number', loc), SMT.mkConst(kept.length)) },
                });
                state = replaceHeapCell(state, tv.objId, nc, false);
                return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
              }
            }
            if (se.items.length > 0 || D.cellMeta(mCell, 'any') || !se.exact) {
              const prevAny = D.cellMeta(mCell, 'any');
              let anyVal = prevAny || null;
              if (se.joined) anyVal = anyVal ? D.join(anyVal, se.joined) : se.joined;
              const metaPatch = { widened: D.concrete(true, 'boolean', loc) };
              if (anyVal) metaPatch.any = anyVal;
              const nc = D.cellPatchMaps(mCell, {
                entries: null,
                meta: metaPatch,
                fields: { size: D.interval(0, Infinity, loc, undefined, true) },
              });
              state = replaceHeapCell(state, tv.objId, nc, weak);
            }
            return { state, value: D.opaque([], 'Boolean', loc) };
          }
          case 'clear': {
            const nc = D.cellPatchMaps(mCell, {
              entries: null,
              meta: { any: undefined, widened: undefined },
              fields: { size: D.withFormula(D.concrete(0, 'number', loc), SMT.mkConst(0)) },
            });
            state = replaceHeapCell(state, tv.objId, nc, weak);
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          case 'values':
          case 'keys':
          case 'entries': {
            const se = collectSetElements(mCell);
            const out = [];
            for (let i = 0; i < se.items.length; i++) {
              if (m === 'entries') {
                const pair = allocArrayFromValues(ctx, state, instr, 'se' + i, [se.items[i], se.items[i]], 2, loc);
                state = pair.state;
                out.push(pair.ref);
              } else {
                out.push(se.items[i]);
              }
            }
            const res = allocArrayFromValues(ctx, state, instr, 'sv', out, se.exact ? out.length : null, loc);
            return { state: res.state, value: res.ref };
          }
          case 'forEach': {
            const cb = effectiveArgs[0];
            const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
            if (cb && cb.kind !== D.V.BOTTOM) {
              const se = collectSetElements(mCell);
              for (let i = 0; i < se.items.length; i++) {
                const r = await invokeCalleeValue(ctx, state, instr, cb, cbThis, [se.items[i], se.items[i], tv], loc);
                state = r.state;
              }
            }
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          case 'union':
          case 'intersection':
          case 'difference':
          case 'symmetricDifference':
          case 'isSubsetOf':
          case 'isSupersetOf':
          case 'isDisjointFrom': {
            const other = unwrapPromiseValue(effectiveArgs[0]);
            const seA = collectSetElements(mCell);
            const otherCell = (other && other.kind === D.V.OBJECT && other.objId)
              ? D.overlayGet(state.heap, other.objId)
              : null;
            const seB = (otherCell && isSetCell(other, otherCell)) ? collectSetElements(otherCell) : null;
            const isExactConcreteSet = (se) => !!(se && se.exact && se.items.every(it =>
              it && it.kind === D.V.CONCRETE && (!it.labels || it.labels.size === 0)));
            const concreteKeys = (se) => {
              const s = new Set();
              for (const it of se.items) s.add((typeof it.value) + ':' + String(it.value));
              return s;
            };
            const concreteKey = (it) => (typeof it.value) + ':' + String(it.value);
            const allocSet = (items, exact, tag) => {
              const sid = siteObjId(ctx, state, instr, tag);
              const sf = Object.create(null);
              const sEntries = Object.create(null);
              const sMeta = Object.create(null);
              if (exact) {
                const deduped = [];
                for (let i = 0; i < items.length; i++) dedupPushSetItem(deduped, items[i], loc);
                for (let i = 0; i < deduped.length; i++) sEntries[String(i)] = deduped[i];
                sf.size = computeSetSize(deduped, true, loc);
              } else {
                let joined = null;
                for (const it of items) joined = joined ? D.join(joined, it) : it;
                if (joined) sMeta.any = joined;
                sMeta.widened = D.concrete(true, 'boolean', loc);
                sf.size = D.interval(0, Infinity, loc, undefined, true);
              }
              const cellObj = { kind: 'Set', fields: Object.freeze(sf), typeName: 'Set', origin: loc };
              if (Object.keys(sEntries).length > 0) cellObj.entries = Object.freeze(sEntries);
              if (Object.keys(sMeta).length > 0) cellObj.meta = Object.freeze(sMeta);
              state = writeHeapCell(state, sid, Object.freeze(cellObj));
              return D.objectRef(sid, 'Set', loc);
            };
            if (m === 'isSubsetOf' || m === 'isSupersetOf' || m === 'isDisjointFrom') {
              if (isExactConcreteSet(seA) && isExactConcreteSet(seB)) {
                const kA = concreteKeys(seA);
                const kB = concreteKeys(seB);
                let ans = true;
                if (m === 'isSubsetOf') {
                  for (const k of kA) { if (!kB.has(k)) { ans = false; break; } }
                } else if (m === 'isSupersetOf') {
                  for (const k of kB) { if (!kA.has(k)) { ans = false; break; } }
                } else {
                  for (const k of kA) { if (kB.has(k)) { ans = false; break; } }
                }
                return { state, value: D.withFormula(D.concrete(ans, 'boolean', loc), SMT.mkConst(ans)) };
              }
              return { state, value: D.opaque([], 'Boolean', loc) };
            }
            if (m === 'intersection') {
              if (isExactConcreteSet(seA) && isExactConcreteSet(seB)) {
                const kB = concreteKeys(seB);
                const kept = seA.items.filter(it => kB.has(concreteKey(it)));
                return { state, value: allocSet(kept, true, 'seti') };
              }
              if (isExactConcreteSet(seB)) {
                return { state, value: allocSet(seB.items, true, 'seti') };
              }
              if (isExactConcreteSet(seA)) {
                return { state, value: allocSet(seA.items, true, 'seti') };
              }
              const combined = seB ? seA.items.concat(seB.items) : seA.items.slice();
              return { state, value: allocSet(combined, false, 'seti') };
            }
            if (m === 'difference') {
              if (seB && isExactConcreteSet(seB)) {
                const kB = concreteKeys(seB);
                const kept = seA.items.filter(it =>
                  !(it && it.kind === D.V.CONCRETE && (!it.labels || it.labels.size === 0) && kB.has(concreteKey(it))));
                return { state, value: allocSet(kept, seA.exact, 'setd') };
              }
              return { state, value: allocSet(seA.items, seA.exact, 'setd') };
            }
            if (m === 'union' || m === 'symmetricDifference') {
              if (m === 'symmetricDifference' && isExactConcreteSet(seA) && isExactConcreteSet(seB)) {
                const kA = concreteKeys(seA);
                const kB = concreteKeys(seB);
                const symItems = seA.items.filter(it => !kB.has(concreteKey(it)))
                  .concat(seB.items.filter(it => !kA.has(concreteKey(it))));
                return { state, value: allocSet(symItems, true, 'sets') };
              }
              if (seB) {
                const exact = seA.exact && seB.exact;
                return { state, value: allocSet(seA.items.concat(seB.items), exact, 'setu') };
              }
              const reached = collectReachableHeapTaint(state, other ? [other] : []);
              const fallback = seA.items.slice();
              if (reached.labels.size > 0) fallback.push(D.opaque(reached.chainIds, null, loc, reached.labels));
              return { state, value: allocSet(fallback, false, 'setu') };
            }
            break;
          }
          default:
            break;
        }
      }

      // --- 4d2. Generator instance methods (`next(arg)`, `return(val)`, `throw(err)`) ---
      if (isGeneratorCell(tv, mCell) && (m === 'next' || m === 'return' || m === 'throw')) {
        const origCursor = D.cellMeta(mCell, 'genCursor');
        const meta = ctx._generatorMeta && tv.objId ? ctx._generatorMeta.get(tv.objId) : null;
        const mergeReRunGen = (updatedGen) => {
          const nextMeta = Object.assign(Object.create(null), updatedGen.meta || null);
          if (origCursor) nextMeta.genCursor = origCursor;
          const out = Object.assign({}, mCell, {
            meta: Object.freeze(nextMeta),
          });
          if (updatedGen.entries) out.entries = updatedGen.entries;
          else delete out.entries;
          return Object.freeze(out);
        };
        if (m === 'next' && effectiveArgs.length > 0 && meta) {
          const passedArg = effectiveArgs[0];
          const isRealArg = !!(passedArg && passedArg.kind !== D.V.BOTTOM &&
            !(passedArg.kind === D.V.CONCRETE && passedArg.value === undefined));
          if (isRealArg) {
            const nextJoined = meta.nextArg ? D.join(meta.nextArg, passedArg) : passedArg;
            if (!meta.nextArg || !D.leq(nextJoined, meta.nextArg, ctx.typeDB)) {
              meta.nextArg = nextJoined;
              const savedNextArg = ctx._currentGeneratorNextArg;
              ctx._currentGeneratorNextArg = nextJoined;
              try {
                const reRes = await invokeUserFunction(
                  ctx, state, instr, meta.callee, meta.calleeFn, meta.thisValue, meta.args, meta.loc
                );
                state = reRes.state;
                if (reRes.value && reRes.value.kind === D.V.OBJECT && reRes.value.objId) {
                  const updatedGen = D.overlayGet(state.heap, reRes.value.objId);
                  if (updatedGen) {
                    mCell = mergeReRunGen(updatedGen);
                    state = replaceHeapCell(state, tv.objId, mCell, weak);
                  }
                }
              } finally {
                ctx._currentGeneratorNextArg = savedNextArg;
              }
            }
          }
        }
        if (m === 'throw') {
          const errArg = effectiveArgs[0] || D.concrete(undefined, undefined, loc);
          if (meta) {
            const savedThrowArg = ctx._currentGeneratorThrowArg;
            ctx._currentGeneratorThrowArg = errArg;
            try {
              const reRes = await invokeUserFunction(
                ctx, state, instr, meta.callee, meta.calleeFn, meta.thisValue, meta.args, meta.loc
              );
              state = reRes.state;
              if (reRes.value && reRes.value.kind === D.V.OBJECT && reRes.value.objId) {
                const updatedGen = D.overlayGet(state.heap, reRes.value.objId);
                if (updatedGen) {
                  mCell = mergeReRunGen(updatedGen);
                  state = replaceHeapCell(state, tv.objId, mCell, weak);
                }
              }
            } finally {
              ctx._currentGeneratorThrowArg = savedThrowArg;
            }
          }
        }
        const se = collectSetElements(mCell);
        if (m === 'return') {
          const retArg = effectiveArgs[0] || D.concrete(undefined, undefined, loc);
          state = replaceHeapCell(state, tv.objId,
            D.cellWithMeta(mCell, 'genCursor', D.concrete(se.items.length + 1, 'number', loc)), weak);
          const resId = siteObjId(ctx, state, instr, 'gnr');
          const resCell = Object.freeze({
            kind: 'object',
            fields: Object.freeze({ value: retArg, done: D.concrete(true, 'boolean', loc) }),
            typeName: null, origin: loc,
          });
          state = writeHeapCell(state, resId, resCell);
          return { state, value: D.objectRef(resId, null, loc) };
        }
        const cursorVal = D.cellMeta(mCell, 'genCursor');
        const genReturn = D.cellMeta(mCell, 'genReturn');
        const genThrown = D.cellMeta(mCell, 'genThrown');
        // A step may run the part of the body that throws — any step up
        // to the one that finishes the generator (where in the body the
        // throw sits relative to the yields is not tracked).
        if (m === 'next' && genThrown &&
            !(se.exact && cursorVal && cursorVal.kind === D.V.CONCRETE &&
              typeof cursorVal.value === 'number' && cursorVal.value > se.items.length)) {
          state = raiseGeneratorThrow(state, mCell);
        }
        const resId = siteObjId(ctx, state, instr, 'gn');
        if (se.exact && cursorVal && cursorVal.kind === D.V.CONCRETE &&
            typeof cursorVal.value === 'number' && Number.isInteger(cursorVal.value)) {
          const idx = cursorVal.value;
          state = replaceHeapCell(state, tv.objId,
            D.cellWithMeta(mCell, 'genCursor', D.concrete(idx + 1, 'number', loc)), weak);
          const isDone = idx >= se.items.length;
          const stepVal = !isDone
            ? se.items[idx]
            : ((idx === se.items.length && genReturn) || D.concrete(undefined, undefined, loc));
          const resCell = Object.freeze({
            kind: 'object',
            fields: Object.freeze({
              value: stepVal,
              done: D.withFormula(D.concrete(isDone, 'boolean', loc), SMT.mkConst(isDone)),
            }),
            typeName: null, origin: loc,
          });
          state = writeHeapCell(state, resId, resCell);
          return { state, value: D.objectRef(resId, null, loc) };
        }
        const resFields = Object.freeze({
          value: se.joined || genReturn || D.concrete(undefined, undefined, loc),
          done: D.opaque([], 'Boolean', loc),
        });
        const resCell = Object.freeze({
          kind: 'object', fields: resFields, typeName: null, origin: loc,
        });
        state = writeHeapCell(state, resId, resCell);
        return { state, value: D.objectRef(resId, null, loc) };
      }

      // --- 4d3. ES2025 Iterator.prototype helper methods ---
      if (isGeneratorCell(tv, mCell) &&
          (m === 'map' || m === 'filter' || m === 'take' || m === 'drop' ||
           m === 'flatMap' || m === 'toArray' || m === 'forEach' ||
           m === 'reduce' || m === 'some' || m === 'every' || m === 'find')) {
        const se = collectSetElements(mCell);
        const curCursorVal = D.cellMeta(mCell, 'genCursor');
        const curCursor = (curCursorVal && curCursorVal.kind === D.V.CONCRETE &&
          typeof curCursorVal.value === 'number') ? curCursorVal.value : 0;
        const remaining = se.exact ? se.items.slice(curCursor) : se.items.slice();
        const allocIter = (vals, isExact, tag) => allocIteratorCell(ctx, state, instr, tag, vals, isExact, loc);
        if (m === 'toArray') {
          const res = allocArrayFromValues(ctx, state, instr, 'ita', remaining, se.exact ? remaining.length : null, loc);
          return { state: res.state, value: res.ref };
        }
        if (m === 'take' || m === 'drop') {
          const nArg = unwrapPromiseValue(effectiveArgs[0]);
          const nVal = (nArg && nArg.kind === D.V.CONCRETE && typeof nArg.value === 'number' && nArg.value >= 0)
            ? Math.trunc(nArg.value) : null;
          if (se.exact && nVal !== null) {
            const sliced = m === 'take' ? remaining.slice(0, nVal) : remaining.slice(nVal);
            return allocIter(sliced, true, 'its');
          }
          return allocIter(remaining, false, 'its');
        }
        const cb = effectiveArgs[0];
        if (m === 'map' || m === 'filter' || m === 'flatMap') {
          const outItems = [];
          let outExact = se.exact;
          for (let i = 0; i < remaining.length; i++) {
            const item = remaining[i];
            if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
              const stepInstr = { _id: instr._id + '_it' + i };
              const r = await invokeCalleeValue(ctx, state, stepInstr, cb, D.concrete(undefined, undefined, loc),
                [item, D.concrete(i, 'number', loc)], loc);
              state = r.state;
              if (m === 'map') {
                outItems.push(r.value);
              } else if (m === 'filter') {
                const tr = D.truthiness(r.value);
                if (tr === true) outItems.push(item);
                else if (tr === null) { outItems.push(item); outExact = false; }
              } else {
                const rv = unwrapPromiseValue(r.value);
                if (rv && rv.kind === D.V.OBJECT && rv.objId) {
                  const rc = D.overlayGet(state.heap, rv.objId);
                  if (rc && isArrayCell(rv, rc)) {
                    const ri = inspectArrayCell(rc);
                    if (ri.exactLen !== null) {
                      for (let j = 0; j < ri.exactLen; j++) {
                        outItems.push(hasOwn(ri.fields, String(j)) ? ri.fields[String(j)] : D.concrete(undefined, undefined, loc));
                      }
                    } else { outExact = false; if (ri.joinedElems) outItems.push(ri.joinedElems); }
                  } else if (rc && (isSetCell(rv, rc) || isGeneratorCell(rv, rc))) {
                    const rse = collectSetElements(rc);
                    if (!rse.exact) outExact = false;
                    for (const x of rse.items) outItems.push(x);
                  } else {
                    const ci = await materializeCustomIterable(ctx, state, instr, rv, false, loc);
                    if (ci) {
                      state = ci.state;
                      if (!ci.exact) outExact = false;
                      for (const x of ci.items) outItems.push(x);
                    } else {
                      outExact = false; outItems.push(rv);
                    }
                  }
                } else {
                  outExact = false;
                  if (rv && rv.kind !== D.V.BOTTOM) outItems.push(rv);
                }
              }
            } else {
              outExact = false;
              outItems.push(item);
            }
          }
          return allocIter(outItems, outExact, 'ith');
        }
        if (m === 'forEach') {
          if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
            for (let i = 0; i < remaining.length; i++) {
              const r = await invokeCalleeValue(ctx, state, instr, cb, D.concrete(undefined, undefined, loc),
                [remaining[i], D.concrete(i, 'number', loc)], loc);
              state = r.state;
            }
          }
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'reduce') {
          let acc = effectiveArgs.length >= 2 ? effectiveArgs[1] : (remaining.length > 0 ? remaining[0] : D.concrete(undefined, undefined, loc));
          const startIdx = effectiveArgs.length >= 2 ? 0 : 1;
          if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
            for (let i = startIdx; i < remaining.length; i++) {
              const r = await invokeCalleeValue(ctx, state, instr, cb, D.concrete(undefined, undefined, loc),
                [acc, remaining[i], D.concrete(i, 'number', loc)], loc);
              state = r.state;
              acc = se.exact ? r.value : D.join(acc, r.value);
            }
          }
          return { state, value: acc };
        }
        if (m === 'some' || m === 'every' || m === 'find') {
          let found = null;
          let definiteHit = false;
          let anyUnknown = !se.exact;
          if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
            for (let i = 0; i < remaining.length; i++) {
              const r = await invokeCalleeValue(ctx, state, instr, cb, D.concrete(undefined, undefined, loc),
                [remaining[i], D.concrete(i, 'number', loc)], loc);
              state = r.state;
              const tr = D.truthiness(r.value);
              if (m === 'find') {
                if (tr === true) { found = found ? D.join(found, remaining[i]) : remaining[i]; definiteHit = true; break; }
                if (tr === null) { found = found ? D.join(found, remaining[i]) : remaining[i]; anyUnknown = true; }
              } else if (m === 'some') {
                if (tr === true) return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
                if (tr === null) anyUnknown = true;
              } else if (m === 'every') {
                if (tr === false) return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
                if (tr === null) anyUnknown = true;
              }
            }
          }
          if (m === 'find') {
            if (definiteHit) return { state, value: found };
            const undef = D.concrete(undefined, undefined, loc);
            return { state, value: found ? D.join(found, undef) : undef };
          }
          if (anyUnknown) return { state, value: D.opaque([], 'Boolean', loc) };
          const defBool = m === 'every';
          return { state, value: D.withFormula(D.concrete(defBool, 'boolean', loc), SMT.mkConst(defBool)) };
        }
      }
    }
    return null;
  }

  return {
    handleDefaultIterators,
    handleGroupBy,
    handleInstances,
  };
}

module.exports = { createCollectionBuiltins };
