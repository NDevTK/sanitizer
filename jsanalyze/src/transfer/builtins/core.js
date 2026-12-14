// transfer/builtins/core.js — Function, Promise, JSON, Math, Number & global builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const { resolveRelativeModulePath } = require('../../ir.js');
const { parseJsonSafe } = require('../../json-safe.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');

function createCoreBuiltins(deps) {
  const {
    ERROR_CTORS, PROMISE_METHODS,
    hasOwn, dbType, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, extractValueFormula, formulaForValue,
    isStringLikeValue, buildConcreteRegExpValue,
    propLookupForVariant, writeHeapCell,
    invokeCalleeValue, expandSpreadArgs, getSpreadTail, withSpreadTail, siteObjId,
    coerceObjectToPrimitive,
    decodeBase64Strict, encodeBase64Latin1, decodeUriSafe,
    promiseBoxFor, promiseResolverValues, withPromiseBox,
    derivedPromiseBox, linkPromisePassThrough, enumerableOwnEntries, promiseResolvedWith,
    isArrayCell, isSetCell, isGeneratorCell,
    collectSetElements, inspectArrayCell, allocArrayFromValues, isCallableValue,
    materializeCustomIterable, resolveProxyChain,
  } = deps;

  // Preserve taint labels and assumptionIds on numeric/boolean conversions
  // while attaching `TF.NUM_ATOM`, so numbers stay inert in HTML/code/CSS/
  // navigation sinks EXCEPT URL host/origin position (decimal IPv4 host)
  // and `tagopen` (`<NaN`, `<true`).
  function wrapNumResult(val, srcArgs) {
    let labels = val && val.labels && val.labels.size > 0 ? val.labels : D.EMPTY_LABELS;
    const ids = val && val.assumptionIds ? val.assumptionIds.slice() : [];
    for (let i = 0; i < srcArgs.length; i++) {
      const a = unwrapPromiseValue(srcArgs[i]);
      if (!a) continue;
      if (a.labels && a.labels.size > 0) labels = mergeLabelSets(labels, a.labels);
      if (a.assumptionIds) for (const id of a.assumptionIds) ids.push(id);
    }
    if (labels.size === 0) return val;
    let out = D.withLabels(val, labels);
    if (ids.length > 0) out = D.withAssumptionIds(out, ids);
    return D.withSanitizedFor(out, TF.NUM_ATOM);
  }

  // --- User code run by JSON ---------------------------------------------------
  //
  // `JSON.parse(text, reviver)` calls `reviver(key, value)` for every
  // value it produced and uses what it returns; `JSON.stringify(value,
  // replacer)` calls `value.toJSON(key)` and `replacer(key, value)` and
  // serialises what they return. All three are user functions: their
  // bodies are walked (sinks fire, captured variables are written, a
  // `throw` propagates to the caller) and their results are part of
  // the output.

  function callableOrNull(ctx, v) {
    const u = unwrapPromiseValue(v);
    return (u && u.kind !== D.V.BOTTOM && (u.kind === D.V.CLOSURE || u.boundCall || isCallableValue(ctx, u))) ? u : null;
  }

  // Runs the reviver over the parsed value. A concrete structure is
  // not replayed entry by entry: the reviver is walked once with a key
  // and a value that stand for any of them (carrying the text's
  // labels), and the result is `parsed` joined with what it returned.
  async function applyJsonReviver(ctx, state, instr, reviver, parsed, textArg, loc) {
    const reached = collectReachableHeapTaint(state, textArg ? [textArg] : []);
    const key = D.opaque(reached.chainIds, 'String', loc, reached.labels);
    let anyValue = D.opaque(reached.chainIds, null, loc, reached.labels);
    if (parsed && parsed.jsonDecoded) anyValue = Object.freeze(Object.assign({}, anyValue, { jsonDecoded: true }));
    const holder = D.opaque(reached.chainIds, 'Object', loc, reached.labels);
    const r = await invokeCalleeValue(ctx, state, instr, reviver, holder, [key, anyValue], loc);
    const got = collectReachableHeapTaint(r.state, r.value ? [r.value] : []);
    const labels = mergeLabelSets(reached.labels, got.labels);
    const ids = reached.chainIds.concat(got.chainIds.filter(id => reached.chainIds.indexOf(id) < 0));
    // What the caller receives is whatever the reviver built: the
    // parsed shape is no longer known, its taint and the reviver's are.
    return { state: r.state, value: D.opaque(ids, null, loc, labels) };
  }

  // Extract an exact ECMA-262 §25.5.2 `PropertyList` (Set<string>) when
  // `JSON.stringify`'s `replacer` argument is an exact Array (or Proxy-wrapped
  // Array) of concrete primitives. Returns `null` whenever the array length or
  // any element is symbolic/unknown so callers fall back soundly.
  async function extractJsonReplacerWhitelist(ctx, state, instr, replacerArg, loc) {
    if (!replacerArg || replacerArg.kind !== D.V.OBJECT || !replacerArg.objId) {
      return { state, whitelist: null };
    }
    const cell = D.overlayGet(state.heap, replacerArg.objId);
    if (!cell) return { state, whitelist: null };
    const collectFromConcreteItems = (items) => {
      const wl = new Set();
      for (let i = 0; i < items.length; i++) {
        const ev = unwrapPromiseValue(items[i]);
        if (!ev || ev.kind !== D.V.CONCRETE) return null;
        if (typeof ev.value === 'string') wl.add(ev.value);
        else if (typeof ev.value === 'number') wl.add(String(ev.value));
      }
      return wl;
    };
    if (isArrayCell(replacerArg, cell)) {
      if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'opaqueSource')) {
        return { state, whitelist: null };
      }
      const info = inspectArrayCell(cell);
      if (info.exactLen === null || info.numKeys.length !== info.exactLen) {
        return { state, whitelist: null };
      }
      const items = [];
      for (let i = 0; i < info.exactLen; i++) items.push(info.fields[String(i)]);
      return { state, whitelist: collectFromConcreteItems(items) };
    }
    if (cell.kind === 'Proxy') {
      const ch = resolveProxyChain(state, replacerArg, null);
      if (ch.revoked || ch.targets.length !== 1) return { state, whitelist: null };
      const pt = ch.targets[0];
      if (!pt || pt.kind !== D.V.OBJECT || !pt.objId) return { state, whitelist: null };
      const ptc = D.overlayGet(state.heap, pt.objId);
      if (!ptc || !isArrayCell(pt, ptc) || D.cellMeta(ptc, 'any') || D.cellMeta(ptc, 'opaqueSource')) {
        return { state, whitelist: null };
      }
      const getChain = resolveProxyChain(state, replacerArg, 'get');
      const readKey = async (k) => {
        let acc = null;
        for (let gi = 0; gi < getChain.traps.length; gi++) {
          const tr = getChain.traps[gi];
          const r = await invokeCalleeValue(
            ctx, state, instr, tr.trap, tr.handler,
            [tr.target, D.concrete(k, 'string', loc), replacerArg], loc
          );
          state = r.state;
          if (r.value && r.value.kind !== D.V.BOTTOM) {
            acc = acc ? D.join(acc, r.value, ctx.typeDB) : r.value;
          }
        }
        for (let ti = 0; ti < getChain.targets.length; ti++) {
          const v = propLookupForVariant(ctx, state, getChain.targets[ti], { propName: k }, loc);
          if (v && v.kind !== D.V.BOTTOM) {
            acc = acc ? D.join(acc, v, ctx.typeDB) : v;
          }
        }
        return acc || D.concrete(undefined, undefined, loc);
      };
      const lenV = await readKey('length');
      if (!lenV || lenV.kind !== D.V.CONCRETE || typeof lenV.value !== 'number' ||
          !Number.isInteger(lenV.value) || lenV.value < 0 || lenV.value > 256) {
        return { state, whitelist: null };
      }
      const items = [];
      for (let i = 0; i < lenV.value; i++) {
        items.push(await readKey(String(i)));
      }
      return { state, whitelist: collectFromConcreteItems(items) };
    }
    return { state, whitelist: null };
  }

  // Strictly iterative reachability taint collector for `JSON.stringify` that
  // respects an optional ECMA-262 `PropertyList` (`propWhitelist`) on non-Array
  // objects (while leaving Array elements unfiltered per §25.5.2.1).
  function collectJsonReachableTaint(state, values, propWhitelist) {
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
      if (cur.resolutionValue) work.push(cur.resolutionValue);
      if (cur.kind === D.V.OBJECT && cur.objId && !visitedCells.has(cur.objId)) {
        visitedCells.add(cur.objId);
        const cell = D.overlayGet(state.heap, cur.objId);
        if (!cell) continue;
        if (cell.kind === 'Array' || cell.kind === 'Arguments' ||
            cell.kind === 'TypedArray' || cell.kind === 'Blob') {
          D.forEachCellValue(cell, (fv, mapName, k) => {
            if (mapName === 'fields' && k === 'length' && cell.kind === 'Array') return;
            if (fv) work.push(fv);
          });
          continue;
        }
        if (cell.kind === 'Proxy') {
          const getChain = resolveProxyChain(state, cur, 'get');
          if (getChain.traps.length > 0) {
            D.forEachCellValue(cell, (fv) => { if (fv) work.push(fv); });
          } else {
            for (let ti = 0; ti < getChain.targets.length; ti++) {
              if (getChain.targets[ti]) work.push(getChain.targets[ti]);
            }
          }
          continue;
        }
        if (propWhitelist) {
          for (const k of propWhitelist) {
            if (cell.fields && hasOwn(cell.fields, k) && cell.fields[k]) work.push(cell.fields[k]);
            if (cell.getters && hasOwn(cell.getters, k) && cell.getters[k]) work.push(cell.getters[k]);
          }
          if (typeof cell.proto === 'string' && !visitedCells.has(cell.proto)) {
            work.push(D.objectRef(cell.proto, null, null));
          }
          if (Array.isArray(cell.protos)) {
            for (let pi = 0; pi < cell.protos.length; pi++) {
              const pid = cell.protos[pi];
              if (typeof pid === 'string' && !visitedCells.has(pid)) {
                work.push(D.objectRef(pid, null, null));
              }
            }
          }
          if (propWhitelist.size > 0) {
            const dyn = D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') || D.cellMeta(cell, 'computedWrite') || null;
            if (dyn) work.push(dyn);
          }
        } else if (cell.kind === 'Object' || cell.kind === 'object') {
          if (cell.fields) {
            for (const k in cell.fields) {
              if (cell.nonEnum && cell.nonEnum.has(k)) continue;
              if (cell.fields[k]) work.push(cell.fields[k]);
            }
          }
          if (cell.getters) {
            for (const k in cell.getters) {
              if (cell.nonEnum && cell.nonEnum.has(k)) continue;
              if (cell.getters[k]) work.push(cell.getters[k]);
            }
          }
          if (cell.meta) {
            for (const k in cell.meta) {
              if (cell.meta[k]) work.push(cell.meta[k]);
            }
          }
        } else {
          D.forEachCellValue(cell, (fv) => { if (fv) work.push(fv); });
        }
      } else if (cur.kind === D.V.OPAQUE && cur.domCell && !visitedCells.has(cur.domCell)) {
        visitedCells.add(cur.domCell);
        const cell = D.overlayGet(state.heap, cur.domCell);
        if (cell) {
          if (propWhitelist) {
            for (const k of propWhitelist) {
              if (cell.fields && hasOwn(cell.fields, k) && cell.fields[k]) work.push(cell.fields[k]);
            }
          } else {
            D.forEachCellValue(cell, (fv) => { if (fv) work.push(fv); });
          }
        }
      }
    }
    return { labels, chainIds };
  }

  // Runs `toJSON` and the replacer for `value` and its own properties.
  // Returns `{ state, ran, labels, chainIds }` — `ran` false when
  // neither exists, in which case the ordinary model applies.
  async function applyJsonStringifyHooks(ctx, state, instr, value, replacer, loc, propWhitelist) {
    let ran = false;
    let labels = D.EMPTY_LABELS;
    const chainIds = [];
    const absorb = (st, v) => {
      const got = collectJsonReachableTaint(st, v ? [v] : [], propWhitelist);
      labels = mergeLabelSets(labels, got.labels);
      for (const id of got.chainIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
    };
    // `isRoot`: the root's own properties are visited one by one below,
    // so the root object itself contributes nothing; a property value
    // contributes everything reachable from what the hooks returned.
    const visit = async (holder, keyVal, v, isRoot) => {
      let cur = v;
      if (cur && cur.kind === D.V.OBJECT && cur.objId) {
        const toJson = callableOrNull(ctx, propLookupForVariant(ctx, state, cur, { propName: 'toJSON' }, loc));
        if (toJson) {
          ran = true;
          const r = await invokeCalleeValue(ctx, state, instr, toJson, cur, [keyVal], loc);
          state = r.state;
          cur = r.value || D.concrete(undefined, undefined, loc);
        }
      }
      if (replacer) {
        ran = true;
        const r = await invokeCalleeValue(ctx, state, instr, replacer, holder, [keyVal, cur], loc);
        state = r.state;
        cur = r.value || D.concrete(undefined, undefined, loc);
      }
      const walkable = isRoot && cur && cur.kind === D.V.OBJECT && cur.objId &&
        D.overlayGet(state.heap, cur.objId);
      if (!walkable) absorb(state, cur);
      return cur;
    };
    const top = await visit(D.opaque([], 'Object', loc), D.concrete('', 'string', loc), value, true);
    for (const tv of D.disjunctVariants(top)) {
      if (!tv || tv.kind !== D.V.OBJECT || !tv.objId) continue;
      const cell = D.overlayGet(state.heap, tv.objId);
      if (!cell) continue;
      let isArr = isArrayCell(tv, cell);
      if (!isArr && cell.kind === 'Proxy') {
        const ch = resolveProxyChain(state, tv, null);
        for (let ci = 0; ci < ch.targets.length; ci++) {
          const pt = ch.targets[ci];
          if (pt && pt.kind === D.V.OBJECT && pt.objId) {
            const ptc = D.overlayGet(state.heap, pt.objId);
            if (isArrayCell(pt, ptc)) { isArr = true; break; }
          }
        }
      }
      if (propWhitelist && !isArr) {
        if (cell.kind === 'Proxy') {
          ran = true;
          const getChain = resolveProxyChain(state, tv, 'get');
          for (const k of propWhitelist) {
            let acc = null;
            for (let gi = 0; gi < getChain.traps.length; gi++) {
              const tr = getChain.traps[gi];
              const r = await invokeCalleeValue(
                ctx, state, instr, tr.trap, tr.handler,
                [tr.target, D.concrete(k, 'string', loc), tv], loc
              );
              state = r.state;
              if (r.value && r.value.kind !== D.V.BOTTOM) {
                acc = acc ? D.join(acc, r.value, ctx.typeDB) : r.value;
              }
            }
            for (let ti = 0; ti < getChain.targets.length; ti++) {
              const pv = propLookupForVariant(ctx, state, getChain.targets[ti], { propName: k }, loc);
              if (pv && pv.kind !== D.V.BOTTOM) {
                acc = acc ? D.join(acc, pv, ctx.typeDB) : pv;
              }
            }
            await visit(tv, D.concrete(k, 'string', loc), acc || D.concrete(undefined, undefined, loc), false);
          }
          continue;
        }
        for (const k of propWhitelist) {
          if (cell.getters && hasOwn(cell.getters, k)) {
            ran = true;
            const gFn = callableOrNull(ctx, cell.getters[k]);
            let gVal = D.concrete(undefined, undefined, loc);
            if (gFn) {
              const r = await invokeCalleeValue(ctx, state, instr, gFn, tv, [], loc);
              state = r.state;
              if (r.value && r.value.kind !== D.V.BOTTOM) gVal = r.value;
            }
            await visit(tv, D.concrete(k, 'string', loc), gVal, false);
          } else {
            const pv = propLookupForVariant(ctx, state, tv, { propName: k }, loc);
            if (pv && pv.kind !== D.V.BOTTOM &&
                !(pv.kind === D.V.CONCRETE && pv.value === undefined &&
                  !(cell.fields && hasOwn(cell.fields, k)))) {
              await visit(tv, D.concrete(k, 'string', loc), pv, false);
            }
          }
        }
        if (propWhitelist.size > 0) {
          const dyn = D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') || D.cellMeta(cell, 'computedWrite') || null;
          if (dyn) absorb(state, dyn);
        }
        continue;
      }
      if (cell.kind === 'Proxy' || (cell.getters && Object.keys(cell.getters).length > 0)) {
        ran = true;
      }
      const own = await enumerableOwnEntries(ctx, state, tv, cell, loc);
      state = own.state;
      for (const ent of own.entries) {
        await visit(tv, D.concrete(ent.key, 'string', loc), ent.value, false);
      }
      if (Array.isArray(own.opaqueSources)) {
        for (const os of own.opaqueSources) absorb(state, os.value);
      }
      const dyn = own.computedWrite || D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') || D.cellMeta(cell, 'computedWrite') || null;
      if (dyn) absorb(state, dyn);
    }
    return { state, ran, labels, chainIds };
  }

  // Queue a reaction on a promise box, once per (call site, callback).
  function addBoxWaiter(list, cb, loc, instr) {
    const key = (instr && instr._id != null ? instr._id : '?') + '|' + D.valueFingerprint(cb);
    for (let i = 0; i < list.length; i++) {
      if (list[i].key === key) { list[i].cb = cb; return; }
    }
    list.push({ key, cb, loc, instr });
  }

  // The promise that `then` / `catch` on a boxed promise returns:
  // `known` (what the synchronous evaluation already produced, if
  // anything) plus a box of its own that later reactions settle.
  // `passFulfil` / `passReject`: the parent's outcome of that kind
  // has no handler here and becomes this promise's outcome.
  function derivedPromise(ctx, parentBox, instr, known, loc, passFulfil, passReject) {
    const dbox = derivedPromiseBox(ctx, parentBox, instr);
    const adopt = (slot, val) => {
      if (!val) return;
      const prev = dbox[slot];
      const next = prev ? D.join(prev, val) : val;
      if (!prev || D.valueFingerprint(next) !== D.valueFingerprint(prev)) {
        dbox[slot] = next;
        ctx._promiseEpoch = (ctx._promiseEpoch || 0) + 1;
      }
    };
    if (passFulfil) {
      linkPromisePassThrough(ctx, parentBox, dbox, 'fulfil');
      adopt('value', parentBox.value);
    }
    if (passReject) {
      linkPromisePassThrough(ctx, parentBox, dbox, 'reject');
      adopt('rejected', parentBox.rejected);
    }
    return withPromiseBox(known, dbox, loc);
  }

  // A value `then` / `catch` / `finally` can call: a user
  // function, a bound function, a native method, or a promise
  // resolver (`p.then(resolve)`).
  function isReactionCallable(v) {
    return !!(v && (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall ||
      v._promiseResolveToken || v._promiseRejectToken));
  }

function deepCloneValue(ctx, state, instr, rootVal, loc, cloneMap) {
    if (!rootVal || rootVal.kind === D.V.BOTTOM) return { state, value: rootVal };
    let curState = state;
    let finalValue = rootVal;
    const stack = [{
      kind: 'clone',
      val: rootVal,
      deliver: (v) => { finalValue = v; },
    }];
    while (stack.length > 0) {
      const fr = stack.pop();
      if (fr.kind === 'clone') {
        const val = fr.val;
        if (!val || val.kind === D.V.BOTTOM) {
          fr.deliver(val);
          continue;
        }
        if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
          const accBox = { acc: null };
          stack.push({
            kind: 'disj_finish',
            accBox,
            deliver: fr.deliver,
          });
          for (let i = val.variants.length - 1; i >= 0; i--) {
            stack.push({
              kind: 'clone',
              val: val.variants[i],
              deliver: (v) => {
                accBox.acc = accBox.acc ? D.join(accBox.acc, v) : v;
              },
            });
          }
          continue;
        }
        if (val.kind !== D.V.OBJECT || !val.objId) {
          fr.deliver(val);
          continue;
        }
        if (cloneMap.has(val.objId)) {
          fr.deliver(cloneMap.get(val.objId));
          continue;
        }
        const origCell = D.overlayGet(curState.heap, val.objId);
        if (!origCell) {
          fr.deliver(val);
          continue;
        }
        const newId = siteObjId(ctx, curState, instr, 'sc_' + cloneMap.size);
        let newRef = D.objectRef(newId, val.typeName || origCell.typeName || null, loc);
        if (val.labels && val.labels.size > 0) newRef = D.withLabels(newRef, val.labels);
        if (val.assumptionIds && val.assumptionIds.length > 0) newRef = D.withAssumptionIds(newRef, val.assumptionIds);
        cloneMap.set(val.objId, newRef);
        const newMaps = Object.create(null);
        for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
          const mapName = D.CELL_VALUE_MAPS[mi];
          if (origCell[mapName]) newMaps[mapName] = Object.create(null);
        }
        if (!newMaps.fields) newMaps.fields = Object.create(null);
        stack.push({
          kind: 'obj_finish',
          origCell,
          newId,
          newRef,
          newMaps,
          deliver: fr.deliver,
        });
        for (let mi = D.CELL_VALUE_MAPS.length - 1; mi >= 0; mi--) {
          const mapName = D.CELL_VALUE_MAPS[mi];
          const srcMap = origCell[mapName];
          if (!srcMap) continue;
          const dstMap = newMaps[mapName];
          const keys = [];
          for (const k in srcMap) keys.push(k);
          for (let i = keys.length - 1; i >= 0; i--) {
            const k = keys[i];
            stack.push({
              kind: 'clone',
              val: srcMap[k],
              deliver: (v) => { dstMap[k] = v; },
            });
          }
        }
      } else if (fr.kind === 'obj_finish') {
        const patch = { origin: loc };
        for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
          const mapName = D.CELL_VALUE_MAPS[mi];
          if (fr.newMaps[mapName]) patch[mapName] = Object.freeze(fr.newMaps[mapName]);
        }
        const newCell = Object.freeze(Object.assign({}, fr.origCell, patch));
        curState = writeHeapCell(curState, fr.newId, newCell);
        fr.deliver(fr.newRef);
      } else if (fr.kind === 'disj_finish') {
        fr.deliver(fr.accBox.acc || D.bottom());
      }
    }
    return { state: curState, value: finalValue };
  }

  // Strictly iterative concrete JSON serializer for acyclic plain Object / Array
  // heap cells containing only concrete primitives. Returns `null` if any field is
  // non-concrete, opaque, dynamic, cyclic, or exceeds bounds.
  function serializeConcreteHeapJson(state, rootVal, propWhitelist) {
    if (!state || !state.heap || !rootVal) return null;
    const active = new Set();
    const stack = [{ kind: 'val', val: rootVal, depth: 0 }];
    const out = [];
    let nodes = 0;
  
    while (stack.length > 0) {
      const item = stack.pop();
      if (item.kind === 'emit') {
        out.push(item.text);
        continue;
      }
      if (item.kind === 'leave') {
        active.delete(item.objId);
        out.push(item.text);
        continue;
      }
      if (++nodes > 256 || item.depth > 16) return null;
      const v = unwrapPromiseValue(item.val);
      if (!v) return null;
      if (v.kind === D.V.CONCRETE) {
        if (v.value === undefined) {
          out.push('null');
          continue;
        }
        if (typeof v.value === 'string' || typeof v.value === 'number' ||
            typeof v.value === 'boolean' || v.value === null) {
          out.push(JSON.stringify(v.value));
          continue;
        }
        return null;
      }
      if (v.kind !== D.V.OBJECT || !v.objId) return null;
      if (active.has(v.objId)) return null;
      const cell = D.overlayGet(state.heap, v.objId);
      if (!cell || !cell.fields) return null;
      if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') ||
          D.cellMeta(cell, 'computedWrite') || D.cellMeta(cell, 'widened') ||
          D.cellMeta(cell, 'urlParamsBacked')) {
        return null;
      }
      if (isArrayCell(v, cell)) {
        const info = inspectArrayCell(cell);
        if (info.exactLen === null || info.numKeys.length !== info.exactLen) return null;
        active.add(v.objId);
        out.push('[');
        stack.push({ kind: 'leave', objId: v.objId, text: ']' });
        for (let i = info.exactLen - 1; i >= 0; i--) {
          const ev = info.fields[String(i)];
          stack.push({ kind: 'val', val: ev || D.concrete(null, 'null', null), depth: item.depth + 1 });
          if (i > 0) stack.push({ kind: 'emit', text: ',' });
        }
        continue;
      }
      if (cell.kind !== 'Object' && cell.kind !== 'object') return null;
      const keys = [];
      if (cell.maybeAbsentFields && cell.maybeAbsentFields.size > 0) return null;
      if (propWhitelist) {
        for (const k of propWhitelist) {
          if (cell.getters && hasOwn(cell.getters, k)) return null;
          if (!hasOwn(cell.fields, k)) {
            if (cell.proto || (Array.isArray(cell.protos) && cell.protos.length > 0)) return null;
            continue;
          }
          const fv = unwrapPromiseValue(cell.fields[k]);
          if (!fv) return null;
          if (fv.kind === D.V.CONCRETE && fv.value === undefined) continue;
          keys.push({ k, fv });
        }
      } else {
        if (cell.getters) {
          for (const _ in cell.getters) return null;
        }
        if (cell.setters) {
          for (const _ in cell.setters) return null;
        }
        for (const k in cell.fields) {
          if (cell.nonEnum && cell.nonEnum.has(k)) continue;
          const fv = unwrapPromiseValue(cell.fields[k]);
          if (!fv) return null;
          if (fv.kind === D.V.CONCRETE && fv.value === undefined) continue;
          keys.push({ k, fv });
        }
      }
      active.add(v.objId);
      out.push('{');
      stack.push({ kind: 'leave', objId: v.objId, text: '}' });
      for (let i = keys.length - 1; i >= 0; i--) {
        stack.push({ kind: 'val', val: keys[i].fv, depth: item.depth + 1 });
        stack.push({ kind: 'emit', text: JSON.stringify(keys[i].k) + ':' });
        if (i > 0) stack.push({ kind: 'emit', text: ',' });
      }
    }
    return out.join('');
  }

  // Strictly iterative materialization of a parsed concrete JSON value into
  // abstract Values and heap cells, preserving taint labels & assumptionIds.
  function materializeJsonValue(ctx, state, instr, root, labels, assumptionIds, loc) {
    let seq = 0;
    const attachMeta = (v) => {
      let out = v;
      if (labels && labels.size > 0) out = D.withLabels(out, labels);
      if (assumptionIds && assumptionIds.length > 0) out = D.withAssumptionIds(out, assumptionIds);
      return out;
    };
    const toLeaf = (val) => {
      if (val === null) return attachMeta(D.concrete(null, 'null', loc));
      if (typeof val === 'string') return attachMeta(D.withFormula(D.concrete(val, 'string', loc), SMT.mkConst(val)));
      if (typeof val === 'number') return attachMeta(D.withFormula(D.concrete(val, 'number', loc), SMT.mkConst(val)));
      if (typeof val === 'boolean') return attachMeta(D.withFormula(D.concrete(val, 'boolean', loc), SMT.mkConst(val)));
      return attachMeta(D.concrete(undefined, undefined, loc));
    };
    if (root === null || typeof root !== 'object') {
      return { state, value: toLeaf(root) };
    }
    const allocShell = (jsVal) => {
      const id = siteObjId(ctx, state, instr, 'jp_' + (seq++));
      const isArr = Array.isArray(jsVal);
      const ref = attachMeta(D.objectRef(id, isArr ? 'Array' : 'Object', loc));
      return { id, isArr, ref };
    };
    const rootShell = allocShell(root);
    const work = [{ jsVal: root, id: rootShell.id, isArr: rootShell.isArr }];
    while (work.length > 0) {
      const item = work.pop();
      const fields = Object.create(null);
      if (item.isArr) {
        fields.length = D.concrete(item.jsVal.length, 'number', loc);
        for (let i = 0; i < item.jsVal.length; i++) {
          const el = item.jsVal[i];
          if (el !== null && typeof el === 'object') {
            const sh = allocShell(el);
            fields[String(i)] = sh.ref;
            work.push({ jsVal: el, id: sh.id, isArr: sh.isArr });
          } else {
            fields[String(i)] = toLeaf(el);
          }
        }
        state = writeHeapCell(state, item.id, Object.freeze({
          kind: 'Array', fields: Object.freeze(fields), typeName: 'Array', origin: loc,
        }));
      } else {
        for (const k in item.jsVal) {
          const el = item.jsVal[k];
          if (el !== null && typeof el === 'object') {
            const sh = allocShell(el);
            fields[k] = sh.ref;
            work.push({ jsVal: el, id: sh.id, isArr: sh.isArr });
          } else {
            fields[k] = toLeaf(el);
          }
        }
        state = writeHeapCell(state, item.id, Object.freeze({
          kind: 'Object', fields: Object.freeze(fields), typeName: 'Object', origin: loc,
        }));
      }
    }
    return { state, value: rootShell.ref };
  }

async function applyBuiltinGlobalCall(ctx, state, instr, callee, thisValue, effectiveArgs, loc) {
    if (callee && callee.kind === D.V.CLOSURE) return null;
    const isWinThis = !thisValue ||
      (thisValue.kind === D.V.CONCRETE && thisValue.value === undefined) ||
      thisValue.typeName === 'Window' ||
      thisValue.globalName === 'window' ||
      thisValue.globalName === 'self' ||
      thisValue.globalName === 'globalThis';
    const gName = TDB.builtinNameOf(ctx.typeDB, callee) || (!thisValue ? instr.calleeName : null);
    const mName = thisValue && isWinThis ? instr.methodName : null;
    const effectiveName = gName || mName;

    if (effectiveName === 'import' && isWinThis) {
      const specArg = unwrapPromiseValue(effectiveArgs[0]);
      if (specArg && specArg.kind === D.V.CONCRETE && typeof specArg.value === 'string' &&
          ctx.module && ctx.module._moduleExports && ctx.module._projectFileSet) {
        const curFile = (loc && loc.file) || ctx.module.name || '';
        const targetFile = resolveRelativeModulePath(curFile, specArg.value, ctx.module._projectFileSet, ctx.module._importMap);
        const depExports = targetFile ? ctx.module._moduleExports.get(targetFile) : null;
        if (depExports) {
          const nsId = siteObjId(ctx, state, instr, 'dimp');
          const nsFields = Object.create(null);
          const topState = ctx._liveTopState || null;
          for (const expName in depExports) {
            const reg = depExports[expName];
            let ev = D.getReg(state, reg);
            if ((!ev || ev.kind === D.V.BOTTOM) && topState) {
              ev = D.getReg(topState, reg);
            }
            if (ev && ev.kind === D.V.OBJECT && ev.typeName === 'ClosureCell' && ev.objId) {
              const cc = D.overlayGet(state.heap, ev.objId) || (topState && D.overlayGet(topState.heap, ev.objId));
              if (cc && cc.fields && cc.fields.v !== undefined) ev = cc.fields.v;
            }
            nsFields[expName] = (ev && ev.kind !== D.V.BOTTOM) ? ev : D.opaque([], null, loc);
          }
          state = writeHeapCell(state, nsId, Object.freeze({
            kind: 'Object', fields: Object.freeze(nsFields), typeName: 'Module', origin: loc,
          }));
          return { state, value: wrapPromiseValue(D.objectRef(nsId, 'Module', loc), loc) };
        }
      }
      const reached = collectReachableHeapTaint(state, specArg ? [specArg] : []);
      return { state, value: D.opaque(reached.chainIds, 'Promise', loc, reached.labels), mayThrow: true };
    }

    if (effectiveName === 'Boolean' && isWinThis) {
      if (effectiveArgs.length === 0) {
        return { state, value: D.concrete(false, 'boolean', loc) };
      }
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      const tr = D.truthiness(arg);
      if (tr !== null) {
        return { state, value: wrapNumResult(D.concrete(tr, 'boolean', loc), [arg]) };
      }
      return { state, value: wrapNumResult(D.opaque([], 'Boolean', loc), [arg]) };
    }
  
    if (effectiveName === 'String' && isWinThis) {
      if (effectiveArgs.length === 0) {
        return { state, value: D.concrete('', 'string', loc) };
      }
      let arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc) };
      }
      if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
        const cr = await coerceObjectToPrimitive(ctx, state, instr, arg, 'string', loc);
        state = cr.state;
        if (cr.value) arg = cr.value;
      }
      if (arg.kind === D.V.CONCRETE) {
        let out = D.withFormula(D.concrete(String(arg.value), 'string', loc, arg.labels), SMT.mkConst(String(arg.value)));
        if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
        if (arg.sanitizedFor && arg.labels && arg.labels.size > 0) out = D.withSanitizedFor(out, arg.sanitizedFor);
        return { state, value: out };
      }
      const reached = collectReachableHeapTaint(state, [arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = extractValueFormula(arg);
      if (argF && argF.expr && argF.stringResult) {
        out = D.withFormula(out, argF);
      }
      if (arg.sanitizedFor && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, arg.sanitizedFor);
      }
      return { state, value: out };
    }

    if (effectiveName === 'Number' && isWinThis) {
      if (effectiveArgs.length === 0) {
        return { state, value: D.withFormula(D.concrete(0, 'number', loc), SMT.mkConst(0)) };
      }
      let arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'Number', loc) };
      }
      if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
        const cr = await coerceObjectToPrimitive(ctx, state, instr, arg, 'number', loc);
        state = cr.state;
        if (cr.value) arg = cr.value;
      }
      if (arg.kind === D.V.CONCRETE) {
        if (typeof arg.value === 'symbol') {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const n = Number(arg.value);
        return { state, value: wrapNumResult(D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n)), [arg]) };
      }
      if (arg.kind === D.V.INTERVAL) {
        return { state, value: wrapNumResult(arg, [arg]) };
      }
      return { state, value: wrapNumResult(D.opaque([], 'Number', loc), [arg]) };
    }

    if ((effectiveName === 'parseInt' || effectiveName === 'parseFloat' ||
         effectiveName === 'isNaN' || effectiveName === 'isFinite') && isWinThis) {
      let arg0 = unwrapPromiseValue(effectiveArgs[0]);
      if (arg0 && (arg0.kind === D.V.OBJECT || arg0.kind === D.V.DISJUNCT)) {
        const hint = (effectiveName === 'parseInt' || effectiveName === 'parseFloat') ? 'string' : 'number';
        const cr = await coerceObjectToPrimitive(ctx, state, instr, arg0, hint, loc);
        state = cr.state;
        if (cr.value) arg0 = cr.value;
      }
      if (effectiveName === 'parseInt') {
        let radArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        if (radArg && (radArg.kind === D.V.OBJECT || radArg.kind === D.V.DISJUNCT)) {
          const rcr = await coerceObjectToPrimitive(ctx, state, instr, radArg, 'number', loc);
          state = rcr.state;
          if (rcr.value) radArg = rcr.value;
        }
        if ((arg0 && arg0.kind === D.V.CONCRETE && typeof arg0.value === 'symbol') ||
            (radArg && radArg.kind === D.V.CONCRETE && (typeof radArg.value === 'symbol' || typeof radArg.value === 'bigint'))) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const srcArgs = radArg ? [arg0, radArg] : [arg0];
        if (arg0 && arg0.kind === D.V.CONCRETE &&
            (!radArg || radArg.kind === D.V.CONCRETE)) {
          const n = radArg ? parseInt(String(arg0.value), Number(radArg.value)) : parseInt(String(arg0.value));
          return { state, value: wrapNumResult(D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n)), srcArgs) };
        }
        return { state, value: wrapNumResult(D.opaque([], 'Number', loc), srcArgs) };
      }
      if (effectiveName === 'parseFloat') {
        if (arg0 && arg0.kind === D.V.CONCRETE && typeof arg0.value === 'symbol') {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (arg0 && arg0.kind === D.V.CONCRETE) {
          const n = parseFloat(String(arg0.value));
          return { state, value: wrapNumResult(D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n)), [arg0]) };
        }
        return { state, value: wrapNumResult(D.opaque([], 'Number', loc), [arg0]) };
      }
      if (effectiveName === 'isNaN') {
        if (arg0 && arg0.kind === D.V.CONCRETE) {
          if (typeof arg0.value === 'symbol' || typeof arg0.value === 'bigint') {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const b = isNaN(arg0.value);
          return { state, value: wrapNumResult(D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b)), [arg0]) };
        }
        if (arg0 && arg0.kind === D.V.INTERVAL) {
          return { state, value: wrapNumResult(D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)), [arg0]) };
        }
        return { state, value: wrapNumResult(D.opaque([], 'Boolean', loc), [arg0]) };
      }
      if (effectiveName === 'isFinite') {
        if (arg0 && arg0.kind === D.V.CONCRETE) {
          if (typeof arg0.value === 'symbol' || typeof arg0.value === 'bigint') {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const b = isFinite(arg0.value);
          return { state, value: wrapNumResult(D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b)), [arg0]) };
        }
        if (arg0 && arg0.kind === D.V.INTERVAL && Number.isFinite(arg0.lo) && Number.isFinite(arg0.hi)) {
          return { state, value: wrapNumResult(D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)), [arg0]) };
        }
        return { state, value: wrapNumResult(D.opaque([], 'Boolean', loc), [arg0]) };
      }
    }
  
    if (effectiveName === 'structuredClone' && isWinThis) {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      return deepCloneValue(ctx, state, instr, arg || D.concrete(undefined, undefined, loc), loc, new Map());
    }
  
    if ((callee && callee.typeName === 'GlobalAtob') || (effectiveName === 'atob' && isWinThis)) {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc) };
      }
      if (arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const decoded = decodeBase64Strict(arg.value);
        if (decoded !== null) {
          let out = D.concrete(decoded, 'string', loc, arg.labels);
          if (arg.assumptionIds && arg.assumptionIds.length > 0) {
            out = D.withAssumptionIds(out, arg.assumptionIds);
          }
          return { state, value: out };
        }
        return { state, threw: true, thrownValue: D.opaque([], 'DOMException', loc) };
      }
      const reached = collectReachableHeapTaint(state, [arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = formulaForValue(ctx, arg, loc);
      if (argF && argF.stringResult) {
        out = D.withFormula(out, SMT.mkApp('js.atob', [argF], { stringResult: true }));
      }
      return { state, value: out, mayThrow: true };
    }
  
    if ((callee && callee.typeName === 'GlobalDecodeURIComponent') ||
        (callee && callee.typeName === 'GlobalDecodeURI') ||
        ((effectiveName === 'decodeURIComponent' || effectiveName === 'decodeURI') && isWinThis)) {
      const isComponent = (callee && callee.typeName === 'GlobalDecodeURIComponent') ||
        effectiveName === 'decodeURIComponent';
      const opName = isComponent ? 'decodeURIComponent' : 'decodeURI';
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      if (arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const decoded = decodeUriSafe(arg.value, isComponent);
        if (decoded !== null) {
          let out = D.concrete(decoded, 'string', loc, arg.labels);
          if (arg.assumptionIds && arg.assumptionIds.length > 0) {
            out = D.withAssumptionIds(out, arg.assumptionIds);
          }
          return { state, value: out };
        }
        return { state, threw: true, thrownValue: D.opaque([], 'URIError', loc) };
      }
      const reached = collectReachableHeapTaint(state, [arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = formulaForValue(ctx, arg, loc);
      if (argF && argF.stringResult) {
        out = D.withFormula(out, SMT.mkApp('js.' + opName, [argF], { stringResult: true }));
      }
      return { state, value: out, mayThrow: true };
    }
  
    if ((callee && callee.typeName === 'GlobalEncodeURIComponent') ||
        (callee && callee.typeName === 'GlobalEncodeURI') ||
        ((effectiveName === 'encodeURIComponent' || effectiveName === 'encodeURI') && isWinThis)) {
      const isComponent = (callee && callee.typeName === 'GlobalEncodeURIComponent') ||
        effectiveName === 'encodeURIComponent';
      const opName = isComponent ? 'encodeURIComponent' : 'encodeURI';
      // Fact bundles of the encoders' output alphabets (src/taint-facts.js).
      const sanList = isComponent ? ['@encodeURIComponent'] : ['@encodeURI'];
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      // Concrete folding: validate UTF-16 surrogates directly (D13).
      if (arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        let hasLoneSurrogate = false;
        const sv = arg.value;
        for (let si = 0; si < sv.length; si++) {
          const cu = sv.charCodeAt(si);
          if (cu >= 0xD800 && cu <= 0xDBFF) {
            if (si + 1 < sv.length) {
              const nextCu = sv.charCodeAt(si + 1);
              if (nextCu >= 0xDC00 && nextCu <= 0xDFFF) { si++; continue; }
            }
            hasLoneSurrogate = true;
            break;
          }
          if (cu >= 0xDC00 && cu <= 0xDFFF) {
            hasLoneSurrogate = true;
            break;
          }
        }
        if (hasLoneSurrogate) {
          return { state, threw: true, thrownValue: D.opaque([], 'URIError', loc) };
        }
        const encoded = isComponent ? encodeURIComponent(sv) : encodeURI(sv);
        let out = D.concrete(encoded, 'string', loc, arg.labels);
        if (arg.assumptionIds && arg.assumptionIds.length > 0) {
          out = D.withAssumptionIds(out, arg.assumptionIds);
        }
        if (arg.labels && arg.labels.size > 0) {
          out = D.withSanitizedFor(out, sanList);
        }
        return { state, value: out };
      }
      const reached = collectReachableHeapTaint(state, [arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      if (reached.labels && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, sanList);
      }
      const argF = formulaForValue(ctx, arg, loc);
      if (argF && argF.stringResult) {
        out = D.withFormula(out, SMT.mkApp('js.' + opName, [argF], { stringResult: true }));
      }
      return { state, value: out, mayThrow: true };
    }
  
    if ((callee && callee.typeName === 'GlobalBtoa') || (effectiveName === 'btoa' && isWinThis)) {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const encoded = encodeBase64Latin1(arg.value);
        if (encoded !== null) {
          let out = D.concrete(encoded, 'string', loc, arg.labels);
          if (arg.assumptionIds && arg.assumptionIds.length > 0) {
            out = D.withAssumptionIds(out, arg.assumptionIds);
          }
          out = D.withSanitizedFor(out, ['@base64']);
          return { state, value: out };
        }
        return { state, threw: true, thrownValue: D.opaque([], 'DOMException', loc) };
      }
      const reached = collectReachableHeapTaint(state, arg ? [arg] : []);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      if (reached.labels && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, ['@base64']);
      }
      return { state, value: out, mayThrow: true };
    }
  
    if (effectiveName === 'RegExp' && isWinThis) {
      const reVal = buildConcreteRegExpValue(effectiveArgs[0], effectiveArgs[1], loc);
      if (reVal) return { state, value: reVal };
      return null;
    }

    // `fetch("data:...")` on a static, untainted literal `data:` URL performs
    // no network I/O and returns hardcoded page data rather than attacker-
    // controlled network bytes. Tainted `data:` URLs fall through to normal
    // taint-propagating TypeDB handling.
    if ((callee && callee.typeName === 'GlobalFetch') || (effectiveName === 'fetch' && isWinThis)) {
      const urlArg = unwrapPromiseValue(effectiveArgs[0]);
      if (urlArg && urlArg.kind === D.V.CONCRETE && typeof urlArg.value === 'string' &&
          /^data:/i.test(urlArg.value.trim()) && (!urlArg.labels || urlArg.labels.size === 0)) {
        const staticResp = Object.freeze(Object.assign(
          {},
          D.opaque([], 'Response', loc),
          { staticDataUrl: true }
        ));
        return { state, value: wrapPromiseValue(staticResp, loc) };
      }
      return null;
    }

    return null;
  }

  async function handleFunctionAndPromise(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 1. Function.prototype.call / apply / bind ---
    let tvCallable = isCallableValue(ctx, tv);
    if (!tvCallable && (m === 'call' || m === 'apply' || m === 'bind') &&
        tv && tv.kind === D.V.OBJECT && tv.objId) {
      const pCell = D.overlayGet(state.heap, tv.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, tv, 'apply');
        if (chain.traps.length > 0 || chain.revoked || chain.targets.some(t => isCallableValue(ctx, t))) {
          tvCallable = true;
        }
      }
    }
    if ((m === 'call' || m === 'apply' || m === 'bind') && tvCallable) {
      const boundThis = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
      if (m === 'bind') {
        const boundArgs = effectiveArgs.slice(1);
        const fnCell = siteObjId(ctx, state, instr, 'bfn');
        const boundVal = Object.freeze(Object.assign(
          {},
          D.opaque(tv.assumptionIds || [], 'Function', loc, tv.labels),
          {
            fnCell,
            // One specific function object: never blended with another
            // bound function when values are joined (see domain.join).
            entityId: 'bfn:' + fnCell,
            boundCall: Object.freeze({
              target: tv,
              thisArg: boundThis,
              args: Object.freeze(boundArgs),
            }),
          }
        ));
        return { state, value: boundVal };
      }
      let callArgs;
      if (m === 'call') {
        callArgs = effectiveArgs.slice(1);
        const st = getSpreadTail(effectiveArgs);
        if (st) {
          withSpreadTail(callArgs, st.tail, Math.max(0, st.tailStart - 1), Math.max(0, st.minLen - 1));
        }
      } else {
        const arrArg = effectiveArgs[1];
        if (!arrArg || (arrArg.kind === D.V.CONCRETE && arrArg.value == null)) {
          callArgs = [];
        } else {
          const exp = await expandSpreadArgs(ctx, state, instr, [arrArg], [0], loc, { arrayLike: true });
          state = exp.state;
          if (exp.threw) return { state, value: D.bottom(), threw: true };
          callArgs = exp.args;
        }
      }
      return await invokeCalleeValue(ctx, state, instr, tv, boundThis, callArgs, loc);
    }

    // --- 2. Promise.prototype.then / catch / finally value chaining ---
    if (PROMISE_METHODS.has(m) && tv.typeName === 'Promise') {
      const db = ctx.typeDB;
      const box = tv._promiseBox || null;
      const curRes = (box && box.value)
        ? (tv.resolutionValue ? D.join(tv.resolutionValue, box.value) : box.value)
        : tv.resolutionValue;
      const curRej = (box && box.rejected)
        ? (tv.rejectionValue ? D.join(tv.rejectionValue, box.rejected) : box.rejected)
        : tv.rejectionValue;
      let resolvedParam = null;
      if (curRes) {
        resolvedParam = curRes;
      } else if (tv.innerType) {
        const validType = db && dbType(db, tv.innerType) ? tv.innerType : null;
        resolvedParam = D.opaque(tv.assumptionIds || [], validType, loc, tv.labels);
        if (tv.formula) resolvedParam = D.withFormula(resolvedParam, tv.formula);
        if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
          resolvedParam = D.withSanitizedFor(resolvedParam, tv.sanitizedFor);
        }
        if (tv.jsonDecoded) {
          resolvedParam = Object.freeze(Object.assign({}, resolvedParam, { jsonDecoded: true }));
        }
      } else if (!curRej) {
        resolvedParam = D.opaque(tv.assumptionIds || [], null, loc, tv.labels);
        if (tv.formula) resolvedParam = D.withFormula(resolvedParam, tv.formula);
        if (tv.sanitizedFor) resolvedParam = D.withSanitizedFor(resolvedParam, tv.sanitizedFor);
      }
      const rejectedParam = curRej || D.opaque([], null, loc);
      if (m === 'finally') {
        const onFinally = effectiveArgs[0];
        if (onFinally && !(onFinally.kind === D.V.CONCRETE && onFinally.value == null)) {
          const hasFinCb = D.disjunctVariants(onFinally).some(v =>
            isReactionCallable(v));
          if (hasFinCb) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx._instrThrew;
            const callSt = D.clearThrows(state);
            ctx._instrThrew = false;
            const res = await invokeCalleeValue(
              ctx, callSt, instr, onFinally, D.concrete(undefined, undefined, loc), [], loc
            );
            const thrown = D.pendingThrown(res.state);
            const defThrew = ctx._instrThrew || D.isDefiniteThrow(res.state);
            ctx._instrThrew = prevFlag;
            const nextSt = D.withThrows(res.state, prevThrows);
            if (thrown) {
              return { state: nextSt, value: defThrew ? wrapPromiseValue(null, loc, thrown) : wrapPromiseValue(curRes, loc, curRej ? D.join(curRej, thrown) : thrown) };
            }
            return { state: nextSt, value: tv };
          }
        }
        return { state, value: tv };
      }
      if (m === 'then') {
        const onFulfilled = effectiveArgs[0];
        const onRejected = effectiveArgs[1];
        const hasFulfillArg = !!(onFulfilled && !(onFulfilled.kind === D.V.CONCRETE && onFulfilled.value == null));
        const hasRejectArg = !!(onRejected && !(onRejected.kind === D.V.CONCRETE && onRejected.value == null));
        if (!hasFulfillArg && !hasRejectArg) {
          return { state, value: tv };
        }
        if (box) {
          if (hasFulfillArg) addBoxWaiter(box.onFulfilled, onFulfilled, loc, instr);
          if (hasRejectArg) addBoxWaiter(box.onRejected, onRejected, loc, instr);
        }
        let outVal = null;
        if (hasFulfillArg && resolvedParam) {
          const hasUserCb = D.disjunctVariants(onFulfilled).some(v =>
            isReactionCallable(v));
          if (hasUserCb) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx._instrThrew;
            const callSt = D.clearThrows(state);
            ctx._instrThrew = false;
            const res = await invokeCalleeValue(
              ctx, callSt, instr, onFulfilled, D.concrete(undefined, undefined, loc),
              [resolvedParam], loc
            );
            const thrown = D.pendingThrown(res.state);
            const defThrew = ctx._instrThrew || D.isDefiniteThrow(res.state);
            ctx._instrThrew = prevFlag;
            const hasThrown = !!thrown;
            const passthroughRej = !hasRejectArg ? curRej : null;
            const combinedRej = (hasThrown && passthroughRej)
              ? D.join(passthroughRej, thrown)
              : (hasThrown ? thrown : passthroughRej);
            outVal = wrapPromiseValue(defThrew ? null : res.value, loc, combinedRej);
            state = D.withThrows(res.state, prevThrows);
          } else {
            const reached = collectReachableHeapTaint(state, [resolvedParam, onFulfilled]);
            outVal = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
            if (!hasRejectArg && curRej) {
              outVal = Object.freeze(Object.assign({}, outVal, { rejectionValue: curRej }));
            }
          }
        } else if (!hasFulfillArg && curRes) {
          outVal = wrapPromiseValue(curRes, loc);
        }
        const canReject = !!(curRej || !curRes || box);
        if (hasRejectArg && canReject) {
          const hasRejCb = D.disjunctVariants(onRejected).some(v =>
            isReactionCallable(v));
          if (hasRejCb) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx._instrThrew;
            const callSt = D.clearThrows(state);
            ctx._instrThrew = false;
            const rjRes = await invokeCalleeValue(
              ctx, callSt, instr, onRejected, D.concrete(undefined, undefined, loc),
              [rejectedParam], loc
            );
            const thrown = D.pendingThrown(rjRes.state);
            const defThrew = ctx._instrThrew || D.isDefiniteThrow(rjRes.state);
            ctx._instrThrew = prevFlag;
            const hasThrown = !!thrown;
            const wrappedRj = wrapPromiseValue(defThrew ? null : rjRes.value, loc, hasThrown ? thrown : null);
            outVal = outVal ? D.join(outVal, wrappedRj) : wrappedRj;
            state = D.withThrows(rjRes.state, prevThrows);
          } else if (curRej) {
            const reached = collectReachableHeapTaint(state, [rejectedParam, onRejected]);
            const w = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
            outVal = outVal ? D.join(outVal, w) : w;
          }
        }
        if (box) {
          // The promise `.then()` returns has its own box: the reactions
          // settle it when they run (now, or later from the fixpoint),
          // and an outcome with no handler passes through unchanged.
          return {
            state,
            value: derivedPromise(ctx, box, instr, outVal, loc, !hasFulfillArg, !hasRejectArg),
          };
        }
        return { state, value: outVal || tv };
      }
      if (m === 'catch') {
        const onRejected = effectiveArgs[0];
        const hasCatchArg = !!(onRejected && !(onRejected.kind === D.V.CONCRETE && onRejected.value == null));
        if (box && hasCatchArg) addBoxWaiter(box.onRejected, onRejected, loc, instr);
        const canReject = !!(curRej || !curRes || box);
        const hasUserCb = canReject && onRejected && D.disjunctVariants(onRejected).some(v =>
          v && (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall));
        if (hasUserCb) {
          const prevThrows = D.getThrows(state);
          const prevFlag = ctx._instrThrew;
          const callSt = D.clearThrows(state);
          ctx._instrThrew = false;
          const res = await invokeCalleeValue(
            ctx, callSt, instr, onRejected, D.concrete(undefined, undefined, loc),
            [rejectedParam], loc
          );
          const thrown = D.pendingThrown(res.state);
          const defThrew = ctx._instrThrew || D.isDefiniteThrow(res.state);
          ctx._instrThrew = prevFlag;
          const hasThrown = !!thrown;
          const caughtVal = wrapPromiseValue(defThrew ? null : res.value, loc, hasThrown ? thrown : null);
          const nextSt = D.withThrows(res.state, prevThrows);
          const caughtOut = curRes ? D.join(wrapPromiseValue(curRes, loc), caughtVal) : caughtVal;
          if (box) {
            return { state: nextSt, value: derivedPromise(ctx, box, instr, caughtOut, loc, true, false) };
          }
          return { state: nextSt, value: caughtOut };
        }
        if (box && hasCatchArg) {
          return {
            state,
            value: derivedPromise(ctx, box, instr, curRes ? wrapPromiseValue(curRes, loc) : null, loc, true, false),
          };
        }
        return { state, value: tv };
      }
    }
    return null;
  }

  async function handleStatics(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    const tvBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    // --- 4z. ES2025 Error.isError(arg) (checks internal [[ErrorData]] without unwrapping Proxy) ---
    if (tvBuiltin === 'Error' && m === 'isError') {
      const arg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.opaque([], 'Boolean', loc) };
      const vars = D.disjunctVariants(arg);
      let acc = null;
      for (let i = 0; i < vars.length; i++) {
        const v = vars[i];
        let b = null;
        if (!v || v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL ||
            v.kind === D.V.STR_PATTERN || v.kind === D.V.ONE_OF ||
            v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
          b = false;
        } else if (v.kind === D.V.OBJECT && v.objId) {
          const c = D.overlayGet(state.heap, v.objId);
          if (c) {
            b = c.kind === 'Error' || c.kind === 'DOMException' ||
              (c.kind !== 'Proxy' && !!(
                (c.typeName && (ERROR_CTORS.has(c.typeName) || c.typeName === 'DOMException')) ||
                (v.typeName && (ERROR_CTORS.has(v.typeName) || v.typeName === 'DOMException'))
              ));
          }
        } else if (v.kind === D.V.OPAQUE && v.typeName) {
          if (ERROR_CTORS.has(v.typeName) || v.typeName === 'DOMException') b = true;
          else if (v.typeName !== 'Object' && v.typeName !== 'unknown' && v.typeName !== 'any') b = false;
        }
        const bv = b !== null
          ? D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b))
          : D.opaque([], 'Boolean', loc);
        acc = acc ? D.join(acc, bv) : bv;
      }
      return { state, value: acc || D.opaque([], 'Boolean', loc) };
    }
    // --- 5. JSON static methods ---
    if (tvBuiltin === 'JSON') {
      if (m === 'stringify') {
        const arg = unwrapPromiseValue(effectiveArgs[0]);
        const replacerArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const spaceArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
        const replacerFn = callableOrNull(ctx, replacerArg);
        const hasCustomReplacer = !!(replacerArg && !(replacerArg.kind === D.V.CONCRETE &&
          (replacerArg.value === null || replacerArg.value === undefined)));
        const hasSpace = !!(spaceArg && !(spaceArg.kind === D.V.CONCRETE &&
          (spaceArg.value === null || spaceArg.value === undefined)));
        let propWhitelist = null;
        if (!replacerFn && hasCustomReplacer) {
          const wlRes = await extractJsonReplacerWhitelist(ctx, state, instr, replacerArg, loc);
          state = wlRes.state;
          propWhitelist = wlRes.whitelist;
        }
        // `toJSON` methods and a replacer function are user code: run
        // them; the text is built from what they return.
        if (arg && arg.kind !== D.V.BOTTOM) {
          const hooks = await applyJsonStringifyHooks(ctx, state, instr, arg, replacerFn, loc, propWhitelist);
          state = hooks.state;
          if (hooks.ran) {
            return { state, value: D.opaque(hooks.chainIds, 'String', loc, hooks.labels) };
          }
        }
        const reached = collectJsonReachableTaint(state, arg ? [arg] : [], propWhitelist);
        const allowConcreteFold = !hasSpace && (!hasCustomReplacer || propWhitelist !== null);
        if (!hasCustomReplacer || propWhitelist !== null) {
          if (!arg || (arg.kind === D.V.CONCRETE && arg.value === undefined) ||
              arg.kind === D.V.CLOSURE || arg.kind === D.V.BOUND_METHOD ||
              (arg.kind === D.V.OPAQUE && arg.typeName === 'Symbol')) {
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          if (arg.kind === D.V.CONCRETE && typeof arg.value === 'bigint') {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
        }
        if (allowConcreteFold && arg && arg.kind === D.V.CONCRETE &&
            (typeof arg.value === 'string' || typeof arg.value === 'number' ||
             typeof arg.value === 'boolean' || arg.value === null)) {
          let out = D.concrete(JSON.stringify(arg.value), 'string', loc, reached.labels);
          if (reached.chainIds.length > 0) out = D.withAssumptionIds(out, reached.chainIds);
          return { state, value: out };
        }
        // Concrete folding for acyclic plain Object / Array graphs with concrete
        // primitive values (so `fetch(url, { body: JSON.stringify({ user: "alice" }) })`
        // exposes its exact JSON body to fetch-trace / Copy cURL and constant checks fold).
        if (allowConcreteFold && arg && arg.kind === D.V.OBJECT && arg.objId) {
          const concreteJson = serializeConcreteHeapJson(state, arg, propWhitelist);
          if (concreteJson !== null) {
            let out = D.concrete(concreteJson, 'string', loc, reached.labels);
            if (reached.chainIds.length > 0) out = D.withAssumptionIds(out, reached.chainIds);
            return { state, value: out };
          }
        }
        // Exact SMT modeling for `JSON.stringify(str)` when the operand is a known
        // string and no custom replacer is given: JSON wraps the string in `"..."`
        // and escapes `\`, `"`, `\n`, `\r` via `(js.jsonStringifyInner X)`.
        // Represented as `(str.++ "\"" (js.jsonStringifyInner X) "\"")` so the
        // JS/HTML context oracles see the surrounding quotes and the two-step
        // decoder solver uses a lightweight exact regex automaton (zero nested
        // `str.replace_all` overhead in Z3).
        let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        if ((!hasCustomReplacer || propWhitelist !== null) && arg && isStringLikeValue(arg)) {
          const argF = formulaForValue(ctx, arg, loc);
          if (argF && argF.stringResult) {
            const innerF = SMT.mkApp('js.jsonStringifyInner', [argF], { stringResult: true });
            const quoted = SMT.mkConcat(SMT.mkConst('"'), SMT.mkConcat(innerF, SMT.mkConst('"')));
            if (quoted && !quoted.incompatible) out = D.withFormula(out, quoted);
          }
        }
        return { state, value: out };
      }
      if (m === 'parse') {
        const arg = unwrapPromiseValue(effectiveArgs[0]);
        const reviver = effectiveArgs.length >= 2 ? callableOrNull(ctx, effectiveArgs[1]) : null;
        if (reviver) {
          // Parse as usual, then let the reviver see (and replace) the values.
          const plain = await handleStatics(ctx, state, instr, tv, [effectiveArgs[0]], loc, weak, m);
          if (!plain || plain.threw) return plain;
          const revived = await applyJsonReviver(ctx, plain.state, instr, reviver, plain.value, arg, loc);
          return { state: revived.state, value: revived.value, mayThrow: !!plain.mayThrow };
        }
        const parseSingleJsonVariant = (curState, v, variantIdx) => {
          const reached = collectReachableHeapTaint(curState, v ? [v] : []);
          if (!v || (v.kind === D.V.CONCRETE && v.value === undefined)) {
            return { state: curState, threw: true, thrownValue: D.opaque([], 'SyntaxError', loc) };
          }
          if (v.kind === D.V.CONCRETE) {
            if (v.value === null) {
              let nv = D.concrete(null, 'null', loc, v.labels);
              if (v.assumptionIds && v.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, v.assumptionIds);
              return { state: curState, value: nv, mayThrow: false };
            }
            if (typeof v.value === 'boolean') {
              let pv = D.withFormula(D.concrete(v.value, 'boolean', loc, v.labels), SMT.mkConst(v.value));
              if (v.assumptionIds && v.assumptionIds.length > 0) pv = D.withAssumptionIds(pv, v.assumptionIds);
              return { state: curState, value: pv, mayThrow: false };
            }
            if (typeof v.value === 'number') {
              if (!Number.isFinite(v.value)) {
                return { state: curState, threw: true, thrownValue: D.opaque([], 'SyntaxError', loc) };
              }
              let pv = D.withFormula(D.concrete(v.value, 'number', loc, v.labels), SMT.mkConst(v.value));
              if (v.assumptionIds && v.assumptionIds.length > 0) pv = D.withAssumptionIds(pv, v.assumptionIds);
              return { state: curState, value: pv, mayThrow: false };
            }
            if (typeof v.value === 'string') {
              const parsed = parseJsonSafe(v.value);
              if (!parsed.ok) {
                return { state: curState, threw: true, thrownValue: D.opaque([], 'SyntaxError', loc) };
              }
              const built = materializeJsonValue(ctx, curState, instr, parsed.value, v.labels, v.assumptionIds, loc, 0);
              return { state: built.state, value: built.value, mayThrow: false };
            }
          }
          // JSON.parse unpacks strings, so do NOT carry sanitizedFor.
          // When parsing a bare symbolic attacker string (e.g. `JSON.parse(ev.data)`),
          // attach its parent formula + `jsonDecoded: true` so downstream field
          // accesses (`d.type === "run"`, `eval(d.code)`) allocate JSON-encoded
          // child symbols and Z3 synthesizes a real JSON string payload!
          // When parsing a derived formula (e.g. `JSON.parse(location.hash.slice(1))`
          // or `JSON.parse(atob(location.hash.slice(1)))`), allocate a virtual
          // `__json_<id>` root recording `jsonSourceExpr` so taint-report solves
          // field constraints first and then solves `(= jsonSourceExpr jsonStr)`.
          let out = D.opaque(reached.chainIds, 'Object', loc, reached.labels);
          if (v && v.formula && v.labels && v.labels.size > 0) {
            const argSymMeta = (v.formula.symName && ctx._symbolTable)
              ? ctx._symbolTable[v.formula.symName]
              : null;
            const isVirtualChild = !!(argSymMeta && argSymMeta.parent && ctx._symbolTable &&
              ctx._symbolTable[argSymMeta.parent] &&
              (ctx._symbolTable[argSymMeta.parent].splitRoot ||
               ctx._symbolTable[argSymMeta.parent].jsonRoot ||
               ctx._symbolTable[argSymMeta.parent].regexRoot));
            if (v.formula.symName && !isVirtualChild) {
              out = Object.freeze(Object.assign({}, D.withFormula(out, v.formula), { jsonDecoded: true }));
            } else if (v.formula.expr) {
              const jsonRootName = '__json_' + instr._id + (variantIdx > 0 ? '_' + variantIdx : '');
              const firstLabel = Array.from(v.labels)[0] || 'url';
              if (!ctx._symbolTable) ctx._symbolTable = Object.create(null);
              ctx._symbolTable[jsonRootName] = {
                name: jsonRootName,
                label: firstLabel,
                delivery: null,
                jsonRoot: true,
                jsonSourceExpr: v.formula.expr,
                jsonSourceSorts: v.formula.sorts || Object.create(null),
                fnId: ctx.currentFn ? ctx.currentFn.id : null,
              };
              const rootSym = SMT.mkSym(jsonRootName, 'String');
              out = Object.freeze(Object.assign({}, D.withFormula(out, rootSym), { jsonDecoded: true }));
            }
          }
          return { state: curState, value: out, mayThrow: true };
        };
        if (arg && arg.kind === D.V.DISJUNCT && Array.isArray(arg.variants) && arg.variants.length > 0) {
          let curState = state;
          const outVariants = [];
          let anyMayThrow = false;
          let anyThrew = false;
          let lastThrown = null;
          let vi = 0;
          for (const v of arg.variants) {
            if (!v || v.kind === D.V.BOTTOM) continue;
            const res = parseSingleJsonVariant(curState, v, vi++);
            curState = res.state;
            if (res.threw) {
              anyThrew = true;
              lastThrown = res.thrownValue;
              continue;
            }
            if (res.mayThrow) anyMayThrow = true;
            if (res.value && res.value.kind !== D.V.BOTTOM) outVariants.push(res.value);
          }
          if (outVariants.length === 0 && anyThrew) {
            return { state: curState, threw: true, thrownValue: lastThrown || D.opaque([], 'SyntaxError', loc) };
          }
          const combined = outVariants.length === 1 ? outVariants[0]
            : (outVariants.length > 1 ? D.disjunct(outVariants, ctx.typeDB) : D.opaque([], 'Object', loc));
          return { state: curState, value: combined, mayThrow: anyMayThrow || anyThrew };
        }
        return parseSingleJsonVariant(state, arg, 0);
      }
    }

    // --- 5b. Math.*, Number.*, and RegExp.escape static methods ---
    if ((tvBuiltin === 'RegExp' || tv.typeName === 'GlobalRegExp') && m === 'escape') {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
        const esc = typeof RegExp.escape === 'function'
          ? RegExp.escape(arg.value)
          : arg.value.replace(/[\\^$.*+?()[\]{}|/]/g, '\\$&');
        let out = D.withFormula(D.concrete(esc, 'string', loc, arg.labels), SMT.mkConst(esc));
        if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
        return { state, value: out };
      }
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value !== 'string') {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const reached = collectReachableHeapTaint(state, arg ? [arg] : []);
      return { state, value: D.opaque(reached.chainIds, 'String', loc, reached.labels) };
    }

    if ((tvBuiltin === 'Math' || tv.typeName === 'GlobalMath') && typeof Math[m] === 'function' && m !== 'random') {
      const allNum = effectiveArgs.every(a => {
        const u = unwrapPromiseValue(a);
        return u && u.kind === D.V.CONCRETE && (typeof u.value === 'number' || typeof u.value === 'string' || typeof u.value === 'boolean');
      });
      if (allNum && effectiveArgs.length > 0) {
        const numArgs = effectiveArgs.map(a => Number(unwrapPromiseValue(a).value));
        const res = Math[m].apply(Math, numArgs);
        return { state, value: wrapNumResult(D.withFormula(D.concrete(res, 'number', loc), SMT.mkConst(res)), effectiveArgs) };
      }
      // Interval folding for monotone/bounding Math.* functions (`floor`, `ceil`, `round`, `trunc`, `abs`, `min`, `max`).
      const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      if (a0 && a0.kind === D.V.INTERVAL) {
        if (m === 'floor' || m === 'ceil' || m === 'round' || m === 'trunc') {
          const lo = Number.isFinite(a0.lo) ? Math[m](a0.lo) : a0.lo;
          const hi = Number.isFinite(a0.hi) ? Math[m](a0.hi) : a0.hi;
          if (lo === hi && Number.isFinite(lo)) {
            return { state, value: wrapNumResult(D.withFormula(D.concrete(lo, 'number', loc), SMT.mkConst(lo)), [a0]) };
          }
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, true), [a0]) };
        }
        if (m === 'abs') {
          const lo = (a0.lo <= 0 && a0.hi >= 0) ? 0 : Math.min(Math.abs(a0.lo), Math.abs(a0.hi));
          const hi = Math.max(Math.abs(a0.lo), Math.abs(a0.hi));
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, a0.isInt !== false), [a0]) };
        }
      }
      if ((m === 'min' || m === 'max') && effectiveArgs.length >= 2) {
        const bounds = [];
        let allBound = true;
        let allInt = true;
        for (let i = 0; i < effectiveArgs.length; i++) {
          const u = unwrapPromiseValue(effectiveArgs[i]);
          if (u && u.kind === D.V.CONCRETE && typeof u.value === 'number' && !Number.isNaN(u.value)) {
            bounds.push({ lo: u.value, hi: u.value });
            if (!Number.isInteger(u.value)) allInt = false;
          } else if (u && u.kind === D.V.INTERVAL) {
            bounds.push({ lo: u.lo, hi: u.hi });
            if (u.isInt === false) allInt = false;
          } else {
            allBound = false;
            break;
          }
        }
        if (allBound && bounds.length >= 2) {
          const lo = m === 'min'
            ? Math.min(...bounds.map(b => b.lo))
            : Math.max(...bounds.map(b => b.lo));
          const hi = m === 'min'
            ? Math.min(...bounds.map(b => b.hi))
            : Math.max(...bounds.map(b => b.hi));
          if (lo === hi && Number.isFinite(lo)) {
            return { state, value: wrapNumResult(D.withFormula(D.concrete(lo, 'number', loc), SMT.mkConst(lo)), effectiveArgs) };
          }
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, allInt), effectiveArgs) };
        }
      }
    }

    if ((tvBuiltin === 'Number' || tv.typeName === 'GlobalNumber') && typeof Number[m] === 'function') {
      const isPred = m === 'isNaN' || m === 'isFinite' || m === 'isInteger' || m === 'isSafeInteger';
      if (isPred) {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        if (a0 && a0.kind === D.V.CONCRETE) {
          const res = Number[m](a0.value);
          return { state, value: wrapNumResult(D.withFormula(D.concrete(res, 'boolean', loc), SMT.mkConst(res)), [a0]) };
        }
        if (a0 && a0.kind === D.V.INTERVAL) {
          let b = null;
          if (m === 'isNaN') b = false;
          else if (m === 'isFinite' && Number.isFinite(a0.lo) && Number.isFinite(a0.hi)) b = true;
          else if (m === 'isInteger' && a0.isInt !== false && Number.isFinite(a0.lo) && Number.isFinite(a0.hi)) b = true;
          else if (m === 'isSafeInteger' && a0.isInt !== false && Number.isSafeInteger(a0.lo) && Number.isSafeInteger(a0.hi)) b = true;
          if (b !== null) {
            return { state, value: wrapNumResult(D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b)), [a0]) };
          }
        }
      }
      const allPrim = effectiveArgs.every(a => {
        const u = unwrapPromiseValue(a);
        return u && u.kind === D.V.CONCRETE && (typeof u.value === 'number' || typeof u.value === 'string' || typeof u.value === 'boolean');
      });
      if (allPrim && effectiveArgs.length > 0) {
        const rawArgs = effectiveArgs.map(a => unwrapPromiseValue(a).value);
        const res = Number[m].apply(Number, rawArgs);
        const typeTag = typeof res === 'boolean' ? 'boolean' : 'number';
        return { state, value: wrapNumResult(D.withFormula(D.concrete(res, typeTag, loc), SMT.mkConst(res)), effectiveArgs) };
      }
    }

    if (tvBuiltin === 'Date') {
      if (m === 'parse') {
        const arg0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        if (arg0 && arg0.kind === D.V.CONCRETE &&
            (typeof arg0.value === 'string' || typeof arg0.value === 'number' || typeof arg0.value === 'boolean')) {
          const ts = Date.parse(String(arg0.value));
          return { state, value: wrapNumResult(D.withFormula(D.concrete(ts, 'number', loc), SMT.mkConst(ts)), [arg0]) };
        }
      }
      if (m === 'UTC' && effectiveArgs.length >= 1) {
        const allNum = effectiveArgs.every(a => {
          const u = unwrapPromiseValue(a);
          return u && u.kind === D.V.CONCRETE && (typeof u.value === 'number' || typeof u.value === 'string' || typeof u.value === 'boolean');
        });
        if (allNum) {
          const numArgs = effectiveArgs.map(a => Number(unwrapPromiseValue(a).value));
          const ts = Date.UTC.apply(Date, numArgs);
          return { state, value: wrapNumResult(D.withFormula(D.concrete(ts, 'number', loc), SMT.mkConst(ts)), effectiveArgs) };
        }
      }
    }

    if (tvBuiltin === 'BigInt' && (m === 'asUintN' || m === 'asIntN')) {
      const bitsArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const valArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      if (bitsArg && bitsArg.kind === D.V.CONCRETE && typeof bitsArg.value === 'number') {
        const b = Number.isNaN(bitsArg.value) ? 0 : Math.trunc(bitsArg.value);
        if (!Number.isFinite(b) || b < 0 || b > 9007199254740991) {
          return { state, threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
        }
        if (valArg && valArg.kind === D.V.CONCRETE && typeof valArg.value === 'bigint' && b <= 0x1fffff) {
          const res = BigInt[m](b, valArg.value);
          return { state, value: wrapNumResult(D.concrete(res, 'bigint', loc), [bitsArg, valArg]) };
        }
      }
    }

    if (tvBuiltin === 'Symbol') {
      if (m === 'for') {
        const arg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        if (arg && arg.kind === D.V.OPAQUE && arg.typeName === 'Symbol') {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (arg && arg.kind === D.V.CONCRETE &&
            (arg.value === null || arg.value === undefined ||
             typeof arg.value === 'string' || typeof arg.value === 'number' ||
             typeof arg.value === 'boolean' || typeof arg.value === 'bigint')) {
          const keyStr = String(arg.value);
          const sym = Object.freeze(Object.assign(
            {},
            D.opaque(arg.assumptionIds || [], 'Symbol', loc, arg.labels),
            { symbolName: 'for:' + keyStr }
          ));
          return { state, value: sym };
        }
        const reached = collectReachableHeapTaint(state, arg ? [arg] : []);
        return { state, value: D.opaque(reached.chainIds, 'Symbol', loc, reached.labels) };
      }
      if (m === 'keyFor') {
        const arg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        if (arg && (arg.kind === D.V.CONCRETE || arg.kind === D.V.INTERVAL ||
            arg.kind === D.V.STR_PATTERN || arg.kind === D.V.OBJECT || arg.kind === D.V.CLOSURE)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (arg && arg.kind === D.V.OPAQUE && arg.typeName === 'Symbol') {
          if (arg.symbolName && arg.symbolName.startsWith('for:')) {
            const keyStr = arg.symbolName.slice(4);
            let out = D.withFormula(D.concrete(keyStr, 'string', loc, arg.labels), SMT.mkConst(keyStr));
            if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
            return { state, value: out };
          }
          if (arg.symbolName && arg.symbolName !== 'any') {
            return { state, value: D.withFormula(D.concrete(undefined, undefined, loc), SMT.mkConst(undefined)) };
          }
          return {
            state,
            value: D.disjunct([
              D.opaque(arg.assumptionIds || [], 'String', loc, arg.labels),
              D.concrete(undefined, undefined, loc),
            ], loc),
          };
        }
      }
    }

    // --- 7. Promise static methods ---
    if (tvBuiltin === 'Promise') {
      if (m === 'resolve') {
        const adopted = await promiseResolvedWith(ctx, state, instr, effectiveArgs[0], loc, 'prthn');
        if (adopted) return adopted;
        return { state, value: wrapPromiseValue(effectiveArgs[0], loc) };
      }
      if (m === 'reject') {
        return {
          state,
          value: wrapPromiseValue(null, loc, effectiveArgs[0] || D.concrete(undefined, undefined, loc)),
        };
      }
      if (m === 'try') {
        const fnArg = effectiveArgs[0];
        const fnArgs = effectiveArgs.slice(1);
        if (!fnArg || fnArg.kind === D.V.BOTTOM) {
          return { state, value: wrapPromiseValue(D.concrete(undefined, undefined, loc), loc) };
        }
        const prevThrows = D.getThrows(state);
        const prevFlag = ctx._instrThrew;
        const callState = D.clearThrows(state);
        ctx._instrThrew = false;
        const res = await invokeCalleeValue(
          ctx, callState, instr, fnArg, D.concrete(undefined, undefined, loc), fnArgs, loc
        );
        const thrown = D.pendingThrown(res.state);
        const defThrew = ctx._instrThrew || D.isDefiniteThrow(res.state);
        ctx._instrThrew = prevFlag;
        const nextState = D.withThrows(res.state, prevThrows);
        const hasThrown = !!thrown;
        const retVal = res.value;
        const hasRet = !defThrew && !!(retVal && retVal.kind !== D.V.BOTTOM);
        if (hasThrown && !hasRet) {
          return { state: nextState, value: wrapPromiseValue(null, loc, thrown) };
        }
        if (!hasThrown && retVal && retVal.typeName === 'Promise') {
          return { state: nextState, value: retVal };
        }
        return {
          state: nextState,
          value: wrapPromiseValue(hasRet ? retVal : null, loc, hasThrown ? thrown : null),
        };
      }
      if (m === 'withResolvers') {
        const resId = siteObjId(ctx, state, instr, 'pwr');
        const box = promiseBoxFor(ctx, resId);
        const { resolveFn, rejectFn } = promiseResolverValues(box, loc);
        const promVal = withPromiseBox(D.opaque([], 'Promise', loc), box, loc);
        const resCell = Object.freeze({
          kind: 'Object',
          fields: Object.freeze({
            promise: promVal,
            resolve: resolveFn,
            reject: rejectFn,
          }),
          typeName: null,
          origin: loc,
        });
        state = writeHeapCell(state, resId, resCell);
        return { state, value: D.objectRef(resId, null, loc) };
      }
      if (m === 'all' || m === 'allSettled' || m === 'race' || m === 'any') {
        const iter = unwrapPromiseValue(effectiveArgs[0]);
        if (iter && iter.kind === D.V.OBJECT && iter.objId) {
          const c = D.overlayGet(state.heap, iter.objId);
          let iterElems = null;
          let iterExact = false;
          if (c && (isArrayCell(iter, c) || c.kind === 'Arguments')) {
            const info = inspectArrayCell(c);
            iterExact = info.exactLen !== null;
            iterElems = [];
            if (iterExact) {
              for (let i = 0; i < info.exactLen; i++) {
                iterElems.push(hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc));
              }
            } else if (info.joinedElems) {
              iterElems.push(info.joinedElems);
            }
          } else if (c && (isSetCell(iter, c) || isGeneratorCell(iter, c))) {
            const se = collectSetElements(c);
            iterExact = se.exact;
            iterElems = se.items.slice();
          } else if (c) {
            const customIt = await materializeCustomIterable(ctx, state, instr, iter, false, loc);
            if (customIt) {
              state = customIt.state;
              iterExact = customIt.exact;
              iterElems = customIt.items.slice();
            }
          }
          if (iterElems !== null) {
            if (m === 'race' || m === 'any') {
              let joined = null;
              for (const ev of iterElems) {
                const u = unwrapPromiseValue(ev);
                joined = joined ? D.join(joined, u) : u;
              }
              return { state, value: wrapPromiseValue(joined || D.concrete(undefined, undefined, loc), loc) };
            }
            const wrapSettled = (rawElem, idx) => {
              if (m !== 'allSettled') return unwrapPromiseValue(rawElem);
              const resolvedV = unwrapPromiseValue(rawElem);
              const rejectedV = rawElem && rawElem.rejectionValue ? rawElem.rejectionValue : null;
              const sf = Object.create(null);
              if (rejectedV && (!rawElem || !rawElem.resolutionValue)) {
                sf.status = D.concrete('rejected', 'string', loc);
                sf.reason = rejectedV;
              } else {
                sf.status = D.concrete('fulfilled', 'string', loc);
                sf.value = resolvedV;
                if (rejectedV) sf.reason = rejectedV;
              }
              const sid = siteObjId(ctx, state, instr, 'ps' + idx);
              const scell = Object.freeze({
                kind: 'Object',
                fields: Object.freeze(sf),
                typeName: null,
                origin: loc,
              });
              state = writeHeapCell(state, sid, scell);
              return D.objectRef(sid, null, loc);
            };
            const outElems = [];
            for (let i = 0; i < iterElems.length; i++) {
              outElems.push(wrapSettled(iterElems[i], i));
            }
            const arr = allocArrayFromValues(ctx, state, instr, 'pa', outElems, iterExact ? outElems.length : null, loc);
            state = arr.state;
            const reached = collectReachableHeapTaint(state, outElems);
            let p = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
            p = Object.freeze(Object.assign({}, p, { resolutionValue: arr.ref }));
            return { state, value: p };
          }
        }
        const reached = collectReachableHeapTaint(state, iter ? [iter] : []);
        return { state, value: D.opaque(reached.chainIds, 'Promise', loc, reached.labels) };
      }
    }
    return null;
  }

  // --- Primitive wrapper prototypes: Number / Boolean / BigInt / String ---
  //
  // Exact folding for pure, locale-independent methods on concrete
  // primitives. Anything this does not decide falls through to the
  // TypeDB descriptor (a typed Opaque that keeps the receiver's
  // labels), so declining here is always sound. Arguments are
  // range-checked up front because these natives throw RangeError
  // and the engine is catch-free.
  const HTML_WRAPPER_METHODS = new Set([
    'anchor', 'big', 'blink', 'bold', 'fixed', 'fontcolor', 'fontsize',
    'italics', 'link', 'small', 'strike', 'sub', 'sup',
  ]);

  function handlePrimitives(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    if (!tv) return null;
    const derive = (val, typeTag, extra) => {
      let labels = tv.labels;
      const ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
      let mixed = false;
      if (extra) {
        for (let i = 0; i < extra.length; i++) {
          const e = extra[i];
          if (!e) continue;
          if (e.labels && e.labels.size > 0) { labels = mergeLabelSets(labels, e.labels); mixed = true; }
          if (e.assumptionIds) for (const id of e.assumptionIds) ids.push(id);
        }
      }
      let out = D.concrete(val, typeTag, loc, labels);
      if (typeof val === 'string' || typeof val === 'number' || typeof val === 'boolean') {
        out = D.withFormula(out, SMT.mkConst(val));
      }
      if (ids.length > 0) out = D.withAssumptionIds(out, ids);
      if (!mixed && tv.sanitizedFor && labels && labels.size > 0) out = D.withSanitizedFor(out, tv.sanitizedFor);
      return { state, value: out };
    };
    const args = effectiveArgs.map(a => unwrapPromiseValue(a));
    const isAbsent = (a) => !a || (a.kind === D.V.CONCRETE && a.value === undefined);
    const intIn = (a, lo, hi) => !!(a && a.kind === D.V.CONCRETE && typeof a.value === 'number' &&
      Number.isInteger(a.value) && a.value >= lo && a.value <= hi);

    // `valueOf` of any primitive-valued abstract value is the value itself.
    if (m === 'valueOf' && (tv.kind === D.V.INTERVAL || tv.kind === D.V.STR_PATTERN || tv.kind === D.V.ONE_OF)) {
      return { state, value: tv };
    }
    if (tv.kind !== D.V.CONCRETE) return null;
    const v = tv.value;

    if (typeof v === 'number') {
      if (m === 'valueOf') return { state, value: tv };
      if (m === 'toString' && (isAbsent(args[0]) || intIn(args[0], 2, 36))) {
        return derive(isAbsent(args[0]) ? v.toString() : v.toString(args[0].value), 'string');
      }
      if (m === 'toFixed' && (isAbsent(args[0]) || intIn(args[0], 0, 100))) {
        return derive(isAbsent(args[0]) ? v.toFixed() : v.toFixed(args[0].value), 'string');
      }
      if (m === 'toExponential' && (isAbsent(args[0]) || intIn(args[0], 0, 100))) {
        return derive(isAbsent(args[0]) ? v.toExponential() : v.toExponential(args[0].value), 'string');
      }
      if (m === 'toPrecision' && (isAbsent(args[0]) || intIn(args[0], 1, 100))) {
        return derive(isAbsent(args[0]) ? v.toPrecision() : v.toPrecision(args[0].value), 'string');
      }
      return null;
    }
    if (typeof v === 'boolean') {
      if (m === 'valueOf') return { state, value: tv };
      if (m === 'toString') return derive(String(v), 'string');
      return null;
    }
    if (typeof v === 'bigint') {
      if (m === 'valueOf') return { state, value: tv };
      if (m === 'toString' && (isAbsent(args[0]) || intIn(args[0], 2, 36))) {
        return derive(isAbsent(args[0]) ? v.toString() : v.toString(args[0].value), 'string');
      }
      return null;
    }
    if (typeof v === 'string') {
      if (m === 'valueOf' || m === 'toString') return { state, value: tv };
      if (m === 'isWellFormed' && typeof v.isWellFormed === 'function') {
        return derive(v.isWellFormed(), 'boolean');
      }
      if (m === 'toWellFormed' && typeof v.toWellFormed === 'function') {
        return derive(v.toWellFormed(), 'string');
      }
      if (HTML_WRAPPER_METHODS.has(m) && typeof v[m] === 'function') {
        const allConc = args.every(a => a && a.kind === D.V.CONCRETE &&
          (typeof a.value === 'string' || typeof a.value === 'number' || a.value === undefined));
        if (allConc && args.length <= 1) {
          const res = args.length === 1 && args[0].value !== undefined ? v[m](args[0].value) : v[m]();
          return derive(res, 'string', args);
        }
      }
      return null;
    }
    return null;
  }

  return {
    deepCloneValue,
    serializeConcreteHeapJson,
    applyBuiltinGlobalCall,
    handleFunctionAndPromise,
    handleStatics,
    handlePrimitives,
  };
}

module.exports = { createCoreBuiltins };
