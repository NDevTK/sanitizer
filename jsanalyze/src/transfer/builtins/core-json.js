// transfer/builtins/core-json.js — JSON.parse, JSON.stringify, reviver/replacer & concrete JSON folding
// Strictly iterative, catch-free JSON builtin transfer handlers.

'use strict';

const { parseJsonSafe } = require('../../json-safe.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const BOUNDS = require('../../bounds.js');
const { REASONS } = require('../../assumptions.js');
const { checkBudget } = require('../../pipeline/context.js');

function createCoreJson(deps, hooks) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, collectReachableHeapTaint,
    formulaForValue, isStringLikeValue, propLookupForVariant, writeHeapCell,
    invokeCalleeValue, siteObjId, enumerableOwnEntries, isArrayCell,
    inspectArrayCell, resolveProxyChain, markMayThrow,
  } = deps;
  const { isSymbolVal, coerceToStringArg, callableOrNull } = hooks;

  // Runs the reviver over the parsed value to a state/value fixpoint so
  // multi-property stateful revivers (running 1+ times across nested keys)
  // converge soundly.
  async function applyJsonReviver(ctx, state, instr, reviver, parsed, textArg, loc) {
    const reached = collectReachableHeapTaint(state, textArg ? [textArg] : []);
    const key = D.opaque(reached.chainIds, 'String', loc, reached.labels);
    const revObjId = siteObjId(ctx, state, instr, 'jrev_o');
    const revArrId = siteObjId(ctx, state, instr, 'jrev_a');
    const revObjRef = D.objectRef(revObjId, 'Object', loc);
    const revArrRef = D.objectRef(revArrId, 'Array', loc);
    const mkJsonPrim = (tn) => {
      let v = D.opaque(reached.chainIds, tn, loc, reached.labels);
      if (parsed && parsed.jsonDecoded) v = Object.freeze(Object.assign({}, v, { jsonDecoded: true }));
      return v;
    };
    const jsonNull = D.concrete(null, 'null', loc, reached.labels);
    const seedElems = D.disjunct([
      mkJsonPrim('String'),
      mkJsonPrim('Number'),
      mkJsonPrim('Boolean'),
      jsonNull,
      revObjRef,
      revArrRef,
    ], loc);
    const initObjMeta = Object.create(null);
    initObjMeta.computedWrite = seedElems;
    initObjMeta.computedWriteKey = key;
    initObjMeta.definedOwnProto = D.concrete(true, 'boolean', loc);
    const initObjCell = Object.freeze({
      kind: 'Object',
      fields: Object.freeze(Object.create(null)),
      meta: Object.freeze(initObjMeta),
      isSummary: true,
      origin: loc,
    });
    const initArrFields = Object.create(null);
    initArrFields.length = D.interval(0, Infinity, loc, undefined, true);
    const initArrMeta = Object.create(null);
    initArrMeta.any = seedElems;
    initArrMeta.widened = D.concrete(true, 'boolean', loc);
    const initArrCell = Object.freeze({
      kind: 'Array',
      fields: Object.freeze(initArrFields),
      meta: Object.freeze(initArrMeta),
      typeName: 'Array',
      isSummary: true,
      origin: loc,
    });
    let curState = writeHeapCell(state, revObjId, initObjCell);
    curState = writeHeapCell(curState, revArrId, initArrCell);
    const holder = D.disjunct([revObjRef, revArrRef], loc);
    // ECMA-262 §25.5.1.1: InternalizeJSONProperty runs bottom-up on every
    // property/element and finally on the root `""`, replacing each property
    // with the reviver's return value.
    const r0 = await invokeCalleeValue(ctx, curState, instr, reviver, holder, [key, seedElems], loc);
    curState = r0.state;
    let rvAcc = r0.value || D.concrete(undefined, undefined, loc);
    const syncRevivedContainers = (st, elemVal) => {
      const nextElem = elemVal && elemVal.kind !== D.V.BOTTOM ? elemVal : D.concrete(undefined, undefined, loc);
      const oc = D.overlayGet(st.heap, revObjId) || initObjCell;
      const ac = D.overlayGet(st.heap, revArrId) || initArrCell;
      let s = writeHeapCell(st, revObjId, D.cellPatchMaps(oc, {
        meta: { computedWrite: nextElem, computedWriteKey: key },
      }));
      s = writeHeapCell(s, revArrId, D.cellPatchMaps(ac, {
        meta: { any: nextElem, widened: D.concrete(true, 'boolean', loc) },
      }));
      return s;
    };
    curState = syncRevivedContainers(curState, rvAcc);
    let iter = 0;
    while (true) {
      if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
      const r = await invokeCalleeValue(ctx, curState, instr, reviver, holder, [key, seedElems], loc);
      const nextRv = iter === 0
        ? D.join(rvAcc, r.value, ctx.typeDB)
        : D.widen(rvAcc, r.value, ctx.typeDB);
      let nextState = iter === 0
        ? D.joinStates(curState, r.state, ctx.typeDB)
        : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
      nextState = syncRevivedContainers(nextState, nextRv);
      const rvConv = D.leq(nextRv, rvAcc, ctx.typeDB);
      const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
      rvAcc = nextRv;
      curState = nextState;
      if (rvConv && stConv) break;
      iter++;
    }
    return { state: curState, value: rvAcc };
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

  // Strictly iterative arbitrary-depth walk for `JSON.stringify` hooks (`toJSON`,
  // `replacer`, getters, Proxy traps) plus cycle & `BigInt` TypeError detection.
  async function applyJsonStringifyHooks(ctx, state, instr, value, replacer, loc, propWhitelist) {
    let ran = false;
    let labels = D.EMPTY_LABELS;
    const chainIds = [];
    let definiteThrow = false;
    let mayThrow = false;
    let topResult = null;
    const absorb = (st, v) => {
      const got = collectJsonReachableTaint(st, v ? [v] : [], propWhitelist);
      labels = mergeLabelSets(labels, got.labels);
      for (const id of got.chainIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
    };
    const active = new Set();
    const expanded = new Set();
    let nodesVisited = 0;

    const runValueHooks = async (holder, keyVal, v) => {
      let cur = v;
      const vars = D.disjunctVariants(cur);
      if (vars.length > 0 && vars.some(x => x && x.kind === D.V.OBJECT && x.objId)) {
        let joined = null;
        let anyToJson = false;
        for (let vi = 0; vi < vars.length; vi++) {
          const xv = vars[vi];
          if (xv && xv.kind === D.V.OBJECT && xv.objId) {
            const toJson = callableOrNull(ctx, propLookupForVariant(ctx, state, xv, { propName: 'toJSON' }, loc));
            if (toJson) {
              ran = true;
              anyToJson = true;
              const r = await invokeCalleeValue(ctx, state, instr, toJson, xv, [keyVal], loc);
              state = r.state;
              const rv = r.value || D.concrete(undefined, undefined, loc);
              joined = joined ? D.join(joined, rv, ctx.typeDB) : rv;
              continue;
            }
          }
          joined = joined ? D.join(joined, xv, ctx.typeDB) : xv;
        }
        if (anyToJson && joined) cur = joined;
      }
      if (replacer) {
        ran = true;
        const r = await invokeCalleeValue(ctx, state, instr, replacer, holder, [keyVal, cur], loc);
        state = r.state;
        cur = r.value || D.concrete(undefined, undefined, loc);
      }
      return cur;
    };

    // ECMA-262 §25.5.2 steps 11-12: the root replacer invocation receives a
    // fresh wrapper object `{ "": value }` as `this` so `this[key]` resolves
    // to the original un-toJSONed root value instead of an untyped opaque read.
    let rootHolder = D.opaque([], 'Object', loc);
    if (replacer) {
      const wrapId = siteObjId(ctx, state, instr, 'jsw');
      const wrapFields = Object.create(null);
      wrapFields[''] = value;
      state = writeHeapCell(state, wrapId, Object.freeze({
        kind: 'Object', fields: Object.freeze(wrapFields), typeName: 'Object', origin: loc,
      }));
      rootHolder = D.objectRef(wrapId, 'Object', loc);
    }
    const stack = [{
      kind: 'visit',
      holder: rootHolder,
      keyVal: D.concrete('', 'string', loc),
      val: value,
      isRoot: true,
      conditional: false,
    }];

    while (stack.length > 0) {
      if (D.isDefiniteThrow(state)) break;
      const fr = stack.pop();
      if (fr.kind === 'leave') {
        active.delete(fr.objId);
        continue;
      }
      if (++nodesVisited > 256) {
        absorb(state, fr.val);
        continue;
      }
      const cur = await runValueHooks(fr.holder, fr.keyVal, fr.val);
      if (D.isDefiniteThrow(state)) break;
      if (fr.isRoot) topResult = cur;
      const curVars = D.disjunctVariants(cur);
      const isMulti = fr.conditional || curVars.length > 1;
      for (let vi = curVars.length - 1; vi >= 0; vi--) {
        const tv = curVars[vi];
        if (!tv || tv.kind === D.V.BOTTOM) continue;
        if ((tv.kind === D.V.CONCRETE && typeof tv.value === 'bigint') ||
            (tv.kind === D.V.OPAQUE && tv.typeName === 'BigInt')) {
          if (isMulti) mayThrow = true;
          else definiteThrow = true;
          continue;
        }
        if (tv.kind !== D.V.OBJECT || !tv.objId) {
          absorb(state, tv);
          continue;
        }
        if (active.has(tv.objId)) {
          if (isMulti) mayThrow = true;
          else definiteThrow = true;
          continue;
        }
        const cell = D.overlayGet(state.heap, tv.objId);
        if (!cell) {
          absorb(state, tv);
          continue;
        }
        if (expanded.has(tv.objId)) {
          absorb(state, tv);
          continue;
        }
        expanded.add(tv.objId);
        active.add(tv.objId);
        stack.push({ kind: 'leave', objId: tv.objId });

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
        const children = [];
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
              children.push({ key: k, val: acc || D.concrete(undefined, undefined, loc), cond: isMulti });
            }
          } else {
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
                children.push({ key: k, val: gVal, cond: isMulti });
              } else {
                const pv = propLookupForVariant(ctx, state, tv, { propName: k }, loc);
                if (pv && pv.kind !== D.V.BOTTOM &&
                    !(pv.kind === D.V.CONCRETE && pv.value === undefined &&
                      !(cell.fields && hasOwn(cell.fields, k)))) {
                  const isAbsent = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(k));
                  children.push({ key: k, val: pv, cond: isMulti || isAbsent });
                }
              }
            }
            if (propWhitelist.size > 0) {
              const dyn = D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') || D.cellMeta(cell, 'computedWrite') || null;
              if (dyn) absorb(state, dyn);
            }
          }
        } else {
          if (cell.kind === 'Proxy' || (cell.getters && Object.keys(cell.getters).length > 0)) {
            ran = true;
          }
          const own = await enumerableOwnEntries(ctx, state, tv, cell, loc);
          state = own.state;
          for (const ent of own.entries) {
            const isAbsent = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(ent.key));
            children.push({ key: ent.key, val: ent.value, cond: isMulti || isAbsent });
          }
          if (Array.isArray(own.opaqueSources)) {
            for (const os of own.opaqueSources) absorb(state, os.value);
          }
          const dyn = own.computedWrite || D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') || D.cellMeta(cell, 'computedWrite') || null;
          if (dyn) absorb(state, dyn);
        }
        for (let ci = children.length - 1; ci >= 0; ci--) {
          stack.push({
            kind: 'visit',
            holder: tv,
            keyVal: D.concrete(children[ci].key, 'string', loc),
            val: children[ci].val,
            isRoot: false,
            conditional: children[ci].cond,
          });
        }
      }
    }
    return { state, ran, labels, chainIds, definiteThrow, mayThrow, topResult };
  }

  // Strictly iterative concrete JSON serializer for acyclic plain Object / Array
  // heap cells containing only concrete primitives. Returns `null` if any field is
  // non-concrete, opaque, dynamic, cyclic, or exceeds bounds.
  function serializeConcreteHeapJson(state, rootVal, propWhitelist, ctx, loc) {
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
      if (++nodes > BOUNDS.CONCRETE_JSON_NODE_LIMIT) {
        BOUNDS.bounded(
          ctx, REASONS.UNSOLVABLE_MATH, 'CONCRETE_JSON_NODE_LIMIT',
          'JSON.stringify concrete fold exceeded CONCRETE_JSON_NODE_LIMIT (' +
            BOUNDS.CONCRETE_JSON_NODE_LIMIT + ') — result treated as symbolic String (taint preserved)',
          loc
        );
        return null;
      }
      if (item.depth > BOUNDS.CONCRETE_JSON_DEPTH_LIMIT) {
        BOUNDS.bounded(
          ctx, REASONS.UNSOLVABLE_MATH, 'CONCRETE_JSON_DEPTH_LIMIT',
          'JSON.stringify concrete fold exceeded CONCRETE_JSON_DEPTH_LIMIT (' +
            BOUNDS.CONCRETE_JSON_DEPTH_LIMIT + ') — result treated as symbolic String (taint preserved)',
          loc
        );
        return null;
      }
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

  // Per ECMA-262 §25.5.2.1 (SerializeJSONProperty), an object property is
  // guaranteed not to be omitted iff every variant is a JSON-serializable
  // primitive (string/number/boolean/null) or a plain non-callable Object/Array.
  function isDefinitelyJsonPresent(state, rawVal) {
    const v = unwrapPromiseValue(rawVal);
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vars = D.disjunctVariants(v);
    if (vars.length === 0) return false;
    for (let i = 0; i < vars.length; i++) {
      const vv = vars[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE) {
        if (typeof vv.value === 'string' || typeof vv.value === 'number' ||
            typeof vv.value === 'boolean' || vv.value === null) continue;
        return false;
      }
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
        let allOk = true;
        for (let oi = 0; oi < vv.values.length; oi++) {
          const ov = vv.values[oi];
          if (!(typeof ov === 'string' || typeof ov === 'number' || typeof ov === 'boolean' || ov === null)) {
            allOk = false;
            break;
          }
        }
        if (allOk) continue;
        return false;
      }
      if (vv.kind === D.V.OPAQUE) {
        if (vv.typeName === 'String' || vv.typeName === 'Number' || vv.typeName === 'Boolean') continue;
        return false;
      }
      if (vv.kind === D.V.OBJECT && vv.objId) {
        const c = D.overlayGet(state.heap, vv.objId);
        if (c && (c.kind === 'Object' || c.kind === 'object' || isArrayCell(vv, c))) continue;
        return false;
      }
      return false;
    }
    return true;
  }

  function isDefinitelyJsonString(rawVal) {
    const v = unwrapPromiseValue(rawVal);
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vars = D.disjunctVariants(v);
    if (vars.length === 0) return false;
    for (let i = 0; i < vars.length; i++) {
      const vv = vars[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
      if (vv.kind === D.V.STR_PATTERN) continue;
      if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') continue;
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
          vv.values.every(ov => typeof ov === 'string')) continue;
      return false;
    }
    return true;
  }

  // Strictly iterative pattern serializer for `JSON.stringify(obj)` when one
  // or more nested fields are dynamic/tainted. Emits a sound `strPattern`
  // (`{ prefix, suffix, contains?, exactParts }`) preserving concrete keys,
  // quotes around known String slots, and constant sibling fields.
  function serializePatternHeapJson(state, rootVal, propWhitelist, ctx, loc) {
    const parts = [];
    const pushLit = (s) => {
      if (!s) return;
      if (parts.length > 0 && typeof parts[parts.length - 1] === 'string') {
        parts[parts.length - 1] += s;
      } else {
        parts.push(s);
      }
    };
    const pushHole = () => {
      if (parts.length === 0 || parts[parts.length - 1] !== null) {
        parts.push(null);
      }
    };
    const active = new Set();
    let visited = 0;
    const stack = [{ kind: 'val', val: rootVal, depth: 0 }];
    while (stack.length > 0) {
      const item = stack.pop();
      if (item.kind === 'emit') { pushLit(item.text); continue; }
      if (item.kind === 'hole') { pushHole(); continue; }
      if (item.kind === 'leave') { active.delete(item.objId); pushLit(item.text); continue; }
      visited++;
      if (visited > BOUNDS.CONCRETE_JSON_NODES_LIMIT) {
        BOUNDS.bounded(
          ctx, REASONS.UNSOLVABLE_MATH, 'CONCRETE_JSON_NODES_LIMIT',
          'JSON.stringify pattern fold exceeded CONCRETE_JSON_NODES_LIMIT (' +
            BOUNDS.CONCRETE_JSON_NODES_LIMIT + ') — falling back to plain opaque String',
          loc
        );
        return null;
      }
      if (item.depth > BOUNDS.CONCRETE_JSON_DEPTH_LIMIT) {
        BOUNDS.bounded(
          ctx, REASONS.UNSOLVABLE_MATH, 'CONCRETE_JSON_DEPTH_LIMIT',
          'JSON.stringify pattern fold exceeded CONCRETE_JSON_DEPTH_LIMIT (' +
            BOUNDS.CONCRETE_JSON_DEPTH_LIMIT + ') — falling back to plain opaque String',
          loc
        );
        return null;
      }
      const v = unwrapPromiseValue(item.val);
      if (!v || v.kind === D.V.BOTTOM) { pushHole(); continue; }
      if (v.kind === D.V.CONCRETE) {
        if (v.value === undefined) { pushLit('null'); continue; }
        if (typeof v.value === 'string' || typeof v.value === 'number' ||
            typeof v.value === 'boolean' || v.value === null) {
          pushLit(JSON.stringify(v.value));
          continue;
        }
        return null;
      }
      if (v.kind !== D.V.OBJECT || !v.objId) {
        if (isDefinitelyJsonString(v)) {
          pushLit('"');
          pushHole();
          pushLit('"');
        } else {
          pushHole();
        }
        continue;
      }
      if (active.has(v.objId)) return null;
      const cell = D.overlayGet(state.heap, v.objId);
      if (!cell || !cell.fields) { pushHole(); continue; }
      if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any') ||
          D.cellMeta(cell, 'computedWrite') || D.cellMeta(cell, 'widened') ||
          D.cellMeta(cell, 'urlParamsBacked')) {
        if (item.depth === 0) return null;
        pushHole();
        continue;
      }
      if (isArrayCell(v, cell)) {
        const info = inspectArrayCell(cell);
        if (info.exactLen === null || info.numKeys.length !== info.exactLen) {
          pushLit('[');
          pushHole();
          pushLit(']');
          continue;
        }
        active.add(v.objId);
        pushLit('[');
        stack.push({ kind: 'leave', objId: v.objId, text: ']' });
        for (let i = info.exactLen - 1; i >= 0; i--) {
          const ev = info.fields[String(i)];
          stack.push({ kind: 'val', val: ev || D.concrete(null, 'null', null), depth: item.depth + 1 });
          if (i > 0) stack.push({ kind: 'emit', text: ',' });
        }
        continue;
      }
      if (cell.kind !== 'Object' && cell.kind !== 'object') { pushHole(); continue; }
      if (cell.getters) {
        let hasGetter = false;
        for (const _ in cell.getters) { hasGetter = true; break; }
        if (hasGetter) { if (item.depth === 0) return null; pushHole(); continue; }
      }
      if (cell.setters && !propWhitelist) {
        let hasSetter = false;
        for (const _ in cell.setters) { hasSetter = true; break; }
        if (hasSetter) { if (item.depth === 0) return null; pushHole(); continue; }
      }
      const entries = [];
      if (propWhitelist) {
        for (const k of propWhitelist) {
          if (!hasOwn(cell.fields, k)) {
            if (cell.proto || (Array.isArray(cell.protos) && cell.protos.length > 0)) {
              if (item.depth === 0) return null;
              entries.push({ k: null, fv: null, def: false });
            }
            continue;
          }
          const fv = unwrapPromiseValue(cell.fields[k]);
          if (fv && fv.kind === D.V.CONCRETE && fv.value === undefined) continue;
          const maybeAbs = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(k));
          const def = !maybeAbs && isDefinitelyJsonPresent(state, fv);
          entries.push({ k, fv, def });
        }
      } else {
        for (const k in cell.fields) {
          if (cell.nonEnum && cell.nonEnum.has(k)) continue;
          const fv = unwrapPromiseValue(cell.fields[k]);
          if (fv && fv.kind === D.V.CONCRETE && fv.value === undefined) continue;
          const maybeAbs = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(k));
          const def = !maybeAbs && isDefinitelyJsonPresent(state, fv);
          entries.push({ k, fv, def });
        }
      }
      active.add(v.objId);
      pushLit('{');
      stack.push({ kind: 'leave', objId: v.objId, text: '}' });
      const ops = [];
      let prevDef = false;
      for (let i = 0; i < entries.length; i++) {
        const ent = entries[i];
        if (ent.def) {
          if (prevDef) ops.push({ kind: 'emit', text: ',' });
          ops.push({ kind: 'emit', text: JSON.stringify(ent.k) + ':' });
          ops.push({ kind: 'val', val: ent.fv, depth: item.depth + 1 });
          prevDef = true;
        } else {
          ops.push({ kind: 'hole' });
        }
      }
      for (let i = ops.length - 1; i >= 0; i--) stack.push(ops[i]);
    }
    let hasHole = false;
    let hasLit = false;
    for (let i = 0; i < parts.length; i++) {
      if (parts[i] === null) hasHole = true;
      else if (typeof parts[i] === 'string' && parts[i].length > 0) hasLit = true;
    }
    if (!hasHole || !hasLit) return null;
    const prefix = typeof parts[0] === 'string' ? parts[0] : '';
    const suffix = (parts.length > 1 && typeof parts[parts.length - 1] === 'string') ? parts[parts.length - 1] : '';
    const mid = [];
    for (let i = 1; i < parts.length - 1; i++) {
      if (typeof parts[i] === 'string' && parts[i].length > 0) mid.push(parts[i]);
    }
    const pat = { prefix, suffix, exactParts: Object.freeze(parts) };
    if (mid.length > 0) pat.contains = Object.freeze(mid);
    return Object.freeze(pat);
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

  async function handleJsonStatic(ctx, state, instr, m, effectiveArgs, loc) {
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
      const isDefUndefJson = (v) => !v || (v.kind === D.V.CONCRETE && v.value === undefined) ||
        v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || !!v.boundCall || isSymbolVal(v);
      let anyMayThrow = false;
      // `toJSON` methods and a replacer function are user code: run
      // them; the text is built from what they return.
      if (arg && arg.kind !== D.V.BOTTOM) {
        const hooks = await applyJsonStringifyHooks(ctx, state, instr, arg, replacerFn, loc, propWhitelist);
        state = hooks.state;
        if (D.isDefiniteThrow(state)) {
          return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'Error', loc) };
        }
        if (hooks.definiteThrow) {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (hooks.mayThrow) {
          anyMayThrow = true;
          state = markMayThrow(state);
        }
        if (hooks.ran) {
          const tr = hooks.topResult;
          if (tr && D.disjunctVariants(tr).every(isDefUndefJson)) {
            return { state, value: D.concrete(undefined, undefined, loc), mayThrow: anyMayThrow };
          }
          let out = D.opaque(hooks.chainIds, 'String', loc, hooks.labels);
          const mayBeUndef = !tr || D.disjunctVariants(tr).some(v =>
            isDefUndefJson(v) || (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown'))
          );
          if (mayBeUndef) {
            out = D.disjunct([out, D.concrete(undefined, undefined, loc)], loc);
          }
          return { state, value: out, mayThrow: anyMayThrow };
        }
      }
      const reached = collectJsonReachableTaint(state, arg ? [arg] : [], propWhitelist);
      const allowConcreteFold = !hasSpace && (!hasCustomReplacer || propWhitelist !== null);
      if (!hasCustomReplacer || propWhitelist !== null) {
        if (!arg || D.disjunctVariants(arg).every(isDefUndefJson)) {
          return { state, value: D.concrete(undefined, undefined, loc), mayThrow: anyMayThrow };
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
        return { state, value: out, mayThrow: anyMayThrow };
      }
      // Concrete folding for acyclic plain Object / Array graphs with concrete
      // primitive values (so `fetch(url, { body: JSON.stringify({ user: "alice" }) })`
      // exposes its exact JSON body to fetch-trace / Copy cURL and constant checks fold).
      if (allowConcreteFold && arg && arg.kind === D.V.OBJECT && arg.objId) {
        const concreteJson = serializeConcreteHeapJson(state, arg, propWhitelist, ctx, loc);
        if (concreteJson !== null) {
          let out = D.concrete(concreteJson, 'string', loc, reached.labels);
          if (reached.chainIds.length > 0) out = D.withAssumptionIds(out, reached.chainIds);
          return { state, value: out, mayThrow: anyMayThrow };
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
      if (allowConcreteFold && arg && arg.kind === D.V.OBJECT && arg.objId) {
        const jsonPat = serializePatternHeapJson(state, arg, propWhitelist, ctx, loc);
        if (jsonPat) out = Object.freeze(Object.assign({}, out, { strPattern: jsonPat }));
      }
      if ((!hasCustomReplacer || propWhitelist !== null) && arg && isStringLikeValue(arg)) {
        const argF = formulaForValue(ctx, arg, loc);
        if (argF && argF.stringResult) {
          const innerF = SMT.mkApp('js.jsonStringifyInner', [argF], { stringResult: true });
          const quoted = SMT.mkConcat(SMT.mkConst('"'), SMT.mkConcat(innerF, SMT.mkConst('"')));
          if (quoted && !quoted.incompatible) out = D.withFormula(out, quoted);
        }
      }
      if (arg && arg.kind === D.V.DISJUNCT && D.disjunctVariants(arg).some(isDefUndefJson)) {
        out = D.disjunct([out, D.concrete(undefined, undefined, loc)], loc);
      }
      return { state, value: out, mayThrow: anyMayThrow };
    }
    if (m === 'parse') {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      const reviver = effectiveArgs.length >= 2 ? callableOrNull(ctx, effectiveArgs[1]) : null;
      if (reviver) {
        // Parse as usual, then let the reviver see (and replace) the values.
        const plain = await handleJsonStatic(ctx, state, instr, m, [effectiveArgs[0]], loc);
        if (!plain || plain.threw) return plain;
        const revived = await applyJsonReviver(ctx, plain.state, instr, reviver, plain.value, arg, loc);
        return { state: revived.state, value: revived.value, mayThrow: !!plain.mayThrow };
      }
      const parseSingleJsonVariant = async (curState, rawV, variantIdx) => {
        let v = rawV;
        if (v && isSymbolVal(v)) {
          return { state: curState, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (v && v.kind === D.V.OBJECT) {
          const cr = await coerceToStringArg(ctx, curState, instr, v, loc);
          curState = cr.state;
          if (cr.threw) return { state: curState, threw: true, thrownValue: cr.thrownValue };
          if (cr.value && cr.value.kind !== D.V.BOTTOM) v = cr.value;
        }
        const reached = collectReachableHeapTaint(curState, rawV === v ? (v ? [v] : []) : [rawV, v]);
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
            const numVal = Object.is(v.value, -0) ? 0 : v.value;
            let pv = D.withFormula(D.concrete(numVal, 'number', loc, v.labels), SMT.mkConst(numVal));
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
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          let accVal = null;
          let anyThrew = false;
          for (let oi = 0; oi < v.values.length; oi++) {
            const ov = v.values[oi];
            if (ov === null) {
              let nv = D.concrete(null, 'null', loc, v.labels);
              if (v.assumptionIds && v.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, v.assumptionIds);
              accVal = accVal ? D.join(accVal, nv, ctx.typeDB) : nv;
            } else if (typeof ov === 'boolean') {
              let pv = D.concrete(ov, 'boolean', loc, v.labels);
              if (v.assumptionIds && v.assumptionIds.length > 0) pv = D.withAssumptionIds(pv, v.assumptionIds);
              accVal = accVal ? D.join(accVal, pv, ctx.typeDB) : pv;
            } else if (typeof ov === 'number' && Number.isFinite(ov)) {
              const numVal = Object.is(ov, -0) ? 0 : ov;
              let pv = D.concrete(numVal, 'number', loc, v.labels);
              if (v.assumptionIds && v.assumptionIds.length > 0) pv = D.withAssumptionIds(pv, v.assumptionIds);
              accVal = accVal ? D.join(accVal, pv, ctx.typeDB) : pv;
            } else if (typeof ov === 'string') {
              const parsed = parseJsonSafe(ov);
              if (!parsed.ok) {
                anyThrew = true;
              } else {
                const built = materializeJsonValue(ctx, curState, instr, parsed.value, v.labels, v.assumptionIds, loc, 0);
                curState = built.state;
                accVal = accVal ? D.join(accVal, built.value, ctx.typeDB) : built.value;
              }
            } else {
              anyThrew = true;
            }
          }
          if (!accVal) {
            return { state: curState, threw: true, thrownValue: D.opaque([], 'SyntaxError', loc) };
          }
          return { state: curState, value: accVal, mayThrow: anyThrew };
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
        const rootJd = D.mkJsonDepth(0, 0);
        let out = Object.freeze(Object.assign({}, D.opaque(reached.chainIds, null, loc, reached.labels), { jsonDecoded: true, jsonDepth: rootJd }));
        if (v && v.formula && v.labels && v.labels.size > 0) {
          const argSymMeta = v.formula.symName
            ? ctx.symbols.table[v.formula.symName]
            : null;
          const isVirtualChild = !!(argSymMeta && argSymMeta.parent &&
            ctx.symbols.table[argSymMeta.parent] &&
            (ctx.symbols.table[argSymMeta.parent].splitRoot ||
             ctx.symbols.table[argSymMeta.parent].jsonRoot ||
             ctx.symbols.table[argSymMeta.parent].regexRoot));
          if (v.formula.symName && !isVirtualChild) {
            out = Object.freeze(Object.assign({}, D.withFormula(out, v.formula), { jsonDecoded: true, jsonDepth: rootJd }));
          } else if (v.formula.expr) {
            const jsonRootName = '__json_' + instr._id + (variantIdx > 0 ? '_' + variantIdx : '');
            const firstLabel = Array.from(v.labels)[0] || 'url';
            ctx.symbols.table[jsonRootName] = {
              name: jsonRootName,
              label: firstLabel,
              delivery: null,
              jsonRoot: true,
              jsonSourceExpr: v.formula.expr,
              jsonSourceSorts: v.formula.sorts || Object.create(null),
              fnId: ctx.currentFn ? ctx.currentFn.id : null,
            };
            const rootSym = SMT.mkSym(jsonRootName, 'String');
            out = Object.freeze(Object.assign({}, D.withFormula(out, rootSym), { jsonDecoded: true, jsonDepth: rootJd }));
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
          const res = await parseSingleJsonVariant(curState, v, vi++);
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
        if (anyThrew && lastThrown) {
          curState = D.addPendingThrown(curState, lastThrown);
        }
        const combined = outVariants.length === 1 ? outVariants[0]
          : (outVariants.length > 1 ? D.disjunct(outVariants, null, ctx.typeDB) : D.opaque([], null, loc));
        return { state: curState, value: combined, mayThrow: anyMayThrow || anyThrew };
      }
      return await parseSingleJsonVariant(state, arg, 0);
    }
    return null;
  }

  return {
    serializeConcreteHeapJson,
    materializeJsonValue,
    handleJsonStatic,
  };
}

module.exports = { createCoreJson };
