// transfer/builtins/core.js — Function, Promise, JSON, Math, Number & global builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const { resolveRelativeModulePath } = require('../../ir.js');
const { parseJsonSafe } = require('../../json-safe.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');
const BOUNDS = require('../../bounds.js');
const { REASONS } = require('../../assumptions.js');
const { checkBudget } = require('../../pipeline/context.js');

function createCoreBuiltins(deps) {
  const {
    ERROR_CTORS, PROMISE_METHODS,
    hasOwn, dbType, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, extractValueFormula, formulaForValue,
    isStringLikeValue, buildConcreteRegExpValue, allocStatefulRegExpCell,
    propLookupForVariant, writeHeapCell,
    invokeCalleeValue, expandSpreadArgs, getSpreadTail, withSpreadTail, siteObjId,
    coerceObjectToPrimitive,
    decodeBase64Strict, encodeBase64Latin1, decodeUriSafe,
    promiseBoxFor, promiseResolverValues, withPromiseBox,
    derivedPromiseBox, linkPromisePassThrough, enumerableOwnEntries, promiseResolvedWith,
    isArrayCell, isMapCell, isSetCell, isGeneratorCell,
    collectSetElements, collectMapEntries, inspectArrayCell, allocArrayFromValues, isCallableValue,
    materializeCustomIterable, resolveProxyChain, markMayThrow, applyConstructValue,
    tryCompileDynamicFunction,
  } = deps;

  function isSymbolVal(v) {
    return !!(v && ((v.kind === D.V.CONCRETE && typeof v.value === 'symbol') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'Symbol')));
  }

  function concretePrimOrRegexToString(v) {
    if (!v || v.kind !== D.V.CONCRETE) return null;
    if (typeof v.value === 'symbol') return null;
    if (v.value && typeof v.value === 'object') {
      const src = RX.regexSourceOf(v.value);
      if (src) return '/' + (src.pattern || '(?:)') + '/' + (src.flags || '');
      return null;
    }
    return String(v.value);
  }

  async function coerceToStringArg(ctx, state, instr, rawArg, loc) {
    let arg = rawArg;
    if (!arg || arg.kind === D.V.BOTTOM) return { state, value: arg, threw: false };
    if (isSymbolVal(arg)) {
      return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    }
    if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
      const cr = await coerceObjectToPrimitive(ctx, state, instr, arg, 'string', loc);
      state = cr.state;
      if (cr.threw || D.isDefiniteThrow(state)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
      }
      if (cr.value && isSymbolVal(cr.value)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      if (cr.value && cr.value.kind !== D.V.BOTTOM) arg = cr.value;
    }
    if (arg.kind === D.V.CONCRETE && typeof arg.value !== 'string') {
      const s = concretePrimOrRegexToString(arg);
      if (s !== null) {
        let out = D.withFormula(D.concrete(s, 'string', loc, arg.labels), SMT.mkConst(s));
        if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
        arg = out;
      }
    }
    return { state, value: arg, threw: false };
  }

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

    const stack = [{
      kind: 'visit',
      holder: D.opaque([], 'Object', loc),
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
        ctx.epochs.promise = (ctx.epochs.promise || 0) + 1;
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

  // Extract fulfillment and rejection outcomes from a Promise, thenable, disjunct,
  // or ordinary value (strictly iterative). `explicitRej` distinguishes an actual
  // known rejection (`Promise.reject`, rejected `_promiseBox`, throwing thenable)
  // from an opaque Promise that might reject at runtime.
  async function extractPromiseOutcomes(ctx, state, instr, rawVal, loc, tag) {
    let curState = state;
    let fulVal = null;
    let rejVal = null;
    let explicitRejVal = null;
    let canFulfill = false;
    let canReject = false;
    let definiteReject = false;
    const seen = new Set();
    const seenBoxes = new Set();
    const adoptedObjIds = new Set();
    const checkedNonThenableObjIds = new Set();
    const queue = [rawVal];
    let qHead = 0;
    let budgetTruncated = null;
    const addFul = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      canFulfill = true;
      fulVal = fulVal ? D.join(fulVal, v, ctx.typeDB) : v;
    };
    const addRej = (v, isExplicit) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      canReject = true;
      rejVal = rejVal ? D.join(rejVal, v, ctx.typeDB) : v;
      if (isExplicit) {
        explicitRejVal = explicitRejVal ? D.join(explicitRejVal, v, ctx.typeDB) : v;
      }
    };
    while (qHead < queue.length) {
      const cur = queue[qHead++];
      if (!cur || cur.kind === D.V.BOTTOM) continue;
      if (seen.has(cur)) continue;
      seen.add(cur);
      if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) queue.push(cur.variants[i]);
        continue;
      }
      const isPromise = cur.typeName === 'Promise' || !!cur._promiseBox ||
        !!cur.resolutionValue || !!cur.rejectionValue;
      if (isPromise) {
        const box = cur._promiseBox || null;
        if (box) {
          if (seenBoxes.has(box) && !cur.resolutionValue && !cur.rejectionValue && !cur.innerType) continue;
          seenBoxes.add(box);
        }
        const f = (box && box.value)
          ? (cur.resolutionValue ? D.join(cur.resolutionValue, box.value, ctx.typeDB) : box.value)
          : cur.resolutionValue;
        const r = (box && box.rejected)
          ? (cur.rejectionValue ? D.join(cur.rejectionValue, box.rejected, ctx.typeDB) : box.rejected)
          : cur.rejectionValue;
        if (f) {
          addFul(f);
          if (r) addRej(r, true);
        } else if (r) {
          addRej(r, true);
        } else if (cur.innerType) {
          const validType = ctx.typeDB && dbType(ctx.typeDB, cur.innerType) ? cur.innerType : null;
          let fv = D.opaque(cur.assumptionIds || [], validType, loc, cur.labels);
          if (cur.formula) fv = D.withFormula(fv, cur.formula);
          if (cur.sanitizedFor && cur.labels && cur.labels.size > 0) {
            fv = D.withSanitizedFor(fv, cur.sanitizedFor);
          }
          if (cur.jsonDecoded) {
            fv = Object.freeze(Object.assign({}, fv, { jsonDecoded: true }));
          }
          addFul(fv);
          addRej(D.opaque([], null, loc), false);
        } else {
          let fv = D.opaque(cur.assumptionIds || [], null, loc, cur.labels);
          if (cur.formula) fv = D.withFormula(fv, cur.formula);
          if (cur.sanitizedFor && cur.labels && cur.labels.size > 0) {
            fv = D.withSanitizedFor(fv, cur.sanitizedFor);
          }
          addFul(fv);
          addRej(D.opaque([], null, loc), false);
        }
        continue;
      }
      if (cur.kind === D.V.OBJECT && cur.objId) {
        if (adoptedObjIds.has(cur.objId)) continue;
        if (!checkedNonThenableObjIds.has(cur.objId)) {
          if (ctx && ctx.budget && checkBudget(ctx.budget, null, null, false)) {
            if (!budgetTruncated) budgetTruncated = [];
            budgetTruncated.push(cur);
            continue;
          }
          const adopted = await promiseResolvedWith(ctx, curState, instr, cur, loc, tag || 'pout');
          if (adopted) {
            adoptedObjIds.add(cur.objId);
            curState = adopted.state;
            if (adopted.value) queue.push(adopted.value);
            continue;
          }
          checkedNonThenableObjIds.add(cur.objId);
        }
      }
      addFul(cur);
    }
    if (budgetTruncated && budgetTruncated.length > 0) {
      const remLabels = new Set();
      const remIds = [];
      const remIdSet = new Set();
      const addId = (id) => {
        if (id != null && !remIdSet.has(id)) { remIdSet.add(id); remIds.push(id); }
      };
      const remSeen = new Set();
      const remStack = budgetTruncated.slice();
      while (remStack.length > 0) {
        const rv = remStack.pop();
        if (!rv || rv.kind === D.V.BOTTOM || remSeen.has(rv)) continue;
        remSeen.add(rv);
        if (rv.labels && rv.labels.size > 0) {
          for (const l of rv.labels) remLabels.add(l);
        }
        if (Array.isArray(rv.assumptionIds)) {
          for (let ai = 0; ai < rv.assumptionIds.length; ai++) addId(rv.assumptionIds[ai]);
        }
        if (rv.kind === D.V.DISJUNCT && Array.isArray(rv.variants)) {
          for (let vi = 0; vi < rv.variants.length; vi++) remStack.push(rv.variants[vi]);
        }
        if (rv.resolutionValue) remStack.push(rv.resolutionValue);
        if (rv.rejectionValue) remStack.push(rv.rejectionValue);
        if (rv._promiseBox) {
          if (rv._promiseBox.value) remStack.push(rv._promiseBox.value);
          if (rv._promiseBox.rejected) remStack.push(rv._promiseBox.rejected);
        }
      }
      const fallback = D.opaque(remIds, null, loc, remLabels.size > 0 ? remLabels : null);
      addFul(fallback);
      addRej(fallback, false);
    }
    definiteReject = canReject && !canFulfill;
    return { state: curState, fulVal, rejVal, explicitRejVal, canFulfill, canReject, definiteReject };
  }

  const NON_CLONEABLE_CELL_KINDS = new Set([
    'Proxy', 'WeakMap', 'WeakSet', 'Promise', 'Generator', 'AsyncGenerator',
  ]);
  const NON_CLONEABLE_OPAQUE_TYPES = new Set([
    'Promise', 'Function', 'WeakMap', 'WeakSet', 'Generator', 'AsyncGenerator', 'Symbol',
  ]);
  const STRIPPED_CLONE_PROPS = [
    'frozen', 'sealed', 'nonExtensible',
    'proto', 'protos', 'nullProto',
    'nonWritable', 'nonConfig', 'nonEnum',
    'getters', 'setters',
    'symbols', 'symbolGetters', 'symbolSetters',
    'privates', 'privateGetters', 'privateSetters',
    'protoFields', 'protoGetters', 'protoSetters',
    'protoSymbols', 'protoSymbolGetters', 'protoSymbolSetters',
    'protoPrivates', 'protoPrivateGetters', 'protoPrivateSetters',
    'entries', 'fields', 'meta', 'maybeAbsentFields',
  ];

  async function deepCloneValue(ctx, state, instr, rootVal, loc, cloneMap) {
    if (!rootVal || rootVal.kind === D.V.BOTTOM) return { state, value: rootVal };
    let curState = state;
    let finalValue = rootVal;
    let anyMayThrow = false;
    let rootCloneMap = cloneMap || new Map();

    const stack = [{
      kind: 'clone',
      val: rootVal,
      cmap: rootCloneMap,
      deliver: (v) => { finalValue = v; },
    }];

    const unwindToDisjOrThrow = (errVal) => {
      while (stack.length > 0) {
        const top = stack[stack.length - 1];
        if (top.kind === 'disj_branch_end') {
          stack.pop();
          top.accBox.thrownAcc = top.accBox.thrownAcc
            ? D.join(top.accBox.thrownAcc, errVal, ctx.typeDB)
            : errVal;
          return null;
        }
        stack.pop();
      }
      return { state: curState, value: D.bottom(), threw: true, thrownValue: errVal };
    };

    while (stack.length > 0) {
      const fr = stack.pop();
      if (fr.kind === 'disj_branch_end') {
        continue;
      }
      if (fr.kind === 'disj_finish') {
        if (fr.accBox.okCount === 0 && fr.accBox.thrownAcc) {
          const fatal = unwindToDisjOrThrow(fr.accBox.thrownAcc);
          if (fatal) return fatal;
          continue;
        }
        if (fr.accBox.okCount > 0 && fr.accBox.thrownAcc) {
          anyMayThrow = true;
          curState = markMayThrow(curState);
        }
        fr.deliver(fr.accBox.acc || D.bottom());
        continue;
      }
      if (fr.kind === 'clone') {
        const val = fr.val;
        const cmap = fr.cmap;
        if (!val || val.kind === D.V.BOTTOM) {
          fr.deliver(val);
          continue;
        }
        if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
          const accBox = { acc: null, okCount: 0, thrownAcc: null };
          stack.push({
            kind: 'disj_finish',
            accBox,
            deliver: fr.deliver,
          });
          for (let i = val.variants.length - 1; i >= 0; i--) {
            stack.push({ kind: 'disj_branch_end', accBox });
            stack.push({
              kind: 'clone',
              val: val.variants[i],
              cmap: new Map(cmap),
              deliver: (v) => {
                accBox.okCount++;
                accBox.acc = accBox.acc ? D.join(accBox.acc, v, ctx.typeDB) : v;
              },
            });
          }
          continue;
        }
        if (val.kind === D.V.CLOSURE || val.kind === D.V.BOUND_METHOD || val.boundCall ||
            isSymbolVal(val) ||
            (val.kind === D.V.OPAQUE && val.typeName && NON_CLONEABLE_OPAQUE_TYPES.has(val.typeName)) ||
            val._promiseBox || val.resolutionValue || val.rejectionValue) {
          const fatal = unwindToDisjOrThrow(D.opaque([], 'DOMException', loc));
          if (fatal) return fatal;
          continue;
        }
        if (val.kind !== D.V.OBJECT || !val.objId) {
          fr.deliver(val);
          continue;
        }
        if (cmap.has(val.objId)) {
          fr.deliver(cmap.get(val.objId));
          continue;
        }
        const origCell = D.overlayGet(curState.heap, val.objId);
        if (!origCell) {
          fr.deliver(val);
          continue;
        }
        if (NON_CLONEABLE_CELL_KINDS.has(origCell.kind)) {
          const fatal = unwindToDisjOrThrow(D.opaque([], 'DOMException', loc));
          if (fatal) return fatal;
          continue;
        }
        const newId = siteObjId(ctx, curState, instr, 'sc_' + cmap.size);
        const cloneTypeName = origCell.kind === 'Arguments' ? null : (val.typeName || origCell.typeName || null);
        let newRef = D.objectRef(newId, cloneTypeName, loc);
        if (val.labels && val.labels.size > 0) newRef = D.withLabels(newRef, val.labels);
        if (val.assumptionIds && val.assumptionIds.length > 0) newRef = D.withAssumptionIds(newRef, val.assumptionIds);
        cmap.set(val.objId, newRef);

        const newFields = Object.create(null);
        const newMeta = origCell.meta ? Object.create(null) : null;
        const preserveEntries = origCell.kind === 'Map' || origCell.kind === 'Set';
        const newEntries = (preserveEntries && origCell.entries) ? Object.create(null) : null;

        // Invoke own enumerable getters to materialize their values as ordinary data fields.
        const getterValues = [];
        let getterThrew = false;
        if (origCell.getters) {
          const gKeys = Object.keys(origCell.getters);
          for (let gi = 0; gi < gKeys.length; gi++) {
            const gk = gKeys[gi];
            if (origCell.nonEnum && origCell.nonEnum.has(gk)) continue;
            const gFn = origCell.getters[gk];
            if (!gFn || !callableOrNull(ctx, gFn)) {
              getterValues.push({ key: gk, val: D.concrete(undefined, undefined, loc) });
              continue;
            }
            const prevThrows = D.getThrows(curState);
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(curState);
            ctx.step.instrThrew = false;
            const gr = await invokeCalleeValue(ctx, callSt, instr, gFn, val, [], loc);
            const gThrown = D.pendingThrown(gr.state);
            const gDefThrow = ctx.step.instrThrew || D.isDefiniteThrow(gr.state);
            ctx.step.instrThrew = prevFlag;
            curState = D.withThrows(gr.state, prevThrows);
            if (gDefThrow) {
              const fatal = unwindToDisjOrThrow(gThrown || D.opaque([], 'Error', loc));
              if (fatal) return fatal;
              getterThrew = true;
              break;
            }
            if (gThrown) {
              anyMayThrow = true;
              curState = markMayThrow(curState);
            }
            getterValues.push({ key: gk, val: gr.value || D.concrete(undefined, undefined, loc) });
          }
        }
        if (getterThrew) continue;

        stack.push({
          kind: 'obj_finish',
          origCell,
          newId,
          newRef,
          newFields,
          newMeta,
          newEntries,
          deliver: fr.deliver,
        });

        // Clone Map/Set entries.
        if (newEntries && origCell.entries) {
          const eKeys = Object.keys(origCell.entries);
          for (let i = eKeys.length - 1; i >= 0; i--) {
            const k = eKeys[i];
            stack.push({
              kind: 'clone',
              val: origCell.entries[k],
              cmap,
              deliver: (v) => { newEntries[k] = v; },
            });
          }
        }
        // Clone meta compartment values (e.g. `any`, `opaqueSource`).
        if (newMeta && origCell.meta) {
          const mKeys = Object.keys(origCell.meta);
          for (let i = mKeys.length - 1; i >= 0; i--) {
            const k = mKeys[i];
            stack.push({
              kind: 'clone',
              val: origCell.meta[k],
              cmap,
              deliver: (v) => { newMeta[k] = v; },
            });
          }
        }
        // Setter-only enumerable properties materialize as `undefined`.
        if (origCell.setters) {
          const sKeys = Object.keys(origCell.setters);
          for (let i = 0; i < sKeys.length; i++) {
            const sk = sKeys[i];
            if (origCell.nonEnum && origCell.nonEnum.has(sk)) continue;
            if ((origCell.fields && hasOwn(origCell.fields, sk)) ||
                (origCell.getters && hasOwn(origCell.getters, sk))) continue;
            newFields[sk] = D.concrete(undefined, undefined, loc);
          }
        }
        // Clone getter results into ordinary data fields.
        for (let i = getterValues.length - 1; i >= 0; i--) {
          const gv = getterValues[i];
          stack.push({
            kind: 'clone',
            val: gv.val,
            cmap,
            deliver: (v) => { newFields[gv.key] = v; },
          });
        }
        // Clone own enumerable data fields (plus built-in structural slots like Array.length / Error.message).
        if (origCell.fields) {
          const fKeys = Object.keys(origCell.fields);
          const keepSpecial = (k) =>
            ((origCell.kind === 'Array' || origCell.kind === 'TypedArray') && k === 'length') ||
            (origCell.kind === 'ArrayBuffer' && k === 'byteLength') ||
            ((origCell.kind === 'Map' || origCell.kind === 'Set') && k === 'size') ||
            ((origCell.kind === 'Error' || origCell.kind === 'DOMException') &&
              (k === 'name' || k === 'message' || k === 'cause' || k === 'stack'));
          for (let i = fKeys.length - 1; i >= 0; i--) {
            const k = fKeys[i];
            if (origCell.nonEnum && origCell.nonEnum.has(k) && !keepSpecial(k)) continue;
            stack.push({
              kind: 'clone',
              val: origCell.fields[k],
              cmap,
              deliver: (v) => { newFields[k] = v; },
            });
          }
        }
      } else if (fr.kind === 'obj_finish') {
        const nextCell = Object.assign({}, fr.origCell);
        for (let si = 0; si < STRIPPED_CLONE_PROPS.length; si++) {
          delete nextCell[STRIPPED_CLONE_PROPS[si]];
        }
        if (nextCell.kind === 'Arguments') {
          nextCell.kind = 'Object';
          nextCell.typeName = null;
        }
        nextCell.origin = loc;
        nextCell.fields = Object.freeze(fr.newFields);
        if (fr.newMeta) nextCell.meta = Object.freeze(fr.newMeta);
        if (fr.newEntries) nextCell.entries = Object.freeze(fr.newEntries);
        if (fr.origCell.maybeAbsentFields && fr.origCell.maybeAbsentFields.size > 0) {
          const kept = new Set();
          for (const mk of fr.origCell.maybeAbsentFields) {
            if (hasOwn(fr.newFields, mk)) kept.add(mk);
          }
          if (kept.size > 0) nextCell.maybeAbsentFields = kept;
        }
        const newCell = Object.freeze(nextCell);
        curState = writeHeapCell(curState, fr.newId, newCell);
        fr.deliver(fr.newRef);
      }
    }
    return { state: curState, value: finalValue, mayThrow: anyMayThrow };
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
      thisValue.typeName === 'NodeGlobal' ||
      thisValue.globalName === 'window' ||
      thisValue.globalName === 'self' ||
      thisValue.globalName === 'global' ||
      thisValue.globalName === 'globalThis';
    const directBuiltinName = TDB.builtinNameOf(ctx.typeDB, callee);
    const isDirectOrWin = isWinThis || !!directBuiltinName;
    const gName = directBuiltinName || (!thisValue ? instr.calleeName : null);
    const mName = thisValue && isWinThis ? instr.methodName : null;
    const effectiveName = gName || mName;

    if (effectiveName === 'Function' || effectiveName === 'AsyncFunction' ||
        effectiveName === 'GeneratorFunction' || effectiveName === 'AsyncGeneratorFunction') {
      let dynArgs = effectiveArgs;
      if (coerceObjectToPrimitive && Array.isArray(effectiveArgs) && effectiveArgs.length > 0 &&
          effectiveArgs.some(a => a && D.disjunctVariants(unwrapPromiseValue(a)).some(v => v && v.kind === D.V.OBJECT && v.objId))) {
        dynArgs = effectiveArgs.slice();
        for (let ai = 0; ai < dynArgs.length; ai++) {
          const av = unwrapPromiseValue(dynArgs[ai]);
          if (av && D.disjunctVariants(av).some(v => v && v.kind === D.V.OBJECT && v.objId)) {
            const cr = await coerceObjectToPrimitive(ctx, state, instr, av, 'string', loc);
            state = cr.state;
            if (cr.threw || D.isDefiniteThrow(state)) {
              return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
            }
            if (cr.value && cr.value.kind !== D.V.BOTTOM) dynArgs[ai] = cr.value;
          }
        }
      }
      const dynRes = tryCompileDynamicFunction(ctx, state, callee, dynArgs, loc);
      if (dynRes) {
        if (dynRes.syntaxError) {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'SyntaxError', loc) };
        }
        return { state, value: dynRes.value };
      }
    }

    if (effectiveName === 'import' && isWinThis) {
      const specArg = unwrapPromiseValue(effectiveArgs[0]);
      if (specArg && specArg.kind === D.V.CONCRETE && typeof specArg.value === 'string' &&
          ctx.module && ctx.module._moduleExports && ctx.module._projectFileSet) {
        const curFile = (loc && loc.file) || ctx.module.name || '';
        const targetFile = resolveRelativeModulePath(
          curFile, specArg.value, ctx.module._projectFileSet, ctx.module._importMap, ctx.module._moduleResolveOpts
        );
        const depExports = targetFile ? ctx.module._moduleExports.get(targetFile) : null;
        if (depExports) {
          const nsId = siteObjId(ctx, state, instr, 'dimp');
          const nsFields = Object.create(null);
          const topState = ctx.walk.liveTopState || null;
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

    if (effectiveName === 'Object' && isDirectOrWin) {
      const allocEmptyObj = () => {
        const oid = siteObjId(ctx, state, instr, 'obj');
        const cell = Object.freeze({
          kind: 'Object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Object',
          origin: loc,
        });
        state = writeHeapCell(state, oid, cell);
        return D.objectRef(oid, 'Object', loc);
      };
      if (effectiveArgs.length === 0) {
        return { state, value: allocEmptyObj() };
      }
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: allocEmptyObj() };
      }
      const variants = D.disjunctVariants(arg);
      let acc = null;
      let emptyRef = null;
      for (let i = 0; i < variants.length; i++) {
        const v = variants[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        const boxPrimitive = (boxKind, srcVal) => {
          const bid = siteObjId(ctx, state, instr, 'box_' + boxKind);
          const bFields = Object.create(null);
          let bNonEnum = null;
          let bMeta = null;
          if (boxKind === 'String') {
            if (srcVal && srcVal.kind === D.V.CONCRETE && typeof srcVal.value === 'string') {
              for (let si = 0; si < srcVal.value.length; si++) {
                bFields[String(si)] = D.concrete(srcVal.value[si], 'string', loc, srcVal.labels);
              }
              bFields.length = D.concrete(srcVal.value.length, 'number', loc);
              bNonEnum = D.freezeSet(['length']);
            } else {
              bFields.length = D.interval(0, Infinity, loc, undefined, true);
              bNonEnum = D.freezeSet(['length']);
              bMeta = Object.freeze({
                any: D.opaque((srcVal && srcVal.assumptionIds) || [], 'String', loc, srcVal && srcVal.labels),
                widened: D.concrete(true, 'boolean', loc),
              });
            }
          }
          const cellObj = {
            kind: boxKind,
            fields: Object.freeze(bFields),
            proto: 'builtin:' + boxKind + '.prototype',
            typeName: boxKind,
            origin: loc,
          };
          if (bNonEnum) cellObj.nonEnum = bNonEnum;
          if (bMeta) cellObj.meta = bMeta;
          state = writeHeapCell(state, bid, Object.freeze(cellObj));
          return D.objectRef(bid, boxKind, loc, srcVal && srcVal.labels);
        };
        let out;
        if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) {
          if (!emptyRef) emptyRef = allocEmptyObj();
          out = emptyRef;
        } else if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
                   v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST) {
          out = v;
        } else if (v.kind === D.V.OPAQUE && v.typeName &&
                   v.typeName !== 'String' && v.typeName !== 'Number' &&
                   v.typeName !== 'Boolean' && v.typeName !== 'BigInt' && v.typeName !== 'Symbol') {
          out = v;
        } else if (v.kind === D.V.OPAQUE && !v.typeName && (v.jsonDecoded || v.jsonOrProto)) {
          const base = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
          const jdMeta = v.jsonDecoded
            ? (v.jsonDepth ? { jsonDecoded: true, jsonDepth: v.jsonDepth } : { jsonDecoded: true })
            : { jsonOrProto: true };
          out = Object.freeze(Object.assign({}, base, jdMeta));
        } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          let oneAcc = null;
          let seenStr = false;
          let seenNum = false;
          let seenBool = false;
          let seenNullish = false;
          let seenOther = false;
          for (let oi = 0; oi < v.values.length; oi++) {
            const x = v.values[oi];
            if (x === null || x === undefined) seenNullish = true;
            else if (typeof x === 'string') seenStr = true;
            else if (typeof x === 'number') seenNum = true;
            else if (typeof x === 'boolean') seenBool = true;
            else seenOther = true;
          }
          if (seenNullish) {
            if (!emptyRef) emptyRef = allocEmptyObj();
            oneAcc = oneAcc ? D.join(oneAcc, emptyRef, ctx.typeDB) : emptyRef;
          }
          if (seenStr) {
            const b = boxPrimitive('String', v);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          if (seenNum) {
            const b = boxPrimitive('Number', v);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          if (seenBool) {
            const b = boxPrimitive('Boolean', v);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          if (seenOther || !oneAcc) {
            const b = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
            oneAcc = oneAcc ? D.join(oneAcc, b, ctx.typeDB) : b;
          }
          out = oneAcc;
        } else {
          // ECMA-262 §7.1.18 ToObject: box String/Number/Boolean primitives into
          // their standard wrapper objects so prototype checks (e.g. `Symbol.toStringTag
          // in Object(v)`) and `Object.prototype.toString` remain exact.
          let boxKind = null;
          if (v.kind === D.V.CONCRETE) {
            if (typeof v.value === 'string') boxKind = 'String';
            else if (typeof v.value === 'number') boxKind = 'Number';
            else if (typeof v.value === 'boolean') boxKind = 'Boolean';
          } else if (v.kind === D.V.INTERVAL) {
            boxKind = 'Number';
          } else if (v.kind === D.V.STR_PATTERN) {
            boxKind = 'String';
          } else if (v.kind === D.V.OPAQUE &&
              (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean')) {
            boxKind = v.typeName;
          }
          if (boxKind) {
            out = boxPrimitive(boxKind, v);
          } else {
            out = D.opaque(v.assumptionIds || [], 'Object', loc, v.labels);
          }
        }
        acc = acc ? D.join(acc, out, ctx.typeDB) : out;
      }
      return { state, value: acc || allocEmptyObj() };
    }

    if (effectiveName === 'Boolean' && isDirectOrWin) {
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
  
    if (effectiveName === 'String' && isDirectOrWin) {
      if (effectiveArgs.length === 0) {
        return { state, value: D.concrete('', 'string', loc) };
      }
      let arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc) };
      }
      if (arg.kind === D.V.OPAQUE && arg.typeName === 'Symbol') {
        if (arg.symbolName && arg.symbolName.startsWith('for:')) {
          const s = 'Symbol(' + arg.symbolName.slice(4) + ')';
          let out = D.withFormula(D.concrete(s, 'string', loc, arg.labels), SMT.mkConst(s));
          if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
          return { state, value: out };
        }
        return { state, value: D.opaque(arg.assumptionIds || [], 'String', loc, arg.labels) };
      }
      if (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT) {
        const cr = await coerceObjectToPrimitive(ctx, state, instr, arg, 'string', loc);
        state = cr.state;
        if (cr.threw || D.isDefiniteThrow(state)) {
          return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
        }
        if (cr.value) arg = cr.value;
      }
      const argVia = D.collectVia(arg);
      if (arg.kind === D.V.CONCRETE) {
        const s = typeof arg.value === 'symbol' ? String(arg.value) : concretePrimOrRegexToString(arg);
        if (s !== null) {
          let out = D.withFormula(D.concrete(s, 'string', loc, arg.labels), SMT.mkConst(s));
          if (arg.assumptionIds && arg.assumptionIds.length > 0) out = D.withAssumptionIds(out, arg.assumptionIds);
          if (arg.sanitizedFor && arg.labels && arg.labels.size > 0) out = D.withSanitizedFor(out, arg.sanitizedFor);
          if (argVia) out = D.withVia(out, argVia);
          return { state, value: out };
        }
      }
      const reached = collectReachableHeapTaint(state, [arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = extractValueFormula(arg);
      if (argF && argF.expr && argF.stringResult) {
        out = D.withFormula(out, argF);
      }
      let outSan = (arg.sanitizedFor && reached.labels.size > 0) ? new Set(arg.sanitizedFor) : null;
      const argVars = D.disjunctVariants(arg);
      let allPrim = argVars.length > 0;
      for (let vi = 0; vi < argVars.length; vi++) {
        const av = argVars[vi];
        if (!av || av.kind === D.V.BOTTOM) continue;
        if (av.kind === D.V.CONCRETE) {
          if (av.value !== null && (typeof av.value === 'object' || typeof av.value === 'function')) { allPrim = false; break; }
        } else if (av.kind === D.V.INTERVAL || av.kind === D.V.STR_PATTERN) {
          // primitive
        } else if (av.kind === D.V.ONE_OF && Array.isArray(av.values)) {
          if (!av.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) { allPrim = false; break; }
        } else if (av.kind === D.V.OPAQUE && (av.typeName === 'Number' || av.typeName === 'Boolean' ||
            av.typeName === 'BigInt' || av.typeName === 'Symbol' || av.typeName === 'String')) {
          // primitive
        } else {
          allPrim = false;
          break;
        }
      }
      if (allPrim) {
        for (const tok of ['!__proto__', '!constructor', '!prototype']) {
          if (D.valueExcludesKey(arg, tok)) {
            if (!outSan) outSan = new Set();
            outSan.add(tok);
          }
        }
      }
      if (outSan && outSan.size > 0) {
        out = D.withSanitizedFor(out, outSan);
      }
      if (argVia) out = D.withVia(out, argVia);
      return { state, value: out };
    }

    if (effectiveName === 'Number' && isDirectOrWin) {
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
         effectiveName === 'isNaN' || effectiveName === 'isFinite') && isDirectOrWin) {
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
  
    if (effectiveName === 'structuredClone' && isDirectOrWin) {
      const arg = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
      return await deepCloneValue(ctx, state, instr, arg || D.concrete(undefined, undefined, loc), loc, new Map());
    }
  
    if ((callee && callee.typeName === 'GlobalAtob') || (effectiveName === 'atob' && isWinThis)) {
      if (effectiveArgs.length === 0 && !getSpreadTail(effectiveArgs)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const rawArg = unwrapPromiseValue(effectiveArgs[0]);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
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
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = formulaForValue(ctx, arg || rawArg, loc);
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
      const rawArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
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
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const argF = formulaForValue(ctx, arg || rawArg, loc);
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
      const rawArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
      // Concrete folding: validate UTF-16 surrogates directly (D13).
      if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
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
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      if (reached.labels && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, sanList);
      }
      const argF = formulaForValue(ctx, arg || rawArg, loc);
      if (argF && argF.stringResult) {
        out = D.withFormula(out, SMT.mkApp('js.' + opName, [argF], { stringResult: true }));
      }
      return { state, value: out, mayThrow: true };
    }
  
    if ((callee && callee.typeName === 'GlobalBtoa') || (effectiveName === 'btoa' && isWinThis)) {
      if (effectiveArgs.length === 0 && !getSpreadTail(effectiveArgs)) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const rawArg = unwrapPromiseValue(effectiveArgs[0]);
      if (!rawArg || rawArg.kind === D.V.BOTTOM) {
        return { state, value: D.opaque([], 'String', loc), mayThrow: true };
      }
      const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
      state = cr.state;
      if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
      const arg = cr.value;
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
      const reached = collectReachableHeapTaint(state, arg === rawArg ? [rawArg] : [rawArg, arg]);
      let out = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      if (reached.labels && reached.labels.size > 0) {
        out = D.withSanitizedFor(out, ['@base64']);
      }
      return { state, value: out, mayThrow: true };
    }
  
    if (effectiveName === 'RegExp' && isDirectOrWin) {
      const p0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const f1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const f1Undef = !f1 || (f1.kind === D.V.CONCRETE && f1.value === undefined);
      // ECMA-262 §22.2.3.1: RegExp(re) with no flags argument returns `re` unchanged
      // when `re` is already a RegExp instance with untampered `.constructor`.
      if (f1Undef && p0 && p0.kind === D.V.OBJECT && p0.objId) {
        const pc = D.overlayGet(state.heap, p0.objId);
        if (pc && pc.kind === 'RegExp' && !(pc.fields && hasOwn(pc.fields, 'constructor')) &&
            !(pc.getters && hasOwn(pc.getters, 'constructor'))) {
          return { state, value: p0 };
        }
      }
      const reVal = buildConcreteRegExpValue(effectiveArgs[0], effectiveArgs[1], loc, state);
      if (reVal) {
        const flags = (reVal.value && typeof reVal.value.flags === 'string') ? reVal.value.flags : '';
        if (flags.indexOf('g') !== -1 || flags.indexOf('y') !== -1) {
          const allocated = allocStatefulRegExpCell(ctx, state, instr, 'nre', reVal.value, reVal.labels, loc);
          return { state: allocated.state, value: allocated.ref };
        }
        return { state, value: reVal };
      }
      return null;
    }

    // ECMA-262 §23.1.1.1: calling `Array(...values)` as a function is
    // equivalent to `new Array(...values)` with the same arguments.
    if (effectiveName === 'Array' && isDirectOrWin) {
      const ctorCallee = (callee && TDB.builtinNameOf(ctx.typeDB, callee) === 'Array')
        ? callee
        : D.opaque([], 'GlobalArrayCtor', loc);
      const res = await applyConstructValue(ctx, state, instr, ctorCallee, effectiveArgs, loc);
      if (res) return res;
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
    let tvCallable = isCallableValue(ctx, tv) ||
      !!(tv && tv.kind === D.V.OPAQUE && tv.typeName === 'Function');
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
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(state);
            ctx.step.instrThrew = false;
            const res = await invokeCalleeValue(
              ctx, callSt, instr, onFinally, D.concrete(undefined, undefined, loc), [], loc
            );
            const thrown = D.pendingThrown(res.state);
            const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
            ctx.step.instrThrew = prevFlag;
            let nextSt = D.withThrows(res.state, prevThrows);
            let finOut = null;
            if (!defThrew && res.value && res.value.kind !== D.V.BOTTOM) {
              finOut = await extractPromiseOutcomes(ctx, nextSt, instr, res.value, loc, 'pfin');
              nextSt = finOut.state;
            }
            let finRej = thrown || null;
            if (finOut && finOut.explicitRejVal) {
              finRej = finRej ? D.join(finRej, finOut.explicitRejVal, ctx.typeDB) : finOut.explicitRejVal;
            }
            const finDefReject = defThrew || !!(finOut && finOut.definiteReject);
            if (finDefReject && finRej) {
              return { state: nextSt, value: wrapPromiseValue(null, loc, finRej) };
            }
            if (finRej) {
              const combinedRej = curRej ? D.join(curRej, finRej, ctx.typeDB) : finRej;
              const combinedVal = wrapPromiseValue(resolvedParam, loc, combinedRej);
              if (box) {
                return {
                  state: nextSt,
                  value: derivedPromise(ctx, box, instr, combinedVal, loc, true, true),
                };
              }
              return { state: nextSt, value: combinedVal };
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
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(state);
            ctx.step.instrThrew = false;
            const res = await invokeCalleeValue(
              ctx, callSt, instr, onFulfilled, D.concrete(undefined, undefined, loc),
              [resolvedParam], loc
            );
            const thrown = D.pendingThrown(res.state);
            const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
            ctx.step.instrThrew = prevFlag;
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
        } else if (!hasFulfillArg && resolvedParam) {
          outVal = wrapPromiseValue(resolvedParam, loc);
        }
        const canReject = !!(curRej || !curRes || box);
        if (hasRejectArg && canReject) {
          const hasRejCb = D.disjunctVariants(onRejected).some(v =>
            isReactionCallable(v));
          if (hasRejCb) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(state);
            ctx.step.instrThrew = false;
            const rjRes = await invokeCalleeValue(
              ctx, callSt, instr, onRejected, D.concrete(undefined, undefined, loc),
              [rejectedParam], loc
            );
            const thrown = D.pendingThrown(rjRes.state);
            const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(rjRes.state);
            ctx.step.instrThrew = prevFlag;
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
          const prevFlag = ctx.step.instrThrew;
          const callSt = D.clearThrows(state);
          ctx.step.instrThrew = false;
          const res = await invokeCalleeValue(
            ctx, callSt, instr, onRejected, D.concrete(undefined, undefined, loc),
            [rejectedParam], loc
          );
          const thrown = D.pendingThrown(res.state);
          const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
          ctx.step.instrThrew = prevFlag;
          const hasThrown = !!thrown;
          const caughtVal = wrapPromiseValue(defThrew ? null : res.value, loc, hasThrown ? thrown : null);
          const nextSt = D.withThrows(res.state, prevThrows);
          const caughtOut = resolvedParam ? D.join(wrapPromiseValue(resolvedParam, loc), caughtVal) : caughtVal;
          if (box) {
            return { state: nextSt, value: derivedPromise(ctx, box, instr, caughtOut, loc, true, false) };
          }
          return { state: nextSt, value: caughtOut };
        }
        if (box && hasCatchArg) {
          return {
            state,
            value: derivedPromise(ctx, box, instr, resolvedParam ? wrapPromiseValue(resolvedParam, loc) : null, loc, true, false),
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
          const plain = await handleStatics(ctx, state, instr, tv, [effectiveArgs[0]], loc, weak, m);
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
          let out = Object.freeze(Object.assign({}, D.opaque(reached.chainIds, 'Object', loc, reached.labels), { jsonDecoded: true, jsonDepth: rootJd }));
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
            : (outVariants.length > 1 ? D.disjunct(outVariants, ctx.typeDB) : D.opaque([], 'Object', loc));
          return { state: curState, value: combined, mayThrow: anyMayThrow || anyThrew };
        }
        return await parseSingleJsonVariant(state, arg, 0);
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

    if ((tvBuiltin === 'Math' || tv.typeName === 'GlobalMath') && m === 'random') {
      return { state, value: Object.freeze(Object.assign({}, D.opaque([], 'Number', loc), { freshRandom: true })) };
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
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, undefined, true), [a0]) };
        }
        if (m === 'abs') {
          const lo = (a0.lo <= 0 && a0.hi >= 0) ? 0 : Math.min(Math.abs(a0.lo), Math.abs(a0.hi));
          const hi = Math.max(Math.abs(a0.lo), Math.abs(a0.hi));
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, undefined, a0.isInt !== false), [a0]) };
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
          return { state, value: wrapNumResult(D.interval(lo, hi, loc, undefined, allInt), effectiveArgs) };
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
        const rawArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        const cr = await coerceToStringArg(ctx, state, instr, rawArg, loc);
        state = cr.state;
        if (cr.threw) return { state, value: D.bottom(), threw: true, thrownValue: cr.thrownValue };
        const arg = cr.value;
        if (arg && arg.kind === D.V.CONCRETE && typeof arg.value === 'string') {
          const sym = Object.freeze(Object.assign(
            {},
            D.opaque(arg.assumptionIds || [], 'Symbol', loc, arg.labels),
            { symbolName: 'for:' + arg.value }
          ));
          return { state, value: sym };
        }
        const reached = collectReachableHeapTaint(state, arg === rawArg ? (rawArg ? [rawArg] : []) : [rawArg, arg]);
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
        const fnVars = fnArg ? D.disjunctVariants(fnArg) : [];
        let anyCallable = false;
        let anyNonCallable = false;
        for (let fi = 0; fi < fnVars.length; fi++) {
          const fv = fnVars[fi];
          if (!fv || fv.kind === D.V.BOTTOM) continue;
          const isProxy = fv.kind === D.V.OBJECT && fv.objId && (() => {
            const c = D.overlayGet(state.heap, fv.objId);
            return !!(c && c.kind === 'Proxy');
          })();
          const isUnknownOpaque = fv.kind === D.V.OPAQUE &&
            (!fv.typeName || fv.typeName === 'Object' || fv.typeName === 'any' ||
             fv.typeName === 'unknown' || fv.typeName === 'Function');
          if (isCallableValue(ctx, fv) || isProxy || isUnknownOpaque) {
            anyCallable = true;
          } else {
            anyNonCallable = true;
          }
        }
        if (!fnArg || fnArg.kind === D.V.BOTTOM || !anyCallable) {
          return { state, value: wrapPromiseValue(null, loc, D.opaque([], 'TypeError', loc)) };
        }
        const prevThrows = D.getThrows(state);
        const prevFlag = ctx.step.instrThrew;
        const callState = D.clearThrows(state);
        ctx.step.instrThrew = false;
        const res = await invokeCalleeValue(
          ctx, callState, instr, fnArg, D.concrete(undefined, undefined, loc), fnArgs, loc
        );
        const thrown = D.pendingThrown(res.state);
        const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
        ctx.step.instrThrew = prevFlag;
        let nextState = D.withThrows(res.state, prevThrows);
        let combRej = thrown || null;
        if (anyNonCallable) {
          const te = D.opaque([], 'TypeError', loc);
          combRej = combRej ? D.join(combRej, te, ctx.typeDB) : te;
        }
        const retVal = res.value;
        const hasRet = !defThrew && !!(retVal && retVal.kind !== D.V.BOTTOM);
        if (!hasRet) {
          return { state: nextState, value: wrapPromiseValue(null, loc, combRej || D.opaque([], 'Error', loc)) };
        }
        if (!combRej && retVal.typeName === 'Promise') {
          return { state: nextState, value: retVal };
        }
        const out = await extractPromiseOutcomes(ctx, nextState, instr, retVal, loc, 'ptry');
        nextState = out.state;
        const finalFul = out.canFulfill ? out.fulVal : null;
        let finalRej = combRej;
        if (out.canReject && out.rejVal) {
          finalRej = finalRej ? D.join(finalRej, out.rejVal, ctx.typeDB) : out.rejVal;
        }
        return {
          state: nextState,
          value: wrapPromiseValue(finalFul, loc, finalRej),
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
        const rawIter = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
        const isDefNonIterable = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return true;
          if (v.kind === D.V.CONCRETE) return typeof v.value !== 'string';
          if (v.kind === D.V.INTERVAL || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return true;
          if (isSymbolVal(v)) return true;
          if (v.typeName === 'Promise' || v._promiseBox || v.resolutionValue || v.rejectionValue) return true;
          return false;
        };
        if (D.disjunctVariants(rawIter).every(isDefNonIterable)) {
          return { state, value: wrapPromiseValue(null, loc, D.opaque([], 'TypeError', loc)) };
        }
        const iter = rawIter;
        let iterElems = null;
        let iterExact = false;
        let iterMayReject = false;
        let iterRejErr = null;
        if (iter && iter.kind === D.V.CONCRETE && typeof iter.value === 'string') {
          iterExact = true;
          iterElems = [];
          const chars = Array.from(iter.value);
          for (let ci = 0; ci < chars.length; ci++) {
            let cv = D.withFormula(D.concrete(chars[ci], 'string', loc, iter.labels), SMT.mkConst(chars[ci]));
            if (iter.assumptionIds && iter.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, iter.assumptionIds);
            iterElems.push(cv);
          }
        } else if (iter && iter.kind === D.V.OBJECT && iter.objId) {
          const c = D.overlayGet(state.heap, iter.objId);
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
          } else if (c && isMapCell(iter, c)) {
            const me = collectMapEntries(c);
            iterExact = me.exact;
            iterElems = [];
            for (let i = 0; i < me.entries.length; i++) {
              const pair = allocArrayFromValues(ctx, state, instr, 'pm' + i, [me.entries[i].key, me.entries[i].val], 2, loc);
              state = pair.state;
              iterElems.push(pair.ref);
            }
            if (me.anyVal) {
              const anyPair = allocArrayFromValues(ctx, state, instr, 'pma', [D.opaque([], null, loc), me.anyVal], 2, loc);
              state = anyPair.state;
              iterElems.push(anyPair.ref);
            }
          } else if (c) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(state);
            ctx.step.instrThrew = false;
            const customIt = await materializeCustomIterable(ctx, callSt, instr, iter, false, loc);
            const itThrown = customIt ? D.pendingThrown(customIt.state) : null;
            const itDefThrew = ctx.step.instrThrew || !!(customIt && D.isDefiniteThrow(customIt.state));
            ctx.step.instrThrew = prevFlag;
            if (customIt) {
              state = D.withThrows(customIt.state, prevThrows);
              if (itDefThrew) {
                return { state, value: wrapPromiseValue(null, loc, itThrown || D.opaque([], 'TypeError', loc)) };
              }
              if (itThrown) {
                iterMayReject = true;
                iterRejErr = itThrown;
              }
              iterExact = customIt.exact;
              iterElems = customIt.items.slice();
            } else if (c.kind !== 'Proxy' && !D.cellMeta(c, 'opaqueSource') && !D.cellMeta(c, 'any')) {
              return { state, value: wrapPromiseValue(null, loc, D.opaque([], 'TypeError', loc)) };
            }
          }
        }
        if (iterElems !== null) {
          const outcomes = [];
          for (let i = 0; i < iterElems.length; i++) {
            const o = await extractPromiseOutcomes(ctx, state, instr, iterElems[i], loc, 'pc' + i);
            state = o.state;
            outcomes.push(o);
          }
          if (m === 'race') {
            if (outcomes.length === 0 && iterExact) {
              return { state, value: iterMayReject ? wrapPromiseValue(null, loc, iterRejErr) : D.opaque([], 'Promise', loc) };
            }
            let joinedFul = null;
            let joinedRej = iterRejErr;
            for (let i = 0; i < outcomes.length; i++) {
              if (outcomes[i].canFulfill && outcomes[i].fulVal) {
                joinedFul = joinedFul ? D.join(joinedFul, outcomes[i].fulVal, ctx.typeDB) : outcomes[i].fulVal;
              }
              if (outcomes[i].canReject && outcomes[i].rejVal) {
                joinedRej = joinedRej ? D.join(joinedRej, outcomes[i].rejVal, ctx.typeDB) : outcomes[i].rejVal;
              }
            }
            if (!joinedFul && !joinedRej) {
              return { state, value: D.opaque([], 'Promise', loc) };
            }
            return { state, value: wrapPromiseValue(joinedFul, loc, joinedRej) };
          }
          if (m === 'any') {
            const buildAggError = (rejElems, exactErrs) => {
              const errArr = allocArrayFromValues(ctx, state, instr, 'pae', rejElems, exactErrs ? rejElems.length : null, loc);
              state = errArr.state;
              const reachedRej = collectReachableHeapTaint(state, rejElems);
              const eid = siteObjId(ctx, state, instr, 'pagg');
              const ecell = Object.freeze({
                kind: 'Error',
                typeName: 'AggregateError',
                fields: Object.freeze({
                  name: D.concrete('AggregateError', 'string', loc),
                  message: D.concrete('All promises were rejected', 'string', loc),
                  errors: errArr.ref,
                }),
                origin: loc,
              });
              state = writeHeapCell(state, eid, ecell);
              let eref = D.objectRef(eid, 'AggregateError', loc);
              if (reachedRej.labels.size > 0) eref = D.withLabels(eref, reachedRej.labels);
              if (reachedRej.chainIds.length > 0) eref = D.withAssumptionIds(eref, reachedRej.chainIds);
              return eref;
            };
            if (outcomes.length === 0 && iterExact) {
              const agg = buildAggError([], true);
              const rej = iterRejErr ? D.join(iterRejErr, agg, ctx.typeDB) : agg;
              return { state, value: wrapPromiseValue(null, loc, rej) };
            }
            let joinedFul = null;
            const rejElems = [];
            let allCanReject = !iterExact || outcomes.length === 0;
            if (iterExact && outcomes.length > 0) {
              allCanReject = outcomes.every(o => o.canReject);
            }
            for (let i = 0; i < outcomes.length; i++) {
              if (outcomes[i].canFulfill && outcomes[i].fulVal) {
                joinedFul = joinedFul ? D.join(joinedFul, outcomes[i].fulVal, ctx.typeDB) : outcomes[i].fulVal;
              }
              if (outcomes[i].canReject && outcomes[i].rejVal) {
                rejElems.push(outcomes[i].rejVal);
              }
            }
            let aggRej = iterRejErr;
            if (allCanReject || !joinedFul) {
              const agg = buildAggError(rejElems, iterExact && rejElems.length === outcomes.length);
              aggRej = aggRej ? D.join(aggRej, agg, ctx.typeDB) : agg;
            }
            return { state, value: wrapPromiseValue(joinedFul, loc, aggRej) };
          }
          if (m === 'all') {
            let anyDefReject = false;
            let joinedRej = iterRejErr;
            const outElems = [];
            for (let i = 0; i < outcomes.length; i++) {
              const o = outcomes[i];
              if (o.definiteReject && iterExact) anyDefReject = true;
              if (o.canReject && o.rejVal) {
                joinedRej = joinedRej ? D.join(joinedRej, o.rejVal, ctx.typeDB) : o.rejVal;
              }
              if (o.canFulfill && o.fulVal) {
                outElems.push(o.fulVal);
              } else {
                outElems.push(D.concrete(undefined, undefined, loc));
              }
            }
            if (anyDefReject) {
              return { state, value: wrapPromiseValue(null, loc, joinedRej || D.opaque([], null, loc)) };
            }
            const arr = allocArrayFromValues(ctx, state, instr, 'pa', outElems, iterExact ? outElems.length : null, loc);
            state = arr.state;
            const taintInputs = joinedRej ? outElems.concat([joinedRej]) : outElems;
            const reached = collectReachableHeapTaint(state, taintInputs);
            let p = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
            const patch = { resolutionValue: arr.ref };
            if (joinedRej) patch.rejectionValue = joinedRej;
            p = Object.freeze(Object.assign({}, p, patch));
            return { state, value: p };
          }
          // Promise.allSettled
          const allocSettledObj = (tag, statusStr, fieldName, fieldVal) => {
            const sf = Object.create(null);
            sf.status = D.concrete(statusStr, 'string', loc);
            sf[fieldName] = fieldVal;
            const sid = siteObjId(ctx, state, instr, tag);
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
          for (let i = 0; i < outcomes.length; i++) {
            const o = outcomes[i];
            if (o.canFulfill && !o.canReject) {
              outElems.push(allocSettledObj('ps' + i, 'fulfilled', 'value', o.fulVal));
            } else if (!o.canFulfill && o.canReject) {
              outElems.push(allocSettledObj('ps' + i, 'rejected', 'reason', o.rejVal));
            } else if (o.canFulfill && o.canReject) {
              const fRef = allocSettledObj('psf' + i, 'fulfilled', 'value', o.fulVal);
              const rRef = allocSettledObj('psr' + i, 'rejected', 'reason', o.rejVal);
              outElems.push(D.disjunct([fRef, rRef], loc));
            } else {
              outElems.push(allocSettledObj('ps' + i, 'fulfilled', 'value', D.concrete(undefined, undefined, loc)));
            }
          }
          const arr = allocArrayFromValues(ctx, state, instr, 'pa', outElems, iterExact ? outElems.length : null, loc);
          state = arr.state;
          const reached = collectReachableHeapTaint(state, iterRejErr ? outElems.concat([iterRejErr]) : outElems);
          let p = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
          const patch = { resolutionValue: arr.ref };
          if (iterRejErr) patch.rejectionValue = iterRejErr;
          p = Object.freeze(Object.assign({}, p, patch));
          return { state, value: p };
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

    // Boxed primitive wrapper objects (`new String(v)`): `valueOf` and `toString`
    // return the internal `[[PrimitiveValue]]` per ECMA-262 §22.1.3.28 / §22.1.3.34.
    if (tv.kind === D.V.OBJECT && tv.objId && state && state.heap) {
      const bc = D.overlayGet(state.heap, tv.objId);
      if (bc && bc.kind === 'RegExp' && m === 'toString') {
        const rm = D.cellMeta(bc, 'regexVal');
        if (rm && rm.kind === D.V.CONCRETE && rm.value && typeof rm.value === 'object') {
          const src = RX.regexSourceOf(rm.value);
          if (src) {
            const s = '/' + (src.pattern || '(?:)') + '/' + (src.flags || '');
            let out = D.withFormula(D.concrete(s, 'string', loc, rm.labels), SMT.mkConst(s));
            if (rm.assumptionIds && rm.assumptionIds.length > 0) out = D.withAssumptionIds(out, rm.assumptionIds);
            return { state, value: out };
          }
        }
      }
      const bp = D.cellMeta(bc, 'primitiveValue');
      if (bp && bp.kind !== D.V.BOTTOM) {
        if (m === 'valueOf' || (m === 'toString' && tv.typeName === 'String')) {
          return { state, value: bp };
        }
        tv = bp;
      }
    }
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
    materializeJsonValue,
    applyBuiltinGlobalCall,
    handleFunctionAndPromise,
    handleStatics,
    handlePrimitives,
  };
}

module.exports = { createCoreBuiltins };
