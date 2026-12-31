// transfer/construct/spread-args.js — SpreadElement argument expansion,
// widened-tail WeakMap metadata, and rest-parameter Array allocation.
//
// Strictly iterative, zero catch clauses, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { iteratedElementTypeForValue } = require('../primitives.js');

// WeakMap metadata attached to expanded argument arrays produced by
// `expandSpreadArgs` when an unknown-length iterable was spread. Keeps
// `effectiveArgs` a plain JS Array while allowing formal-parameter binding,
// `...rest`, and `arguments` to preserve widened element taint and min length.
const _spreadTailMeta = new WeakMap();

function withSpreadTail(args, tail, tailStart, minLen, exactMaxLen) {
  _spreadTailMeta.set(args, exactMaxLen != null
    ? Object.freeze({ tail, tailStart, minLen, exactMaxLen })
    : Object.freeze({ tail, tailStart, minLen }));
  return args;
}

function getSpreadTail(args) {
  return (args && _spreadTailMeta.get(args)) || null;
}

function createSpreadArgs(deps) {
  const {
    hasOwn, unwrapPromiseValue, collectReachableHeapTaint, invokeCalleeValue,
    isArrayCell, isMapCell, isSetCell, isGeneratorCell,
    collectSetElements, collectMapEntries, collectWebPairEntries, inspectArrayCell,
    allocArrayFromValues, siteObjId, markMayThrow, markDefiniteThrow,
    materializeCustomIterable, isDefinitelyNonIterablePrim, isLiveEmptyDomCollection,
  } = deps;

  // expandSpreadArgs — expand SpreadElement positions in a call's
  // argument list into positional arguments, invoking ECMAScript iteration
  // (`materializeCustomIterable`) for custom iterables and Proxies, and
  // attaching WeakMap widened-tail metadata whenever an unknown-length
  // iterable is spread.
  //
  // Sync-first for single trailing spread of a plain non-Proxy Array/Arguments/
  // TypedArray (or any plain non-Proxy array-like cell when `opts.arrayLike` is
  // set) without getters, keeping hot `Function.prototype.apply` and `fn(...a)`
  // calls on `worklist._driveSync` without allocating microtasks/Promises.
  function expandOpaqueCollectionVariant(ctx, state, v, loc, arrayLike) {
    if (!v || v.kind !== D.V.OPAQUE || !v.typeName || (v.typeNames && v.typeNames.size > 1)) return null;
    if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
        v.typeName === 'BigInt' || v.typeName === 'Symbol' ||
        v.typeName === 'URLSearchParams' || v.typeName === 'Headers' || v.typeName === 'FormData' ||
        v.typeName === 'Map' || v.typeName === 'Set') {
      return null;
    }
    if (!arrayLike && ctx && ctx.opaque && ctx.opaque.metaMutated) return null;
    const elemType = iteratedElementTypeForValue(ctx, v);
    if (!elemType) return null;
    if (isLiveEmptyDomCollection(state, v)) {
      return { kind: 'exact', items: [] };
    }
    if ((v.typeName === 'NodeList' || v.typeName === 'HTMLCollection') &&
        typeof v.domCell === 'string' && v.domCell.startsWith('celchild:celdoc:parsed-html:') &&
        state && state.heap) {
      D.noteAuxMetaRead(state.heap, v.domCell, D.AUX_META_DOM_SUBTREE);
      const pc = D.overlayGetStruct(state.heap, v.domCell);
      const pTags = pc && pc.meta ? pc.meta.domParsedTags : null;
      if (pTags && pTags.kind === D.V.CONCRETE && pTags.value === '') {
        return { kind: 'exact', items: [] };
      }
    }
    if (v.typeName === 'NamedNodeMap' && typeof v.domCell === 'string' &&
        v.domCell.startsWith('celchild:celdoc:parsed-html:') && v.domCell.endsWith('.attributes') &&
        state && state.heap) {
      const baseCid = v.domCell.slice(0, -'.attributes'.length);
      D.noteAuxMetaRead(state.heap, baseCid, D.AUX_META_DOM_SUBTREE);
      const pc = D.overlayGetStruct(state.heap, baseCid);
      const pNames = pc && pc.meta ? pc.meta.domParsedAttrNames : null;
      if (pNames && pNames.kind === D.V.CONCRETE && pNames.value === '') {
        return { kind: 'exact', items: [] };
      }
    }
    let elem = D.opaque(v.assumptionIds || [], elemType, loc, v.labels);
    if ((v.typeName === 'NodeList' || v.typeName === 'HTMLCollection') &&
        typeof v.domCell === 'string' && v.domCell.startsWith('celchild:')) {
      elem = D.withDomCell(elem, v.domCell.replace(/\.(?:childNodes|children)$/, ''));
      if (v.domHtml) {
        elem = Object.freeze(Object.assign({}, elem, { domHtml: v.domHtml }));
      }
    } else if (v.typeName === 'NamedNodeMap' && typeof v.domCell === 'string' &&
        v.domCell.startsWith('celchild:celdoc:parsed-html:') && v.domCell.endsWith('.attributes')) {
      elem = D.withDomCell(elem, v.domCell + '[*]');
    } else if ((v.typeName === 'NodeList' || v.typeName === 'HTMLCollection') && v.domMainDoc === true) {
      elem = Object.freeze(Object.assign({}, elem, { domMainDoc: true }));
    }
    const via = (v._via && v._via.length > 0) ? v._via : null;
    if (via) elem = D.attachViaIfFlowCarrier(elem, via);
    return { kind: 'widened', prefix: [], tail: elem, minLen: 0, mayThrow: false };
  }

  function expandSpreadArgs(ctx, state, instr, argValues, spreadAt, loc, opts) {
    if (!spreadAt || spreadAt.length === 0) return { state, args: argValues, threw: false };
    const arrayLike = !!(opts && opts.arrayLike);
    if (spreadAt.length === 1 && spreadAt[0] === argValues.length - 1) {
      const spreadIdx = spreadAt[0];
      const src = unwrapPromiseValue(argValues[spreadIdx]);
      const trySyncVariant = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return null;
        if (v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(state.heap, v.objId);
          const isPlainExpandable = !!(
            cell && cell.kind !== 'Proxy' && cell.fields && !cell.getters && (
              arrayLike || cell.kind === 'Array' || cell.kind === 'Arguments' || cell.kind === 'TypedArray'
            )
          );
          if (!isPlainExpandable) return null;
          const info = inspectArrayCell(cell);
          const via = (v._via && v._via.length > 0) ? v._via : null;
          if (info.exactLen !== null && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any')) {
            const items = [];
            for (let j = 0; j < info.exactLen; j++) {
              const k = String(j);
              let el = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
              if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) {
                el = D.join(el, D.concrete(undefined, undefined, loc));
              }
              if (via) el = D.attachViaIfFlowCarrier(el, via);
              items.push(el);
            }
            return { kind: 'exact', items };
          }
          let tail = info.joinedElems || D.cellMeta(cell, 'any') || null;
          if (!tail) tail = D.opaque([], null, loc);
          if (via) tail = D.attachViaIfFlowCarrier(tail, via);
          const loLen = (cell.fields.length && cell.fields.length.kind === D.V.INTERVAL && cell.fields.length.lo > 0)
            ? Math.floor(cell.fields.length.lo) : 0;
          return { kind: 'widened', prefix: [], tail, minLen: loLen };
        }
        return expandOpaqueCollectionVariant(ctx, v, loc, arrayLike);
      };
      if (src && src.kind !== D.V.DISJUNCT) {
        const res = trySyncVariant(src);
        if (res) {
          const out = spreadIdx > 0 ? argValues.slice(0, spreadIdx) : [];
          if (res.kind === 'exact') {
            for (let j = 0; j < res.items.length; j++) out.push(res.items[j]);
            return { state, args: out, threw: false };
          }
          out.push(res.tail);
          withSpreadTail(out, res.tail, spreadIdx, spreadIdx + res.minLen);
          return { state, args: out, threw: false };
        }
      } else if (src && src.kind === D.V.DISJUNCT && Array.isArray(src.variants) && src.variants.length > 0) {
        const okRes = [];
        let allSync = true;
        for (let vi = 0; vi < src.variants.length; vi++) {
          const r = trySyncVariant(src.variants[vi]);
          if (!r) { allSync = false; break; }
          okRes.push(r);
        }
        if (allSync && okRes.length > 0) {
          const out = spreadIdx > 0 ? argValues.slice(0, spreadIdx) : [];
          let allExact = true;
          let minExactLen = Infinity;
          let maxExactLen = 0;
          for (let k = 0; k < okRes.length; k++) {
            if (okRes[k].kind !== 'exact') { allExact = false; break; }
            const len = okRes[k].items.length;
            if (len < minExactLen) minExactLen = len;
            if (len > maxExactLen) maxExactLen = len;
          }
          if (allExact) {
            const undefVal = D.concrete(undefined, undefined, loc);
            for (let j = 0; j < maxExactLen; j++) {
              let joined = null;
              for (let k = 0; k < okRes.length; k++) {
                const el = j < okRes[k].items.length ? okRes[k].items[j] : undefVal;
                joined = joined ? D.join(joined, el) : el;
              }
              out.push(joined || undefVal);
            }
            if (minExactLen < maxExactLen) {
              withSpreadTail(out, undefVal, spreadIdx + maxExactLen, spreadIdx + minExactLen, spreadIdx + maxExactLen);
            }
            return { state, args: out, threw: false };
          }
          let sharedPrefix = Infinity;
          for (let k = 0; k < okRes.length; k++) {
            const pLen = okRes[k].kind === 'exact' ? okRes[k].items.length : okRes[k].prefix.length;
            if (pLen < sharedPrefix) sharedPrefix = pLen;
          }
          if (!Number.isFinite(sharedPrefix)) sharedPrefix = 0;
          for (let j = 0; j < sharedPrefix; j++) {
            let joined = null;
            for (let k = 0; k < okRes.length; k++) {
              const el = okRes[k].kind === 'exact' ? okRes[k].items[j] : okRes[k].prefix[j];
              joined = joined ? D.join(joined, el) : el;
            }
            out.push(joined || D.concrete(undefined, undefined, loc));
          }
          let vMinRest = Infinity;
          let restJoined = null;
          for (let k = 0; k < okRes.length; k++) {
            const r = okRes[k];
            if (r.kind === 'exact') {
              const rem = Math.max(0, r.items.length - sharedPrefix);
              if (rem < vMinRest) vMinRest = rem;
              for (let j = sharedPrefix; j < r.items.length; j++) {
                restJoined = restJoined ? D.join(restJoined, r.items[j]) : r.items[j];
              }
            } else {
              const rem = Math.max(0, r.minLen - sharedPrefix);
              if (rem < vMinRest) vMinRest = rem;
              if (r.tail) restJoined = restJoined ? D.join(restJoined, r.tail) : r.tail;
            }
          }
          if (!Number.isFinite(vMinRest)) vMinRest = 0;
          const tailVal = restJoined || D.concrete(undefined, undefined, loc);
          const tailStart = out.length;
          out.push(tailVal);
          withSpreadTail(out, tailVal, tailStart, tailStart + vMinRest);
          return { state, args: out, threw: false };
        }
      }
    }
    return expandSpreadArgsAsync(ctx, state, instr, argValues, spreadAt, loc, opts);
  }

  async function expandSpreadArgsAsync(ctx, state, instr, argValues, spreadAt, loc, opts) {
    const arrayLike = !!(opts && opts.arrayLike);
    const out = [];
    const spreadSet = new Set(spreadAt);
    let hasWidened = false;
    let tailStart = 0;
    let minLen = 0;
    let widenedTail = null;
    const addWidened = (val, addMin) => {
      if (!hasWidened) {
        hasWidened = true;
        tailStart = out.length;
      }
      minLen += addMin;
      widenedTail = widenedTail ? D.join(widenedTail, val) : val;
    };

    const expandSingleVariant = async (v, tagIdx) => {
      if (!v || v.kind === D.V.BOTTOM) return { kind: 'throw' };
      if (arrayLike) {
        // ECMA-262 §7.3.19 CreateListFromArrayLike: non-objects throw TypeError.
        if (isDefinitelyNonIterablePrim(v, false)) return { kind: 'throw' };
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
            v.values.every(x => x === null || x === undefined || (typeof x !== 'object' && typeof x !== 'function'))) {
          return { kind: 'throw' };
        }
        if (v.kind === D.V.OPAQUE && v.typeNames && v.typeNames.size > 0) {
          let allPrim = true;
          for (const tn of v.typeNames) {
            if (tn !== 'String' && tn !== 'Number' && tn !== 'Boolean' && tn !== 'BigInt' && tn !== 'Symbol') {
              allPrim = false; break;
            }
          }
          if (allPrim) return { kind: 'throw' };
        }
        if (v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(state.heap, v.objId);
          if (cell && cell.kind !== 'Proxy' && cell.fields) {
            if (cell.getters && hasOwn(cell.getters, 'length')) {
              const lgr = await invokeCalleeValue(ctx, state, instr, cell.getters.length, v, [], loc);
              state = lgr.state;
              if (D.isDefiniteThrow(state)) {
                return { kind: 'throw', thrown: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
              }
            }
            const info = inspectArrayCell(cell);
            if (info.exactLen !== null && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any')) {
              const items = [];
              for (let j = 0; j < info.exactLen; j++) {
                const k = String(j);
                let el;
                if (cell.getters && hasOwn(cell.getters, k)) {
                  const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[k], v, [], loc);
                  state = gr.state;
                  if (D.isDefiniteThrow(state)) {
                    return { kind: 'throw', thrown: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                  }
                  el = gr.value;
                } else {
                  el = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
                }
                if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) {
                  el = D.join(el, D.concrete(undefined, undefined, loc));
                }
                items.push(el);
              }
              return { kind: 'exact', items };
            }
            let tail = info.joinedElems || D.cellMeta(cell, 'any') || null;
            if (cell.getters) {
              for (const gk in cell.getters) {
                if (!/^\d+$/.test(gk)) continue;
                const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[gk], v, [], loc);
                state = gr.state;
                tail = tail ? D.join(tail, gr.value) : gr.value;
              }
            }
            if (!tail) tail = D.opaque([], null, loc);
            const loLen = (cell.fields.length && cell.fields.length.kind === D.V.INTERVAL && cell.fields.length.lo > 0)
              ? Math.floor(cell.fields.length.lo) : 0;
            return { kind: 'widened', prefix: [], tail, minLen: loLen, mayThrow: false };
          }
        }
        const opqAl = expandOpaqueCollectionVariant(ctx, state, v, loc, true);
        if (opqAl) return opqAl;
        const reached = collectReachableHeapTaint(state, [v]);
        return {
          kind: 'widened',
          prefix: [],
          tail: D.opaque(reached.chainIds, null, loc, reached.labels),
          minLen: 0,
          mayThrow: true,
        };
      }

      if (v.kind === D.V.CONCRETE) {
        if (typeof v.value === 'string') {
          const items = [];
          for (const cp of v.value) {
            let ch = D.concrete(cp, 'string', loc, v.labels);
            if (v.assumptionIds) ch = D.withAssumptionIds(ch, v.assumptionIds);
            if (v.sanitizedFor) ch = D.withSanitizedFor(ch, v.sanitizedFor);
            items.push(ch);
          }
          return { kind: 'exact', items };
        }
        if (v.value === null || v.value === undefined || typeof v.value !== 'object') {
          return { kind: 'throw' };
        }
      }
      if (isDefinitelyNonIterablePrim(v, true)) {
        return { kind: 'throw' };
      }
      if ((v.kind === D.V.OPAQUE && v.typeName === 'String') || v.kind === D.V.STR_PATTERN) {
        return {
          kind: 'widened',
          prefix: [],
          tail: D.opaque(v.assumptionIds || [], 'String', loc, v.labels),
          minLen: 0,
          mayThrow: false,
        };
      }
      const web = collectWebPairEntries(ctx, state, v, loc);
      if (web) {
        const wc = (v.kind === D.V.OBJECT && v.objId) ? D.overlayGet(state.heap, v.objId) : null;
        const isExact = !web.hasTainted && !(wc && (
          (wc.maybeAbsentEntries && wc.maybeAbsentEntries.size > 0) ||
          D.cellMeta(wc, 'any') || D.cellMeta(wc, 'keys') || D.cellMeta(wc, 'tainted')
        ));
        if (isExact) {
          const items = [];
          for (let j = 0; j < web.entries.length; j++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'spwp' + tagIdx + '_' + j, [web.entries[j].key, web.entries[j].val], 2, loc
            );
            state = pair.state;
            items.push(pair.ref);
          }
          return { kind: 'exact', items };
        }
        let jKey = wc ? (D.cellMeta(wc, 'keys') || null) : null;
        let jVal = wc ? (D.cellMeta(wc, 'any') || null) : null;
        for (let j = 0; j < web.entries.length; j++) {
          jKey = jKey ? D.join(jKey, web.entries[j].key) : web.entries[j].key;
          jVal = jVal ? D.join(jVal, web.entries[j].val) : web.entries[j].val;
        }
        if (web.hasTainted) {
          const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
          jKey = jKey ? D.join(jKey, tv) : tv;
          jVal = jVal ? D.join(jVal, tv) : tv;
        }
        const dynPair = allocArrayFromValues(
          ctx, state, instr, 'spwpd' + tagIdx,
          [jKey || D.opaque([], 'String', loc), jVal || D.opaque([], 'String', loc)], 2, loc
        );
        state = dynPair.state;
        return { kind: 'widened', prefix: [], tail: dynPair.ref, minLen: 0, mayThrow: false };
      }
      if (v.kind === D.V.OBJECT && v.objId) {
        const cell = D.overlayGet(state.heap, v.objId);
        if (cell && (isSetCell(v, cell) || isGeneratorCell(v, cell))) {
          const se = collectSetElements(cell);
          if (se.exact) return { kind: 'exact', items: se.items };
          let tail = D.cellMeta(cell, 'any') || null;
          for (let j = 0; j < se.items.length; j++) {
            tail = tail ? D.join(tail, se.items[j]) : se.items[j];
          }
          if (!tail) tail = D.opaque([], null, loc);
          return { kind: 'widened', prefix: [], tail, minLen: 0, mayThrow: false };
        }
        if (cell && isMapCell(v, cell)) {
          const me = collectMapEntries(cell, loc);
          const isExact = !me.hasDynamic && !(cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0);
          if (isExact) {
            const items = [];
            for (let j = 0; j < me.entries.length; j++) {
              const pair = allocArrayFromValues(
                ctx, state, instr, 'spmp' + tagIdx + '_' + j, [me.entries[j].key, me.entries[j].val], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
            return { kind: 'exact', items };
          }
          let jKey = D.cellMeta(cell, 'keys') || null;
          let jVal = D.cellMeta(cell, 'any') || null;
          for (let j = 0; j < me.entries.length; j++) {
            jKey = jKey ? D.join(jKey, me.entries[j].key) : me.entries[j].key;
            jVal = jVal ? D.join(jVal, me.entries[j].val) : me.entries[j].val;
          }
          const dynPair = allocArrayFromValues(
            ctx, state, instr, 'spmpd' + tagIdx,
            [jKey || D.opaque([], null, loc), jVal || D.opaque([], null, loc)], 2, loc
          );
          state = dynPair.state;
          return { kind: 'widened', prefix: [], tail: dynPair.ref, minLen: 0, mayThrow: false };
        }
        if (cell && (isArrayCell(v, cell) || cell.kind === 'Arguments' || cell.kind === 'TypedArray') && cell.fields) {
          const info = inspectArrayCell(cell);
          if (info.exactLen !== null && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any')) {
            const items = [];
            for (let j = 0; j < info.exactLen; j++) {
              const k = String(j);
              let el;
              if (cell.getters && hasOwn(cell.getters, k)) {
                const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[k], v, [], loc);
                state = gr.state;
                el = gr.value;
              } else {
                el = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
              }
              if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) {
                el = D.join(el, D.concrete(undefined, undefined, loc));
              }
              items.push(el);
            }
            return { kind: 'exact', items };
          }
          let tail = info.joinedElems || D.cellMeta(cell, 'any') || null;
          if (cell.getters) {
            for (const gk in cell.getters) {
              if (!/^\d+$/.test(gk)) continue;
              const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[gk], v, [], loc);
              state = gr.state;
              tail = tail ? D.join(tail, gr.value) : gr.value;
            }
          }
          if (!tail) tail = D.opaque([], null, loc);
          const loLen = (cell.fields.length && cell.fields.length.kind === D.V.INTERVAL && cell.fields.length.lo > 0)
            ? Math.floor(cell.fields.length.lo) : 0;
          return { kind: 'widened', prefix: [], tail, minLen: loLen, mayThrow: false };
        }
        if (cell) {
          const customIt = await materializeCustomIterable(ctx, state, instr, v, false, loc);
          if (customIt) {
            state = customIt.state;
            if (customIt.exact) return { kind: 'exact', items: customIt.items };
            let tail = null;
            for (let j = 0; j < customIt.items.length; j++) {
              tail = tail ? D.join(tail, customIt.items[j]) : customIt.items[j];
            }
            if (!tail) tail = D.opaque([], null, loc);
            return { kind: 'widened', prefix: [], tail, minLen: 0, mayThrow: false };
          }
        }
      }
      const opqIt = expandOpaqueCollectionVariant(ctx, state, v, loc, false);
      if (opqIt) return opqIt;
      const reached = collectReachableHeapTaint(state, [v]);
      return {
        kind: 'widened',
        prefix: [],
        tail: D.opaque(reached.chainIds, null, loc, reached.labels),
        minLen: 0,
        mayThrow: true,
      };
    };

    for (let i = 0; i < argValues.length; i++) {
      if (!spreadSet.has(i)) {
        out.push(argValues[i]);
        if (!hasWidened) minLen++;
        else addWidened(argValues[i], 1);
        continue;
      }
      const src = unwrapPromiseValue(argValues[i]);
      const variants = (src && src.kind === D.V.DISJUNCT && Array.isArray(src.variants))
        ? src.variants : [src];
      const okRes = [];
      let throwsCount = 0;
      let thrownErr = null;
      let anyMayThrow = false;
      for (let vi = 0; vi < variants.length; vi++) {
        const vv = variants[vi];
        const res = await expandSingleVariant(vv, i + '_' + vi);
        if (res.kind === 'throw') {
          throwsCount++;
          if (res.thrown) thrownErr = thrownErr ? D.join(thrownErr, res.thrown, ctx.typeDB) : res.thrown;
        } else {
          if (vv && vv._via && vv._via.length > 0) {
            if (res.kind === 'exact' && Array.isArray(res.items)) {
              res.items = res.items.map(it => D.attachViaIfFlowCarrier(it, vv._via));
            } else if (res.kind === 'widened') {
              if (Array.isArray(res.prefix)) res.prefix = res.prefix.map(it => D.attachViaIfFlowCarrier(it, vv._via));
              if (res.tail) res.tail = D.attachViaIfFlowCarrier(res.tail, vv._via);
            }
          }
          if (res.mayThrow) anyMayThrow = true;
          okRes.push(res);
        }
      }
      if (okRes.length === 0) {
        state = markDefiniteThrow(ctx, state, thrownErr || D.opaque([], 'TypeError', loc), loc);
        return { state, args: out, threw: true };
      }
      if (throwsCount > 0 || anyMayThrow) {
        state = markMayThrow(state);
      }
      let allExact = true;
      let sharedLen = null;
      let minExactLen = Infinity;
      let maxExactLen = 0;
      for (let k = 0; k < okRes.length; k++) {
        if (okRes[k].kind !== 'exact') { allExact = false; break; }
        const len = okRes[k].items.length;
        if (len < minExactLen) minExactLen = len;
        if (len > maxExactLen) maxExactLen = len;
        if (sharedLen === null) sharedLen = len;
        else if (sharedLen !== len) sharedLen = -1;
      }
      if (allExact && sharedLen !== null && sharedLen >= 0) {
        for (let j = 0; j < sharedLen; j++) {
          let joined = null;
          for (let k = 0; k < okRes.length; k++) {
            const el = okRes[k].items[j];
            joined = joined ? D.join(joined, el) : el;
          }
          const v = joined || D.concrete(undefined, undefined, loc);
          out.push(v);
          if (!hasWidened) minLen++;
          else addWidened(v, 1);
        }
        continue;
      }
      // Single trailing mixed-length exact spread (e.g. `fn.apply(this, undef | [a, b])`
      // or `fn(...([a] | [a, b]))`): join positionally up to `maxExactLen`, padding
      // shorter variants with `undefined`, and attach `exactMaxLen` so parameter
      // positions are never cross-contaminated while `arguments.length` / `...rest`
      // preserve exact `[minLen, exactMaxLen]` bounds.
      if (allExact && !hasWidened && i === argValues.length - 1 &&
          Number.isFinite(minExactLen) && minExactLen < maxExactLen) {
        const undefVal = D.concrete(undefined, undefined, loc);
        const baseLen = out.length;
        for (let j = 0; j < maxExactLen; j++) {
          let joined = null;
          for (let k = 0; k < okRes.length; k++) {
            const el = j < okRes[k].items.length ? okRes[k].items[j] : undefVal;
            joined = joined ? D.join(joined, el) : el;
          }
          out.push(joined || undefVal);
        }
        withSpreadTail(out, undefVal, baseLen + maxExactLen, baseLen + minExactLen, baseLen + maxExactLen);
        return { state, args: out, threw: false };
      }
      // Mixed lengths or widened iterable: preserve any shared exact prefix,
      // then switch into widened-tail mode.
      let sharedPrefix = 0;
      if (!hasWidened) {
        sharedPrefix = Infinity;
        for (let k = 0; k < okRes.length; k++) {
          const pLen = okRes[k].kind === 'exact' ? okRes[k].items.length : okRes[k].prefix.length;
          if (pLen < sharedPrefix) sharedPrefix = pLen;
        }
        if (!Number.isFinite(sharedPrefix)) sharedPrefix = 0;
        for (let j = 0; j < sharedPrefix; j++) {
          let joined = null;
          for (let k = 0; k < okRes.length; k++) {
            const el = okRes[k].kind === 'exact' ? okRes[k].items[j] : okRes[k].prefix[j];
            joined = joined ? D.join(joined, el) : el;
          }
          out.push(joined || D.concrete(undefined, undefined, loc));
          minLen++;
        }
      }
      let vMinRest = Infinity;
      let restJoined = null;
      for (let k = 0; k < okRes.length; k++) {
        const r = okRes[k];
        if (r.kind === 'exact') {
          const rem = Math.max(0, r.items.length - sharedPrefix);
          if (rem < vMinRest) vMinRest = rem;
          for (let j = sharedPrefix; j < r.items.length; j++) {
            restJoined = restJoined ? D.join(restJoined, r.items[j]) : r.items[j];
          }
        } else {
          const rem = Math.max(0, r.minLen - sharedPrefix);
          if (rem < vMinRest) vMinRest = rem;
          for (let j = sharedPrefix; j < r.prefix.length; j++) {
            restJoined = restJoined ? D.join(restJoined, r.prefix[j]) : r.prefix[j];
          }
          if (r.tail) {
            restJoined = restJoined ? D.join(restJoined, r.tail) : r.tail;
          }
        }
      }
      if (!Number.isFinite(vMinRest)) vMinRest = 0;
      const tailVal = restJoined || D.concrete(undefined, undefined, loc);
      addWidened(tailVal, vMinRest);
      out.push(tailVal);
    }
    if (hasWidened) {
      withSpreadTail(out, widenedTail, tailStart, minLen);
    }
    return { state, args: out, threw: false };
  }

  // allocRestArray — create an Array-shaped heap cell keyed by call site.
  // When `spreadTail` is present with `exactMaxLen`, emits a bounded Array
  // (`length: [restMinLen, restMaxLen]` + `maybeAbsentFields`) without widening.
  // Otherwise when `spreadTail` is present, emits a widened Array with
  // `length: [minLen, ∞]` and `meta.any = spreadTail.tail` after exact elements.
  function allocRestArray(ctx, state, instr, values, loc, spreadTail, restIdx) {
    const objId = siteObjId(ctx, state, instr, 'r');
    const fields = Object.create(null);
    if (spreadTail) {
      const rIdx = restIdx || 0;
      const restTailStart = Math.max(0, spreadTail.tailStart - rIdx);
      const restMinLen = Math.max(0, spreadTail.minLen - rIdx);
      for (let i = 0; i < restTailStart && i < values.length; i++) {
        fields[String(i)] = values[i];
      }
      if (spreadTail.exactMaxLen != null) {
        const restMaxLen = Math.max(0, spreadTail.exactMaxLen - rIdx);
        fields.length = restMinLen === restMaxLen
          ? D.concrete(restMaxLen, 'number', loc)
          : D.interval(restMinLen, restMaxLen, loc, undefined, true);
        const cellObj = {
          kind: 'Array',
          fields: Object.freeze(fields),
          typeName: 'Array',
          origin: loc,
        };
        if (restMinLen < restMaxLen) {
          const ma = new Set();
          for (let i = restMinLen; i < restMaxLen; i++) ma.add(String(i));
          cellObj.maybeAbsentFields = D.freezeSet(ma);
        }
        const cell = Object.freeze(cellObj);
        const ref = D.objectRef(objId, 'Array', loc);
        return { objId, cell, ref };
      }
      fields.length = D.interval(restMinLen, Infinity, loc, undefined, true);
      const cell = Object.freeze({
        kind: 'Array',
        fields: Object.freeze(fields),
        meta: Object.freeze({
          widened: D.concrete(true, 'boolean', loc),
          any: spreadTail.tail,
        }),
        typeName: 'Array',
        origin: loc,
      });
      const ref = D.objectRef(objId, 'Array', loc);
      return { objId, cell, ref };
    }
    for (let i = 0; i < values.length; i++) {
      fields[String(i)] = values[i];
    }
    fields.length = D.concrete(values.length, 'number', loc);
    const cell = Object.freeze({
      kind: 'Array',
      fields: Object.freeze(fields),
      typeName: 'Array',
      origin: loc,
    });
    const ref = D.objectRef(objId, 'Array', loc);
    return { objId, cell, ref };
  }

  return {
    expandSpreadArgs,
    allocRestArray,
  };
}

module.exports = Object.freeze({
  createSpreadArgs,
  withSpreadTail,
  getSpreadTail,
});
