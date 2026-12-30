// transfer/eval-ops/coercion-iter.js — URLSearchParams serialization,
// ECMA-262 §7.1.1 ToPrimitive coercion, and custom iterable materialization.
//
// Extracted from `src/transfer/eval-ops.js`. Strictly iterative; zero catch clauses.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const GEN = require('../../generations.js');
const RX = require('../../regex.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const { isStringLikeValue, computeBinOp } = require('../operators.js');
const { getFunctionById } = require('../primitives.js');
const { checkBudget } = require('../../pipeline/context.js');

function createCoercionIter(deps) {
  const {
    ERROR_CTORS,
    DEFAULT_ITERATOR_METHOD,
    hasOwn,
    mergeLabelSets,
    unwrapPromiseValue,
    markMayThrow,
    markDefiniteThrow,
    raiseGeneratorThrow,
    propLookupForVariant,
    resolveProxyChain,
    invokeCalleeValue,
    isArrayCell,
    inspectArrayCell,
    isSetCell,
    isGeneratorCell,
    isMapCell,
    collectSetElements,
    collectMapEntries,
    allocArrayFromValues,
  } = deps;

  function serializeUrlSearchParamsValue(state, val, loc) {
    if (!val || val.kind !== D.V.OBJECT || !val.objId) return null;
    const cell = D.overlayGet(state.heap, val.objId);
    if (!cell || cell.kind !== 'URLSearchParams') return null;
    const entries = [];
    let allLabels = val.labels || D.EMPTY_LABELS;
    const idSet = new Set(val.assumptionIds || []);
    if (cell.entries) {
      for (const k in cell.entries) {
        const v = cell.entries[k];
        entries.push({ key: k, val: v });
        if (v && v.labels && v.labels.size > 0) allLabels = mergeLabelSets(allLabels, v.labels);
        if (v && v.assumptionIds) for (const id of v.assumptionIds) idSet.add(id);
      }
    }
    const anyVal = D.cellMeta(cell, 'any');
    const keysVal = D.cellMeta(cell, 'keys');
    const taintedVal = D.cellMeta(cell, 'tainted');
    const hasDyn = !!(anyVal || keysVal || taintedVal || (cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0));
    if (anyVal) {
      if (anyVal.labels && anyVal.labels.size > 0) {
        allLabels = mergeLabelSets(allLabels, anyVal.labels);
      }
      if (anyVal.assumptionIds) for (const id of anyVal.assumptionIds) idSet.add(id);
    }
    if (keysVal) {
      if (keysVal.labels && keysVal.labels.size > 0) {
        allLabels = mergeLabelSets(allLabels, keysVal.labels);
      }
      if (keysVal.assumptionIds) for (const id of keysVal.assumptionIds) idSet.add(id);
    }
    if (taintedVal) {
      allLabels = mergeLabelSets(allLabels, D.freezeSet(['url']));
    }
    const ids = Array.from(idSet);
    if (!hasDyn && entries.length === 0) {
      return D.concrete('', 'string', loc, allLabels);
    }
    if (!hasDyn) {
      const allConcrete = entries.every(e =>
        e.val && e.val.kind === D.V.CONCRETE &&
        (typeof e.val.value === 'string' || typeof e.val.value === 'number' || typeof e.val.value === 'boolean')
      );
      if (allConcrete) {
        const sp = new URLSearchParams();
        for (const e of entries) sp.append(e.key, String(e.val.value));
        let out = D.concrete(sp.toString(), 'string', loc, allLabels);
        if (ids.length > 0) out = D.withAssumptionIds(out, ids);
        return out;
      }
      // Build maximal static prefix up to the first symbolic value and static
      // suffix after the last symbolic value so query keys (`q=<*>`) and exact
      // origins survive string concatenation (`url + '?' + new URLSearchParams(...)`).
      let firstDyn = -1;
      let lastDyn = -1;
      for (let i = 0; i < entries.length; i++) {
        const ev = entries[i].val;
        const isConc = !!(ev && ev.kind === D.V.CONCRETE &&
          (typeof ev.value === 'string' || typeof ev.value === 'number' || typeof ev.value === 'boolean'));
        if (!isConc) {
          if (firstDyn < 0) firstDyn = i;
          lastDyn = i;
        }
      }
      const encKey = (k) => new URLSearchParams([[k, '']]).toString(); // yields `enc(k)=`
      const preParts = [];
      for (let i = 0; i < firstDyn; i++) {
        preParts.push(new URLSearchParams([[entries[i].key, String(entries[i].val.value)]]).toString());
      }
      const prefix = (preParts.length > 0 ? preParts.join('&') + '&' : '') + encKey(entries[firstDyn].key);
      const sufParts = [];
      for (let i = lastDyn + 1; i < entries.length; i++) {
        sufParts.push(new URLSearchParams([[entries[i].key, String(entries[i].val.value)]]).toString());
      }
      const suffix = sufParts.length > 0 ? '&' + sufParts.join('&') : '';
      let contains = null;
      if (lastDyn > firstDyn) {
        const segs = [];
        let run = '';
        for (let i = firstDyn + 1; i <= lastDyn; i++) {
          const ev = entries[i].val;
          const isConc = !!(ev && ev.kind === D.V.CONCRETE &&
            (typeof ev.value === 'string' || typeof ev.value === 'number' || typeof ev.value === 'boolean'));
          if (isConc) {
            run += '&' + new URLSearchParams([[entries[i].key, String(ev.value)]]).toString();
          } else {
            run += '&' + encKey(entries[i].key);
            segs.push(run);
            run = '';
          }
        }
        if (run) segs.push(run);
        if (segs.length > 0) contains = Object.freeze(segs);
      }
      let out = D.opaque(ids, 'String', loc, allLabels);
      if (allLabels.size > 0) out = D.withSanitizedFor(out, TF.NAMED_FACTS.urlSearchParams);
      if (prefix || suffix || contains) {
        const sp = { prefix, suffix };
        if (contains) sp.contains = contains;
        out = Object.freeze(Object.assign({}, out, {
          strPattern: Object.freeze(sp),
        }));
      }
      return out;
    }
    let out = D.opaque(ids, 'String', loc, allLabels);
    if (allLabels.size > 0) out = D.withSanitizedFor(out, TF.NAMED_FACTS.urlSearchParams);
    return out;
  }

  function replayReadLog(dst, src) {
    if (!dst || !src) return;
    for (const id of src) dst.add(id);
    if (src._full && dst._full) {
      for (const id of src._full) dst._full.add(id);
    }
    if (src._fields && dst._fields) {
      for (const [id, fset] of src._fields) {
        if (dst._full && dst._full.has(id)) continue;
        let df = dst._fields.get(id);
        if (!df) { df = new Set(); dst._fields.set(id, df); }
        for (const f of fset) df.add(f);
      }
    }
    if (src._auxMeta && dst._auxMeta) {
      for (const [id, bits] of src._auxMeta) {
        const prev = dst._auxMeta.get(id) || 0;
        if ((prev | bits) !== prev) dst._auxMeta.set(id, prev | bits);
      }
    }
    if (src._uwQueries && src._uwQueries.length > 0 && !(dst._full && dst._full.has('dom:__untracked_writes__'))) {
      if (!dst._uwQueries) {
        dst._uwQueries = [];
        dst._uwQueryKeys = new Set();
      }
      for (let i = 0; i < src._uwQueries.length; i++) {
        const q = src._uwQueries[i];
        const dk = q && q.dedupKey;
        if (dk) {
          if (dst._uwQueryKeys.has(dk)) continue;
          dst._uwQueryKeys.add(dk);
        }
        dst._uwQueries.push(q);
      }
    }
  }

  const NON_CALLABLE_OPAQUE_TYPES = D.freezeSet([
    'String', 'Number', 'Boolean', 'BigInt', 'Symbol', 'Array', 'Object',
    'RegExp', 'Date', 'Map', 'Set', 'WeakMap', 'WeakSet', 'Error',
    'TypeError', 'RangeError', 'ReferenceError', 'SyntaxError', 'URIError', 'EvalError',
    'ArrayBuffer', 'SharedArrayBuffer', 'DataView', 'Promise', 'URL', 'URLSearchParams',
  ]);

  function mayBeCallableForPrim(ctx, state, val, skipObjValueOf) {
    if (!val || val.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(val);
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
          vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
          vv.kind === D.V.KEY_LIST) {
        continue;
      }
      if (vv.kind === D.V.OBJECT) {
        const c = vv.objId && state.heap ? D.overlayGet(state.heap, vv.objId) : null;
        if (!c || c.kind === 'Proxy' || c.kind === 'Class' || c.kind === 'Function' ||
            vv.objId === 'builtin:Function.prototype') {
          return true;
        }
        continue;
      }
      if (vv.kind === D.V.BOUND_METHOD) {
        if (skipObjValueOf && vv.ownerType === 'Object' && vv.methodName === 'valueOf') continue;
        return true;
      }
      if (vv.kind === D.V.CLOSURE || vv.boundCall) return true;
      if (vv.kind === D.V.OPAQUE) {
        if (vv.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated))) continue;
        if (vv.typeName && NON_CALLABLE_OPAQUE_TYPES.has(vv.typeName) &&
            !(vv.typeNames && vv.typeNames.size > 1) && !vv.boundCall) {
          continue;
        }
        return true;
      }
      return true;
    }
    return false;
  }

  function hasUserCallableVariant(val) {
    if (!val || val.kind === D.V.BOTTOM) return false;
    if (val.kind !== D.V.DISJUNCT) return val.kind === D.V.CLOSURE || !!val.boundCall;
    const vs = val.variants;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (v && (v.kind === D.V.CLOSURE || v.boundCall)) return true;
    }
    return false;
  }

  const BUILTIN_TOSTRING_PROTOS = D.freezeSet([
    'builtin:Object.prototype',
    'builtin:Array.prototype',
    'builtin:Function.prototype',
    'builtin:String.prototype',
    'builtin:Number.prototype',
    'builtin:Boolean.prototype',
    'builtin:Error.prototype',
    'builtin:Date.prototype',
    'builtin:RegExp.prototype',
  ]);

  // Zero-allocation fast check proving `objVal` has no Proxy, no getter, no own
  // `toString`/`valueOf`/`[Symbol.toPrimitive]` override or deletion, and no
  // user closure in any `computedWrite`/`any`/`opaqueSource` along its prototype
  // chain, while every prototype branch reaches a standard built-in prototype
  // providing `toString`. Calls `D.overlayGet` on every visited cell so
  // `state.heap._readLog` stays exact.
  function fastCheckNoCustomToPrim(state, objVal) {
    if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId || !state || !state.heap) return false;
    const heap = state.heap;
    const queue = [objVal.objId];
    let seen = null;
    let qi = 0;
    while (qi < queue.length) {
      const curId = queue[qi++];
      if (qi > 1) {
        if (!seen) seen = new Set([objVal.objId]);
        if (seen.has(curId)) continue;
        seen.add(curId);
      }
      const c = D.overlayGet(heap, curId);
      if (!c) {
        if (BUILTIN_TOSTRING_PROTOS.has(curId)) continue;
        return false;
      }
      if (c.kind === 'Proxy' || c.protoUnknown || D.cellMeta(c, 'protoOpaque')) return false;
      if (c.getters && (hasOwn(c.getters, 'toString') || hasOwn(c.getters, 'valueOf'))) return false;
      if (c.symbolGetters && hasOwn(c.symbolGetters, 'toPrimitive')) return false;
      if (c.symbols && hasOwn(c.symbols, 'toPrimitive')) return false;
      if (c.fields && (hasOwn(c.fields, 'toString') || hasOwn(c.fields, 'valueOf'))) return false;
      if (c.deletedFields && (c.deletedFields.has('toString') || c.deletedFields.has('valueOf'))) return false;
      const cw = D.cellMeta(c, 'computedWrite');
      if (cw && hasUserCallableVariant(cw)) return false;
      const anyV = D.cellMeta(c, 'any');
      if (anyV && hasUserCallableVariant(anyV)) return false;
      const osV = D.cellMeta(c, 'opaqueSource');
      if (osV && hasUserCallableVariant(osV)) return false;
      if (BUILTIN_TOSTRING_PROTOS.has(curId)) continue;
      if (c.nullProto) return false;
      const protos = D.cellProtos(c);
      if (protos.length === 0) {
        queue.push('builtin:Object.prototype');
      } else {
        for (let pi = 0; pi < protos.length; pi++) {
          const pid = protos[pi];
          if (pid === null) return false;
          queue.push(pid);
        }
      }
    }
    return true;
  }

  // ECMA-262 §7.1.1 ToPrimitive(input, preferredType):
  //   1. If `input[Symbol.toPrimitive]` is a user callable, invoke it with `hint`.
  //   2. Try user-defined `toString` / `valueOf` in hint order (before built-in
  //      defaults, so instance overrides like `err.toString = fn` and Proxy
  //      `get` traps take precedence).
  //   3. Built-in fast paths (`URLSearchParams`, `URL`, `Error`, `Array`).
  // Sync-first: only returns a Promise when a Proxy `get` trap or user callable
  // (`Symbol.toPrimitive` / `toString` / `valueOf`) is invoked.
  function resolveCustomToPrimitive(ctx, state, instr, objVal, hint, loc) {
    if (objVal && objVal.kind === D.V.OBJECT && fastCheckNoCustomToPrim(state, objVal)) {
      return { state, handled: false, value: null };
    }
    const order = hint === 'string' ? ['toString', 'valueOf'] : ['valueOf', 'toString'];
    const finishAsync = async (curSt, startOi, anyMayYield, pendingSymRead, pendingFnRead) => {
      let st = curSt;
      let anyOrdinaryMayYieldPrim = anyMayYield;
      if (pendingSymRead) {
        const symRead = await pendingSymRead;
        st = symRead.state;
        if (symRead.revoked) return { state: st, handled: true, value: D.bottom() };
        const symFn = symRead.value;
        if (hasUserCallableVariant(symFn)) {
          const r = await invokeCalleeValue(
            ctx, st, instr, symFn, objVal, [D.concrete(hint || 'default', 'string', loc)], loc
          );
          return { state: r.state, handled: true, value: r.value };
        }
        anyOrdinaryMayYieldPrim = mayBeCallableForPrim(ctx, st, symFn, false);
      }
      for (let oi = startOi; oi < order.length; oi++) {
        const mName = order[oi];
        const fnRead = (oi === startOi && pendingFnRead)
          ? await pendingFnRead
          : await readPropForIter(ctx, st, instr, objVal, { propName: mName }, loc);
        st = fnRead.state;
        if (fnRead.revoked) return { state: st, handled: true, value: D.bottom() };
        const fnVal = fnRead.value;
        if (hasUserCallableVariant(fnVal)) {
          const vs = D.disjunctVariants(fnVal);
          const userClosures = [];
          const nonClosure = [];
          for (let i = 0; i < vs.length; i++) {
            const v = vs[i];
            if (!v) continue;
            if (v.kind === D.V.CLOSURE || v.boundCall) userClosures.push(v);
            else nonClosure.push(v);
          }
          const callTarget = userClosures.length === 1 ? userClosures[0] : D.disjunct(userClosures, loc);
          const r = await invokeCalleeValue(ctx, st, instr, callTarget, objVal, [], loc);
          st = r.state;
          const rv = r.value;
          if (rv && rv.kind !== D.V.OBJECT) {
            return { state: st, handled: true, value: rv };
          }
          if (nonClosure.length > 0 && mayBeCallableForPrim(ctx, st, nonClosure.length === 1 ? nonClosure[0] : D.disjunct(nonClosure, loc), mName === 'valueOf')) {
            anyOrdinaryMayYieldPrim = true;
          }
          continue;
        }
        if (!anyOrdinaryMayYieldPrim && mayBeCallableForPrim(ctx, st, fnVal, mName === 'valueOf')) {
          anyOrdinaryMayYieldPrim = true;
        }
      }
      if (!anyOrdinaryMayYieldPrim) {
        st = markDefiniteThrow(ctx, st, D.opaque([], 'TypeError', loc), loc);
        return { state: st, handled: true, value: D.bottom() };
      }
      return { state: st, handled: false, value: null };
    };

    // 1. Custom `obj[Symbol.toPrimitive](hint)` (including Proxy `get` traps / targets)
    const symRead = readPropForIter(ctx, state, instr, objVal, { propName: 'toPrimitive', propKind: 'symbol' }, loc);
    if (symRead && typeof symRead.then === 'function') {
      return finishAsync(state, 0, false, symRead, null);
    }
    state = symRead.state;
    if (symRead.revoked) return { state, handled: true, value: D.bottom() };
    const symFn = symRead.value;
    if (hasUserCallableVariant(symFn)) {
      return (async () => {
        const r = await invokeCalleeValue(
          ctx, state, instr, symFn, objVal, [D.concrete(hint || 'default', 'string', loc)], loc
        );
        return { state: r.state, handled: true, value: r.value };
      })();
    }
    let anyOrdinaryMayYieldPrim = mayBeCallableForPrim(ctx, state, symFn, false);
    // 2. OrdinaryToPrimitive (§7.1.1.1): try `toString` / `valueOf` in hint order
    //    (takes precedence over built-in Error/URL/Array prototype defaults).
    for (let oi = 0; oi < order.length; oi++) {
      const mName = order[oi];
      const fnRead = readPropForIter(ctx, state, instr, objVal, { propName: mName }, loc);
      if (fnRead && typeof fnRead.then === 'function') {
        return finishAsync(state, oi, anyOrdinaryMayYieldPrim, null, fnRead);
      }
      state = fnRead.state;
      if (fnRead.revoked) return { state, handled: true, value: D.bottom() };
      const fnVal = fnRead.value;
      if (hasUserCallableVariant(fnVal)) {
        return finishAsync(state, oi, anyOrdinaryMayYieldPrim, null, Promise.resolve(fnRead));
      }
      if (!anyOrdinaryMayYieldPrim && mayBeCallableForPrim(ctx, state, fnVal, mName === 'valueOf')) {
        anyOrdinaryMayYieldPrim = true;
      }
    }
    // ECMA-262 §7.1.1.1 Step 6: if neither [Symbol.toPrimitive] nor any
    // OrdinaryToPrimitive method (`valueOf`, `toString`) can return a primitive
    // (including `Object.prototype.valueOf`, which always returns `this`),
    // ToPrimitive definitely throws a TypeError.
    if (!anyOrdinaryMayYieldPrim) {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state, handled: true, value: D.bottom() };
    }
    return { state, handled: false, value: null };
  }

  function isDefinitelyNonConcreteElem(v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.OPAQUE || v.kind === D.V.INTERVAL || v.kind === D.V.ONE_OF ||
        v.kind === D.V.STR_PATTERN) {
      return true;
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) {
        const u = v.variants[i];
        if (!u || u.kind === D.V.BOTTOM) continue;
        if (u.kind === D.V.OPAQUE || u.kind === D.V.INTERVAL || u.kind === D.V.ONE_OF ||
            u.kind === D.V.STR_PATTERN) {
          return true;
        }
      }
    }
    return false;
  }

  function computeToPrimTamperSig(ctx) {
    let pwVer = 0;
    if (ctx.tamper.protoWrites) {
      for (const [, list] of ctx.tamper.protoWrites) pwVer += (list._ver || 0);
    }
    return (ctx.tamper.builtinProtoTouched ? 1 : 0) |
      (ctx.opaque.metaMutated ? 2 : 0) |
      (ctx.opaque.jsonPropMutated ? 4 : 0) |
      (pwVer * 8);
  }

  function heapTrieOf(heap) {
    if (!heap) return null;
    if ((!heap.own || heap.own.size === 0) && heap._trie) return heap._trie;
    return D.overlayFreeze(heap)._trie || null;
  }

  function coerceObjectToPrimitive(ctx, state, instr, val, hint, loc, _memo, _cycleFlag) {
    if (!val || val.kind === D.V.BOTTOM) return { state, value: val };
    const isRefinedJsonObj = (v) => !!(v && v.kind === D.V.OPAQUE && v.jsonDecoded &&
      v.refinedProps && GEN.refinementLive(ctx, v.refinedProps) &&
      (hasOwn(v.refinedProps, 'toString') || hasOwn(v.refinedProps, 'valueOf')));
    if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
      const vars = val.variants;
      let anyCoercible = false;
      for (let i = 0; i < vars.length; i++) {
        const vi = vars[i];
        if (vi && (vi.kind === D.V.OBJECT || isRefinedJsonObj(vi))) { anyCoercible = true; break; }
      }
      if (!anyCoercible) return { state, value: val };
      const isTopDisj = !ctx.step.inToPrimitive || ctx.step.inToPrimitive.size === 0;
      let dHeapTrie = null;
      let dHeapMap = null;
      let dMapKey = null;
      let dSubMap = null;
      if (isTopDisj && ctx && ctx.caches && state.heap) {
        dHeapTrie = heapTrieOf(state.heap);
        if (dHeapTrie) {
          if (!ctx.caches.toPrimitive) ctx.caches.toPrimitive = new WeakMap();
          dHeapMap = ctx.caches.toPrimitive.get(dHeapTrie);
          dMapKey = computeToPrimTamperSig(ctx) + '\0D:' + hint;
          if (dHeapMap) {
            dSubMap = dHeapMap.get(dMapKey);
            if (dSubMap) {
              const dHit = dSubMap.get(val);
              if (dHit) {
                if (state.heap._readLog !== undefined && dHit.readLog) {
                  replayReadLog(state.heap._readLog, dHit.readLog);
                }
                let outSt = state;
                if (dHit.addedMayThrow) outSt = markMayThrow(outSt);
                return { state: outSt, value: dHit.value };
              }
            }
          }
        }
      }
      const dOrigState = state;
      const dOrigReadLog = state.heap && state.heap._readLog;
      let dSubLog = null;
      let dEntryState = state;
      if (isTopDisj && dHeapTrie) {
        dSubLog = D.createReadLog();
        dEntryState = D.deriveState(state, {
          heap: D.overlayWithReadLog(state.heap, dSubLog),
          dynIdx: state.dynIdx,
          denseRel: state.denseRel,
        });
      }
      const memo = _memo || new Map();
      const outVals = [];
      let curSt = dEntryState;
      let anyThrew = false;
      const finishDisj = (st, threw) => {
        if (outVals.length === 0 && threw) {
          if (dSubLog && dOrigReadLog !== undefined) replayReadLog(dOrigReadLog, dSubLog);
          let ts = (dSubLog && st === dEntryState) ? dOrigState : st;
          if (dSubLog && ts.heap && ts.heap._readLog === dSubLog) {
            ts = D.withHeap(ts, dOrigReadLog !== undefined
              ? D.overlayWithReadLog(ts.heap, dOrigReadLog)
              : D.overlayWithoutReadLog(ts.heap));
          }
          ts = markDefiniteThrow(ctx, ts, D.opaque([], 'TypeError', loc), loc);
          return { state: ts, value: D.bottom() };
        }
        if (threw) st = markMayThrow(st);
        const outVal = outVals.length > 0 ? D.joinMany(outVals, ctx.typeDB) : val;
        if (dSubLog) {
          if (dOrigReadLog !== undefined) replayReadLog(dOrigReadLog, dSubLog);
          const pureExact = st === dEntryState;
          const pureMayThrowOnly = !pureExact &&
            st.heap === dEntryState.heap && st.regs === dEntryState.regs &&
            st.path === dEntryState.path && st.effects === dEntryState.effects &&
            st.assumptionIds === dEntryState.assumptionIds &&
            !D.isDefiniteThrow(st) && D.mayThrow(st);
          if (pureExact || pureMayThrowOnly) {
            if (!dHeapMap) {
              dHeapMap = new Map();
              ctx.caches.toPrimitive.set(dHeapTrie, dHeapMap);
            }
            if (!dSubMap) {
              dSubMap = new Map();
              dHeapMap.set(dMapKey, dSubMap);
            }
            dSubMap.set(val, {
              value: outVal,
              readLog: dSubLog,
              addedMayThrow: pureMayThrowOnly,
            });
            return { state: pureMayThrowOnly ? markMayThrow(dOrigState) : dOrigState, value: outVal };
          }
          if (st.heap && st.heap._readLog === dSubLog) {
            st = D.withHeap(st, dOrigReadLog !== undefined
              ? D.overlayWithReadLog(st.heap, dOrigReadLog)
              : D.overlayWithoutReadLog(st.heap));
          }
        }
        return { state: st, value: outVal };
      };
      const finishDisjAsync = async (startIdx, pendingR, wasDefThrow0) => {
        let r0 = await pendingR;
        if (!wasDefThrow0 && D.isDefiniteThrow(r0.state)) {
          anyThrew = true;
          curSt = D.setDefiniteThrow(r0.state, false);
        } else {
          curSt = r0.state;
        }
        if (r0.value && r0.value.kind !== D.V.BOTTOM) outVals.push(r0.value);
        for (let i = startIdx + 1; i < vars.length; i++) {
          const vv = vars[i];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind !== D.V.OBJECT && vv.kind !== D.V.DISJUNCT && !isRefinedJsonObj(vv)) {
            outVals.push(vv);
            continue;
          }
          const wasDefThrow = D.isDefiniteThrow(curSt);
          const r = await coerceObjectToPrimitive(ctx, curSt, instr, vv, hint, loc, memo, _cycleFlag);
          if (!wasDefThrow && D.isDefiniteThrow(r.state)) {
            anyThrew = true;
            curSt = D.setDefiniteThrow(r.state, false);
          } else {
            curSt = r.state;
          }
          if (r.value && r.value.kind !== D.V.BOTTOM) outVals.push(r.value);
        }
        return finishDisj(curSt, anyThrew);
      };
      for (let i = 0; i < vars.length; i++) {
        const vv = vars[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind !== D.V.OBJECT && vv.kind !== D.V.DISJUNCT && !isRefinedJsonObj(vv)) {
          outVals.push(vv);
          continue;
        }
        const wasDefThrow = D.isDefiniteThrow(curSt);
        const r = coerceObjectToPrimitive(ctx, curSt, instr, vv, hint, loc, memo, _cycleFlag);
        if (r && typeof r.then === 'function') {
          return finishDisjAsync(i, r, wasDefThrow);
        }
        if (!wasDefThrow && D.isDefiniteThrow(r.state)) {
          anyThrew = true;
          curSt = D.setDefiniteThrow(r.state, false);
        } else {
          curSt = r.state;
        }
        if (r.value && r.value.kind !== D.V.BOTTOM) outVals.push(r.value);
      }
      return finishDisj(curSt, anyThrew);
    }
    if (isRefinedJsonObj(val)) {
      const custom = resolveCustomToPrimitive(ctx, state, instr, val, hint, loc);
      if (custom && typeof custom.then === 'function') {
        return custom.then((c) => ({ state: c.state, value: c.handled ? c.value : val }));
      }
      return { state: custom.state, value: custom.handled ? custom.value : val };
    }
    if (val.kind !== D.V.OBJECT || !val.objId) return { state, value: val };
    const cell = D.overlayGet(state.heap, val.objId);
    if (!cell) return { state, value: val };
    if (!ctx.step.inToPrimitive) ctx.step.inToPrimitive = new Set();
    const guardKey = val.objId + ':' + hint;
    if (ctx.step.inToPrimitive.has(guardKey)) {
      if (_cycleFlag) _cycleFlag.hit = true;
      return { state, value: val };
    }
    const objVia = (val._via && val._via.length > 0) ? val._via : null;
    const wrapObjVia = (st, v, extraVia) => {
      let via = objVia;
      if (extraVia && extraVia.length > 0) via = via ? D.mergeVia(via, extraVia) : extraVia;
      if (via && via.length > 0 && v && v.kind !== D.V.BOTTOM &&
          ((v.labels && v.labels.size > 0) || v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.boundCall)) {
        return { state: st, value: D.withVia(v, via) };
      }
      return { state: st, value: v };
    };
    const isTopLevel = ctx.step.inToPrimitive.size === 0;
    const heapTrie = (ctx && ctx.caches && state.heap)
      ? ((!state.heap.own || state.heap.own.size === 0) ? (state.heap._trie || null) : (isTopLevel ? heapTrieOf(state.heap) : null))
      : null;
    let tamperSig = 0;
    let heapMap = null;
    let persistentKey = null;
    if (ctx && ctx.caches && heapTrie) {
      tamperSig = computeToPrimTamperSig(ctx);
      if (!ctx.caches.toPrimitive) ctx.caches.toPrimitive = new WeakMap();
      heapMap = ctx.caches.toPrimitive.get(heapTrie);
      persistentKey = tamperSig + '\0' + guardKey;
      if (heapMap) {
        const pHit = heapMap.get(persistentKey);
        if (pHit) {
          if (state.heap._readLog !== undefined && pHit.readLog) {
            replayReadLog(state.heap._readLog, pHit.readLog);
          }
          let rv = pHit.rawResult;
          if (pHit.rawIsSelf) {
            rv = val;
          } else if (loc && pHit.loc !== loc && rv &&
              (rv.kind === D.V.OPAQUE || rv.kind === D.V.CONCRETE) &&
              rv.provenance && rv.provenance.length === 1 && rv.provenance[0] === pHit.loc) {
            rv = Object.freeze(Object.assign({}, rv, { provenance: Object.freeze([loc]) }));
          }
          const outSt = pHit.addedMayThrow ? markMayThrow(state) : state;
          return wrapObjVia(outSt, rv, pHit.extraVia);
        }
      }
    }
    const memo = _memo || new Map();
    const cached = memo.get(guardKey);
    if (cached && cached.heapTrie === heapTrie && cached.heap === state.heap && cached.val === val) {
      return { state, value: cached.result };
    }
    if (cached && cached.heapTrie === heapTrie && cached.heap === state.heap && cached.rawResult !== undefined) {
      return wrapObjVia(state, cached.rawResult, cached.extraVia);
    }
    const origState = state;
    const origReadLog = state.heap._readLog;
    let subLog = null;
    let entryState = state;
    if (heapTrie && isTopLevel) {
      subLog = D.createReadLog();
      entryState = D.deriveState(state, {
        heap: D.overlayWithReadLog(state.heap, subLog),
        dynIdx: state.dynIdx,
        denseRel: state.denseRel,
      });
      state = entryState;
    }
    const subCycle = { hit: false };
    const restoreOrigHeap = (st) => {
      if (!subLog) return st;
      if (origReadLog !== undefined) replayReadLog(origReadLog, subLog);
      if (st === entryState) return origState;
      if (st.heap && st.heap._readLog === subLog) {
        return D.withHeap(st, origReadLog !== undefined
          ? D.overlayWithReadLog(st.heap, origReadLog)
          : D.overlayWithoutReadLog(st.heap));
      }
      return st;
    };
    const storeMemo = (st, rawVal, extraVia) => {
      const isPure = (st === entryState);
      const isPureMayThrow = !isPure &&
        st.heap === entryState.heap && st.regs === entryState.regs &&
        st.path === entryState.path && st.effects === entryState.effects &&
        st.assumptionIds === entryState.assumptionIds &&
        !D.isDefiniteThrow(st) && D.mayThrow(st);
      if (subCycle.hit) {
        if (_cycleFlag) _cycleFlag.hit = true;
      } else if (isPure) {
        memo.set(guardKey, {
          heap: origState.heap,
          heapTrie,
          val: extraVia ? null : val,
          rawResult: rawVal,
          extraVia: extraVia || null,
          result: extraVia ? null : wrapObjVia(origState, rawVal).value,
        });
      }
      if ((isPure || isPureMayThrow) && heapTrie && persistentKey && isTopLevel) {
        if (!heapMap) {
          heapMap = new Map();
          ctx.caches.toPrimitive.set(heapTrie, heapMap);
        }
        heapMap.set(persistentKey, {
          rawResult: rawVal,
          rawIsSelf: rawVal === val,
          extraVia: extraVia || null,
          loc,
          readLog: subLog,
          addedMayThrow: isPureMayThrow,
        });
      }
      if (isPureMayThrow && subLog) {
        if (origReadLog !== undefined) replayReadLog(origReadLog, subLog);
        return wrapObjVia(markMayThrow(origState), rawVal, extraVia);
      }
      return wrapObjVia(restoreOrigHeap(st), rawVal, extraVia);
    };

    const continueAfterCustom = (curSt, custom) => {
      let st = custom.state;
      if (custom.handled) return storeMemo(st, custom.value);
      // Unwrap transparent Proxy target for built-in default coercions below.
      let effVal = val;
      let effCell = cell;
      if (effCell.kind === 'Proxy') {
        const chain = resolveProxyChain(st, val, null);
        if (chain.targets.length === 1 && chain.targets[0].kind === D.V.OBJECT && chain.targets[0].objId) {
          const tc = D.overlayGet(st.heap, chain.targets[0].objId);
          if (tc) { effVal = chain.targets[0]; effCell = tc; }
        }
      }
      // 3. Built-in boxed primitive wrappers (`new String(v)` / `new Number(v)` / `new Boolean(v)`)
      //    and live objects with well-known string coercion
      const boxedPrim = D.cellMeta(effCell, 'primitiveValue');
      if (boxedPrim && boxedPrim.kind !== D.V.BOTTOM) {
        return storeMemo(st, boxedPrim);
      }
      if (effCell.kind === 'Date') {
        const dt = D.cellMeta(effCell, 'dateTs');
        const dtIds = effVal.assumptionIds ? effVal.assumptionIds.slice() : [];
        if (dt && dt.assumptionIds) {
          for (let i = 0; i < dt.assumptionIds.length; i++) dtIds.push(dt.assumptionIds[i]);
        }
        const dtLabels = mergeLabelSets(effVal.labels, dt && dt.labels);
        if (hint === 'number') {
          if (dt && dt.kind !== D.V.BOTTOM) {
            let out = dt;
            if (dtLabels && dtLabels.size > 0 && (!out.labels || out.labels.size === 0)) out = D.withLabels(out, dtLabels);
            if (dtIds.length > 0) out = D.withAssumptionIds(out, dtIds);
            return storeMemo(st, out);
          }
          return storeMemo(st, D.opaque(dtIds, 'Number', loc, dtLabels));
        }
        if (dt && dt.kind === D.V.CONCRETE && typeof dt.value === 'number' && Number.isNaN(dt.value)) {
          let out = D.withFormula(D.concrete('Invalid Date', 'string', loc, dtLabels), SMT.mkConst('Invalid Date'));
          if (dtIds.length > 0) out = D.withAssumptionIds(out, dtIds);
          return storeMemo(st, out);
        }
        return storeMemo(st, D.opaque(dtIds, 'String', loc, dtLabels));
      }
      if (hint !== 'number') {
        if (effCell.kind === 'URLSearchParams' || effVal.typeName === 'URLSearchParams') {
          const ser = serializeUrlSearchParamsValue(st, effVal, loc);
          if (ser) return storeMemo(st, ser);
        }
        if ((effCell.kind === 'URL' || effVal.typeName === 'URL') && effCell.fields && effCell.fields.href) {
          return storeMemo(st, effCell.fields.href);
        }
        if (effCell.kind === 'RegExp') {
          const reMeta = D.cellMeta(effCell, 'regexVal');
          if (reMeta && reMeta.kind === D.V.CONCRETE && reMeta.value && typeof reMeta.value === 'object') {
            const src = RX.regexSourceOf(reMeta.value);
            if (src) {
              const s = '/' + (src.pattern || '(?:)') + '/' + (src.flags || '');
              const labels = mergeLabelSets(reMeta.labels, effVal.labels);
              let out = D.withFormula(D.concrete(s, 'string', loc, labels), SMT.mkConst(s));
              const ids = [];
              if (reMeta.assumptionIds) for (const id of reMeta.assumptionIds) ids.push(id);
              if (effVal.assumptionIds) for (const id of effVal.assumptionIds) ids.push(id);
              if (ids.length > 0) out = D.withAssumptionIds(out, ids);
              return storeMemo(st, out, D.mergeVia(reMeta._via, effVal._via));
            }
          }
          const rawSrc = (effCell.fields && hasOwn(effCell.fields, 'source'))
            ? unwrapPromiseValue(effCell.fields.source) : D.concrete('(?:)', 'string', loc);
          const rawFlg = (effCell.fields && hasOwn(effCell.fields, 'flags'))
            ? unwrapPromiseValue(effCell.fields.flags) : D.concrete('', 'string', loc);
          const hasComplex = (val0) => {
            if (!val0 || val0.kind === D.V.BOTTOM) return false;
            const vs = D.disjunctVariants(val0);
            for (let i = 0; i < vs.length; i++) {
              const vv = vs[i];
              if (vv && (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD)) return true;
            }
            return false;
          };
          if (!hasComplex(rawSrc) && !hasComplex(rawFlg)) {
            const slash = D.concrete('/', 'string', loc);
            const db = ctx ? ctx.typeDB : null;
            let out = computeBinOp('+', slash, rawSrc, loc, db, ctx);
            out = computeBinOp('+', out, slash, loc, db, ctx);
            out = computeBinOp('+', out, rawFlg, loc, db, ctx);
            if (effVal.labels && effVal.labels.size > 0) out = D.withLabels(out, mergeLabelSets(out.labels, effVal.labels));
            if (effVal.assumptionIds && effVal.assumptionIds.length > 0) {
              out = D.withAssumptionIds(out, (out.assumptionIds || []).concat(effVal.assumptionIds));
            }
            return storeMemo(st, out, D.mergeVia(out._via, effVal._via));
          }
          let labels = mergeLabelSets(effVal.labels, rawSrc && rawSrc.labels);
          labels = mergeLabelSets(labels, rawFlg && rawFlg.labels);
          const ids = [];
          if (effVal.assumptionIds) for (const id of effVal.assumptionIds) ids.push(id);
          if (rawSrc && rawSrc.assumptionIds) for (const id of rawSrc.assumptionIds) ids.push(id);
          if (rawFlg && rawFlg.assumptionIds) for (const id of rawFlg.assumptionIds) ids.push(id);
          return storeMemo(st, D.opaque(ids, 'String', loc, labels), D.mergeVia(D.mergeVia(effVal._via, rawSrc && rawSrc._via), rawFlg && rawFlg._via));
        }
        if (effVal.typeName && ERROR_CTORS.has(effVal.typeName) && effCell.fields) {
          const nm = effCell.fields.name && effCell.fields.name.kind === D.V.CONCRETE
            ? String(effCell.fields.name.value) : effVal.typeName;
          const mv = effCell.fields.message;
          if (mv && mv.kind === D.V.CONCRETE && typeof mv.value === 'string') {
            const s = mv.value ? (nm + ': ' + mv.value) : nm;
            return storeMemo(st, D.withFormula(D.concrete(s, 'string', loc, mv.labels), SMT.mkConst(s)), mv._via);
          }
          if (mv && mv.kind === D.V.OPAQUE) {
            return storeMemo(st, D.opaque(mv.assumptionIds || [], 'String', loc, mv.labels), mv._via);
          }
        }
      }
      // 4. Built-in Array default coercion (`[a, b] -> "a,b"`)
      if (isArrayCell(effVal, effCell)) {
        const info = inspectArrayCell(effCell);
        let isExactArr = info.exactLen !== null &&
          !D.cellMeta(effCell, 'widened') && !D.cellMeta(effCell, 'any');
        // When a multi-element exact array already contains a definitely
        // non-concrete element (e.g. `o[key] = [o[key], opaqueVal]`), its result
        // is guaranteed non-concrete `Opaque('String')`, so the O(V + E) graph
        // BFS below yields the exact same labels, assumptionIds, via, and custom
        // coercion side effects without O(V!) backtracking on cyclic arrays.
        if (isExactArr && info.exactLen > 1 && !(effCell.getters && Object.keys(effCell.getters).length > 0)) {
          for (let i = 0; i < info.exactLen; i++) {
            const k = String(i);
            if (hasOwn(info.fields, k) && isDefinitelyNonConcreteElem(unwrapPromiseValue(info.fields[k]))) {
              isExactArr = false;
              break;
            }
          }
        }
        if (isExactArr) {
          let allConc = true;
          const parts = [];
          let labels = effVal.labels || D.EMPTY_LABELS;
          let elemVia = effVal._via || null;
          const idSet = new Set(effVal.assumptionIds || []);
          let firstCoerced = null;
          const finishExact = (curS) => {
            const ids = idSet.size > 0 ? Array.from(idSet) : [];
            if (allConc) {
              const joinedStr = parts.join(',');
              let out = D.withFormula(D.concrete(joinedStr, 'string', loc, labels), SMT.mkConst(joinedStr));
              if (ids.length > 0) out = D.withAssumptionIds(out, ids);
              return storeMemo(curS, out, elemVia);
            }
            if (info.exactLen === 1 && firstCoerced && isStringLikeValue(firstCoerced)) {
              return storeMemo(curS, firstCoerced, elemVia);
            }
            return storeMemo(curS, D.opaque(ids, 'String', loc, labels), elemVia);
          };
          const consumeExactElem = (i, ev) => {
            if (i === 0) firstCoerced = ev;
            if (ev && ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
            if (ev && ev._via && ev._via.length > 0) elemVia = D.mergeVia(elemVia, ev._via);
            if (ev && ev.assumptionIds) for (const id of ev.assumptionIds) idSet.add(id);
            if (ev && ev.kind === D.V.CONCRETE) {
              parts.push(ev.value == null ? '' : String(ev.value));
            } else {
              allConc = false;
            }
          };
          const finishExactAsync = async (startI, curS, pendingGetter, pendingCoerce) => {
            let s = curS;
            for (let i = startI; i < info.exactLen; i++) {
              const k = String(i);
              let ev;
              if (i === startI && pendingCoerce) {
                const er = await pendingCoerce;
                s = er.state;
                ev = er.value;
                consumeExactElem(i, ev);
                continue;
              }
              if (i === startI && pendingGetter) {
                const gr = await pendingGetter;
                s = gr.state;
                ev = unwrapPromiseValue(gr.value);
              } else if (effCell.getters && hasOwn(effCell.getters, k)) {
                const gVal = effCell.getters[k];
                if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                  const gr = await invokeCalleeValue(ctx, s, instr, gVal, effVal, [], loc);
                  s = gr.state;
                  ev = unwrapPromiseValue(gr.value);
                } else {
                  ev = D.concrete(undefined, undefined, loc);
                }
              } else {
                ev = hasOwn(info.fields, k) ? unwrapPromiseValue(info.fields[k]) : D.concrete(undefined, undefined, loc);
              }
              if (ev && (ev.kind === D.V.OBJECT || ev.kind === D.V.DISJUNCT)) {
                const er = await coerceObjectToPrimitive(ctx, s, instr, ev, 'string', loc, memo, subCycle);
                s = er.state;
                ev = er.value;
              }
              consumeExactElem(i, ev);
            }
            return finishExact(s);
          };
          for (let i = 0; i < info.exactLen; i++) {
            const k = String(i);
            let ev;
            if (effCell.getters && hasOwn(effCell.getters, k)) {
              const gVal = effCell.getters[k];
              if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                const grP = invokeCalleeValue(ctx, st, instr, gVal, effVal, [], loc);
                return finishExactAsync(i, st, grP, null);
              }
              ev = D.concrete(undefined, undefined, loc);
            } else {
              ev = hasOwn(info.fields, k) ? unwrapPromiseValue(info.fields[k]) : D.concrete(undefined, undefined, loc);
            }
            if (ev && (ev.kind === D.V.OBJECT || ev.kind === D.V.DISJUNCT)) {
              const er = coerceObjectToPrimitive(ctx, st, instr, ev, 'string', loc, memo, subCycle);
              if (er && typeof er.then === 'function') {
                return finishExactAsync(i, st, null, er);
              }
              st = er.state;
              ev = er.value;
            }
            consumeExactElem(i, ev);
          }
          return finishExact(st);
        }
        // Widened, dynamic-length, or non-concrete multi-element Array:
        // iteratively traverse all reachable array elements with a visited
        // object-id set so cyclic array graphs (e.g. `a = a.concat(b)` or
        // `o[k] = [o[k], v]`) run in O(V + E) instead of O(V!) while preserving
        // every nested taint label, assumption id, getter, and custom
        // Symbol.toPrimitive/toString/valueOf side effect.
        let labels = effVal.labels || D.EMPTY_LABELS;
        let elemVia = effVal._via || null;
        const idSet = new Set(effVal.assumptionIds || []);
        const absorbMeta = (ev) => {
          if (!ev) return;
          if (ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
          if (ev._via && ev._via.length > 0) elemVia = D.mergeVia(elemVia, ev._via);
          if (ev.assumptionIds) {
            for (let k = 0; k < ev.assumptionIds.length; k++) idSet.add(ev.assumptionIds[k]);
          }
        };
        const seenObjs = new Set([effVal.objId]);
        if (val.objId !== effVal.objId) seenObjs.add(val.objId);
        const arrWork = [{ v: effVal, c: effCell, info }];
        const finishArrBfsAsync = async (startWi, curS, curElemSources, startSi, startVi, pendingStep) => {
          let s = curS;
          let wi = startWi;
          let elemSources = curElemSources;
          if (pendingStep) {
            if (pendingStep.kind === 'getter') {
              const gr = await pendingStep.promise;
              s = gr.state;
              if (gr.value && gr.value.kind !== D.V.BOTTOM) elemSources.push(gr.value);
              for (let gi = pendingStep.nextGi; gi < pendingStep.gKeys.length; gi++) {
                const gk = pendingStep.gKeys[gi];
                const gVal = pendingStep.getters[gk];
                if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                  const gr2 = await invokeCalleeValue(ctx, s, instr, gVal, pendingStep.curV, [], loc);
                  s = gr2.state;
                  if (gr2.value && gr2.value.kind !== D.V.BOTTOM) elemSources.push(gr2.value);
                }
              }
            } else if (pendingStep.kind === 'subCustom') {
              let subCustom;
              try {
                subCustom = await pendingStep.promise;
              } finally {
                ctx.step.inToPrimitive.delete(pendingStep.subGuard);
              }
              s = subCustom.state;
              if (subCustom.handled) absorbMeta(subCustom.value);
              else arrWork.push({ v: pendingStep.ev, c: pendingStep.ec, info: pendingStep.eInfo });
            } else if (pendingStep.kind === 'elemCoerce') {
              const er = await pendingStep.promise;
              s = er.state;
              absorbMeta(er.value);
            }
          }
          for (; wi < arrWork.length; wi++) {
            const cur = arrWork[wi];
            if (wi > startWi) {
              absorbMeta(cur.v);
              elemSources = [];
              if (cur.info.joinedElems) elemSources.push(cur.info.joinedElems);
              if (cur.c.getters) {
                for (const gk in cur.c.getters) {
                  if (!/^\d+$/.test(gk)) continue;
                  const gVal = cur.c.getters[gk];
                  if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                    const gr = await invokeCalleeValue(ctx, s, instr, gVal, cur.v, [], loc);
                    s = gr.state;
                    if (gr.value && gr.value.kind !== D.V.BOTTOM) elemSources.push(gr.value);
                  }
                }
              }
            }
            const si0 = wi === startWi ? startSi : 0;
            for (let si = si0; si < elemSources.length; si++) {
              const unwrapped = unwrapPromiseValue(elemSources[si]);
              const vars = D.disjunctVariants(unwrapped);
              const vi0 = (wi === startWi && si === si0) ? startVi : 0;
              for (let vi = vi0; vi < vars.length; vi++) {
                const ev = vars[vi];
                if (!ev || ev.kind === D.V.BOTTOM) continue;
                if (ev.kind !== D.V.OBJECT || !ev.objId) {
                  absorbMeta(ev);
                  continue;
                }
                absorbMeta(ev);
                if (seenObjs.has(ev.objId)) continue;
                seenObjs.add(ev.objId);
                const ec = D.overlayGet(s.heap, ev.objId);
                if (!ec) continue;
                const subGuard = ev.objId + ':string';
                if (ctx.step.inToPrimitive.has(subGuard)) { subCycle.hit = true; continue; }
                if (ec.kind !== 'Proxy' && isArrayCell(ev, ec) && !D.cellMeta(ec, 'primitiveValue')) {
                  const eInfo = inspectArrayCell(ec);
                  ctx.step.inToPrimitive.add(subGuard);
                  let subCustom;
                  try {
                    subCustom = await resolveCustomToPrimitive(ctx, s, instr, ev, 'string', loc);
                  } finally {
                    ctx.step.inToPrimitive.delete(subGuard);
                  }
                  s = subCustom.state;
                  if (subCustom.handled) absorbMeta(subCustom.value);
                  else arrWork.push({ v: ev, c: ec, info: eInfo });
                  continue;
                }
                const er = await coerceObjectToPrimitive(ctx, s, instr, ev, 'string', loc, memo, subCycle);
                s = er.state;
                absorbMeta(er.value);
              }
            }
          }
          const ids = idSet.size > 0 ? Array.from(idSet) : [];
          return storeMemo(s, D.opaque(ids, 'String', loc, labels), elemVia);
        };
        for (let wi = 0; wi < arrWork.length; wi++) {
          const cur = arrWork[wi];
          absorbMeta(cur.v);
          const elemSources = [];
          if (cur.info.joinedElems) elemSources.push(cur.info.joinedElems);
          if (cur.c.getters) {
            const gKeys = [];
            for (const gk in cur.c.getters) {
              if (/^\d+$/.test(gk)) gKeys.push(gk);
            }
            for (let gi = 0; gi < gKeys.length; gi++) {
              const gVal = cur.c.getters[gKeys[gi]];
              if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                const grP = invokeCalleeValue(ctx, st, instr, gVal, cur.v, [], loc);
                return finishArrBfsAsync(wi, st, elemSources, 0, 0, {
                  kind: 'getter', promise: grP, gKeys, nextGi: gi + 1, getters: cur.c.getters, curV: cur.v,
                });
              }
            }
          }
          for (let si = 0; si < elemSources.length; si++) {
            const unwrapped = unwrapPromiseValue(elemSources[si]);
            const vars = D.disjunctVariants(unwrapped);
            for (let vi = 0; vi < vars.length; vi++) {
              const ev = vars[vi];
              if (!ev || ev.kind === D.V.BOTTOM) continue;
              if (ev.kind !== D.V.OBJECT || !ev.objId) {
                absorbMeta(ev);
                continue;
              }
              absorbMeta(ev);
              if (seenObjs.has(ev.objId)) continue;
              seenObjs.add(ev.objId);
              const ec = D.overlayGet(st.heap, ev.objId);
              if (!ec) continue;
              const subGuard = ev.objId + ':string';
              if (ctx.step.inToPrimitive.has(subGuard)) { subCycle.hit = true; continue; }
              if (ec.kind !== 'Proxy' && isArrayCell(ev, ec) && !D.cellMeta(ec, 'primitiveValue')) {
                const eInfo = inspectArrayCell(ec);
                ctx.step.inToPrimitive.add(subGuard);
                const subCustom = resolveCustomToPrimitive(ctx, st, instr, ev, 'string', loc);
                if (subCustom && typeof subCustom.then === 'function') {
                  return finishArrBfsAsync(wi, st, elemSources, si, vi + 1, {
                    kind: 'subCustom', promise: subCustom, subGuard, ev, ec, eInfo,
                  });
                }
                ctx.step.inToPrimitive.delete(subGuard);
                st = subCustom.state;
                if (subCustom.handled) absorbMeta(subCustom.value);
                else arrWork.push({ v: ev, c: ec, info: eInfo });
                continue;
              }
              if (ec.kind !== 'Proxy' && !D.cellMeta(ec, 'primitiveValue') &&
                  ec.kind !== 'URLSearchParams' && ec.kind !== 'URL' && ec.kind !== 'RegExp' && ec.kind !== 'Date' &&
                  ev.typeName !== 'URLSearchParams' && ev.typeName !== 'URL' &&
                  !(ev.typeName && ERROR_CTORS.has(ev.typeName)) &&
                  fastCheckNoCustomToPrim(st, ev)) {
                continue;
              }
              const er = coerceObjectToPrimitive(ctx, st, instr, ev, 'string', loc, memo, subCycle);
              if (er && typeof er.then === 'function') {
                return finishArrBfsAsync(wi, st, elemSources, si, vi + 1, {
                  kind: 'elemCoerce', promise: er,
                });
              }
              st = er.state;
              absorbMeta(er.value);
            }
          }
        }
        const ids = idSet.size > 0 ? Array.from(idSet) : [];
        return storeMemo(st, D.opaque(ids, 'String', loc, labels), elemVia);
      }
      return storeMemo(st, val);
    };

    ctx.step.inToPrimitive.add(guardKey);
    let pendingPromise = null;
    try {
      const custom = resolveCustomToPrimitive(ctx, state, instr, val, hint, loc);
      if (custom && typeof custom.then === 'function') {
        pendingPromise = custom.then((c) => continueAfterCustom(state, c));
        return pendingPromise.finally(() => { ctx.step.inToPrimitive.delete(guardKey); });
      }
      const res = continueAfterCustom(state, custom);
      if (res && typeof res.then === 'function') {
        pendingPromise = res;
        return pendingPromise.finally(() => { ctx.step.inToPrimitive.delete(guardKey); });
      }
      return res;
    } finally {
      if (!pendingPromise) ctx.step.inToPrimitive.delete(guardKey);
    }
  }

  function readPropForIter(ctx, state, instr, objVal, propSpec, loc) {
    if (objVal && objVal.kind === D.V.OBJECT && objVal.objId) {
      const c = D.overlayGet(state.heap, objVal.objId);
      if (c && c.kind === 'Proxy') {
        const chain = resolveProxyChain(state, objVal, 'get');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markMayThrow(state);
          return { state, value: D.bottom(), revoked: true, proxyChain: chain };
        }
        if (chain.revoked) state = markMayThrow(state);
        if (chain.traps.length === 0) {
          let outVal = null;
          for (let ti = 0; ti < chain.targets.length; ti++) {
            const pv = propLookupForVariant(ctx, state, chain.targets[ti], propSpec, loc);
            if (pv && pv.kind !== D.V.BOTTOM) {
              outVal = outVal ? D.join(outVal, pv, ctx.typeDB) : pv;
            }
          }
          return { state, value: outVal || D.concrete(undefined, undefined, loc), revoked: false, proxyChain: chain };
        }
        return (async () => {
          const keyVal = propSpec.propKind === 'symbol'
            ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propSpec.propName }))
            : D.concrete(propSpec.propName, 'string', loc);
          let curSt = state;
          let outVal = null;
          for (let ti = 0; ti < chain.traps.length; ti++) {
            const tr = chain.traps[ti];
            const r = await invokeCalleeValue(ctx, curSt, instr, tr.trap, tr.handler, [tr.target, keyVal, objVal], loc);
            curSt = r.state;
            if (r.value && r.value.kind !== D.V.BOTTOM) {
              outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
            }
          }
          for (let ti = 0; ti < chain.targets.length; ti++) {
            const pv = propLookupForVariant(ctx, curSt, chain.targets[ti], propSpec, loc);
            if (pv && pv.kind !== D.V.BOTTOM) {
              outVal = outVal ? D.join(outVal, pv, ctx.typeDB) : pv;
            }
          }
          return { state: curSt, value: outVal || D.concrete(undefined, undefined, loc), revoked: false, proxyChain: chain };
        })();
      }
    }
    return {
      state,
      value: propLookupForVariant(ctx, state, objVal, propSpec, loc),
      revoked: false,
      proxyChain: null,
    };
  }

  // Program-derived threshold widening + state-fingerprint cycle detection for
  // user-defined `[Symbol.iterator]` / `[Symbol.asyncIterator]` objects and
  // `Proxy`-trapped or `Proxy`-wrapped iterables (zero magic caps).
  async function materializeCustomIterable(ctx, state, instr, srcVal, isAsyncIter, loc) {
    if (!srcVal || srcVal.kind !== D.V.OBJECT || !srcVal.objId) return null;
    if (!ctx.step.inCustomIter) ctx.step.inCustomIter = new Set();
    const guardKey = srcVal.objId + ':' + (isAsyncIter ? 'a' : 's');
    if (ctx.step.inCustomIter.has(guardKey)) return null;
    ctx.step.inCustomIter.add(guardKey);
    try {
      const srcCell = D.overlayGet(state.heap, srcVal.objId);
      const isProxySrc = !!(srcCell && srcCell.kind === 'Proxy');
      const iterSym = isAsyncIter ? 'asyncIterator' : 'iterator';
      let iterRead = await readPropForIter(ctx, state, instr, srcVal, { propName: iterSym, propKind: 'symbol' }, loc);
      state = iterRead.state;
      if (iterRead.revoked) return { state, items: [], exact: true };
      let iterMethod = iterRead.value;
      let usingAsync = !!isAsyncIter;
      if ((!iterMethod || iterMethod.kind === D.V.BOTTOM ||
           (iterMethod.kind === D.V.CONCRETE && iterMethod.value == null)) && isAsyncIter) {
        iterRead = await readPropForIter(ctx, state, instr, srcVal, { propName: 'iterator', propKind: 'symbol' }, loc);
        state = iterRead.state;
        if (iterRead.revoked) return { state, items: [], exact: true };
        iterMethod = iterRead.value;
        usingAsync = false;
      }
      if (!iterMethod || iterMethod.kind === D.V.BOTTOM ||
          (iterMethod.kind === D.V.CONCRETE && iterMethod.value == null)) {
        return null;
      }
      const iterVars = D.disjunctVariants(iterMethod);
      const hasCallable = iterVars.some(v => v && (v.kind === D.V.CLOSURE || v.boundCall));

      // Proxy wrapping a built-in iterable (`Array`, `Set`, `Map`, `Generator`,
      // `Iterator`, `TypedArray`, `Arguments`) whose `[Symbol.iterator]` resolves
      // to `DEFAULT_ITERATOR_METHOD`: unwrap the underlying target and, for array-like
      // targets, read `length` and each element through the Proxy's `get` trap chain.
      if (!hasCallable) {
        const hasBuiltinIter = isProxySrc && iterVars.some(v =>
          v && v.kind === D.V.BOUND_METHOD &&
          (v.methodName === DEFAULT_ITERATOR_METHOD || v.methodName === 'values' || v.methodName === 'entries'));
        if (!hasBuiltinIter) return null;
        const targetChain = resolveProxyChain(state, srcVal, null);
        if (targetChain.revoked && targetChain.targets.length === 0) {
          state = markMayThrow(state);
          return { state, items: [], exact: true };
        }
        if (targetChain.revoked) state = markMayThrow(state);
        const items = [];
        let exact = targetChain.targets.length === 1;
        let matched = false;
        for (let ti = 0; ti < targetChain.targets.length; ti++) {
          const pt = targetChain.targets[ti];
          if (!pt || pt.kind !== D.V.OBJECT || !pt.objId) continue;
          const ptc = D.overlayGet(state.heap, pt.objId);
          if (!ptc) continue;
          if (isArrayCell(pt, ptc) || ptc.kind === 'Arguments' || ptc.kind === 'TypedArray') {
            matched = true;
            const lenRead = await readPropForIter(ctx, state, instr, srcVal, { propName: 'length' }, loc);
            state = lenRead.state;
            const info = inspectArrayCell(ptc);
            let exactLen = null;
            if (lenRead.value && lenRead.value.kind === D.V.CONCRETE &&
                typeof lenRead.value.value === 'number' &&
                Number.isInteger(lenRead.value.value) && lenRead.value.value >= 0) {
              exactLen = lenRead.value.value;
            } else if (info.exactLen !== null) {
              exactLen = info.exactLen;
            }
            if (exactLen !== null) {
              for (let i = 0; i < exactLen; i++) {
                const elemRead = await readPropForIter(ctx, state, instr, srcVal, { propName: String(i) }, loc);
                state = elemRead.state;
                items.push(elemRead.value);
              }
            } else {
              exact = false;
              const getChain = resolveProxyChain(state, srcVal, 'get');
              let joined = info.joinedElems || null;
              const dynIdx = D.opaque([], 'Number', loc);
              for (let gi = 0; gi < getChain.traps.length; gi++) {
                const tr = getChain.traps[gi];
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, dynIdx, srcVal], loc);
                state = r.state;
                if (r.value && r.value.kind !== D.V.BOTTOM) {
                  joined = joined ? D.join(joined, r.value, ctx.typeDB) : r.value;
                }
              }
              if (joined) items.push(joined);
            }
          } else if (isSetCell(pt, ptc) || isGeneratorCell(pt, ptc)) {
            matched = true;
            state = raiseGeneratorThrow(state, ptc);
            const se = collectSetElements(ptc);
            if (!se.exact) exact = false;
            for (let i = 0; i < se.items.length; i++) items.push(se.items[i]);
          } else if (isMapCell(pt, ptc)) {
            matched = true;
            const me = collectMapEntries(ptc, loc);
            if (me.hasDynamic || (ptc.maybeAbsentEntries && ptc.maybeAbsentEntries.size > 0)) exact = false;
            for (let i = 0; i < me.entries.length; i++) {
              const pair = allocArrayFromValues(
                ctx, state, instr, 'pmi' + i, [me.entries[i].key, me.entries[i].val], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
          } else if (ptc.kind === 'URLSearchParams' || ptc.kind === 'Headers' || ptc.kind === 'FormData') {
            matched = true;
            const fbLabel = ptc.kind === 'URLSearchParams' ? 'url'
              : (ptc.kind === 'FormData' ? 'postMessage' : 'network');
            let wi = 0;
            if (ptc.entries) {
              for (const k in ptc.entries) {
                const pair = allocArrayFromValues(
                  ctx, state, instr, 'pwi' + (wi++),
                  [D.concrete(k, 'string', loc), ptc.entries[k]], 2, loc
                );
                state = pair.state;
                items.push(pair.ref);
              }
            }
            const ptAny = D.cellMeta(ptc, 'any');
            if (ptAny) {
              exact = false;
              const pair = allocArrayFromValues(
                ctx, state, instr, 'pwi' + (wi++),
                [D.opaque([], 'String', loc), ptAny], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
            if (D.cellMeta(ptc, 'tainted')) {
              exact = false;
              const tv = D.opaque(pt.assumptionIds || [], 'String', loc,
                mergeLabelSets(pt.labels, D.freezeSet([fbLabel])));
              const pair = allocArrayFromValues(ctx, state, instr, 'pwi' + (wi++), [tv, tv], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
            if (ptc.maybeAbsentEntries && ptc.maybeAbsentEntries.size > 0) exact = false;
          }
        }
        return matched ? { state, items, exact } : null;
      }

      const itRes = await invokeCalleeValue(ctx, state, instr, iterMethod, srcVal, [], loc);
      state = itRes.state;
      const iterObj = unwrapPromiseValue(itRes.value);
      if (!iterObj || iterObj.kind !== D.V.OBJECT || !iterObj.objId) return null;
      const iterCell = D.overlayGet(state.heap, iterObj.objId);
      if (iterCell && (iterCell.kind === 'Generator' || iterCell.kind === 'Iterator')) {
        const se = collectSetElements(iterCell);
        return { state, items: se.items.slice(), exact: se.exact };
      }
      const nextRead = await readPropForIter(ctx, state, instr, iterObj, { propName: 'next' }, loc);
      state = nextRead.state;
      if (nextRead.revoked) return { state, items: [], exact: true };
      const nextMethod = nextRead.value;
      const nextClosures = nextMethod
        ? D.disjunctVariants(nextMethod).filter(v => v && (v.kind === D.V.CLOSURE || v.boundCall))
        : [];
      if (nextClosures.length === 0) return null;

      // Derive finite numeric threshold bounds solely from constants appearing in
      // `next()`'s IR, the iterator's initial fields, and referenced array lengths.
      let minThresh = 0;
      let maxThresh = 0;
      const observeBound = (n) => {
        if (typeof n === 'number' && Number.isFinite(n)) {
          if (n < minThresh) minThresh = n;
          if (n > maxThresh) maxThresh = n;
        }
      };
      for (let ci = 0; ci < nextClosures.length; ci++) {
        const nc = nextClosures[ci];
        const fn = nc.functionId ? getFunctionById(ctx.module, nc.functionId) : null;
        if (fn && fn.cfg) {
          for (const [, blk] of fn.cfg.blocks) {
            for (const ins of blk.instructions) {
              if (ins.op === OP.CONST && typeof ins.value === 'number') observeBound(ins.value);
            }
          }
        }
        if (nc.captures) {
          for (const cap of nc.captures) {
            if (!cap) continue;
            const envIds = cap.envCellIds ? Array.from(cap.envCellIds) : (cap.envCellId ? [cap.envCellId] : []);
            for (let ei = 0; ei < envIds.length; ei++) {
              const ec = D.overlayGet(state.heap, envIds[ei]);
              const ev = ec && ec.fields ? ec.fields[cap.slotKey] : null;
              if (ev && ev.kind === D.V.CONCRETE && typeof ev.value === 'number') observeBound(ev.value);
              if (ev && ev.kind === D.V.OBJECT && ev.objId) {
                const cc = D.overlayGet(state.heap, ev.objId);
                if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) {
                  const cv = cc.fields.v;
                  if (cv.kind === D.V.CONCRETE && typeof cv.value === 'number') observeBound(cv.value);
                  if (cv.kind === D.V.OBJECT && cv.objId) {
                    const tc = D.overlayGet(state.heap, cv.objId);
                    if (tc && tc.fields && tc.fields.length && tc.fields.length.kind === D.V.CONCRETE) {
                      observeBound(tc.fields.length.value);
                    }
                  }
                } else if (cc && cc.fields && cc.fields.length && cc.fields.length.kind === D.V.CONCRETE) {
                  observeBound(cc.fields.length.value);
                }
              }
            }
          }
        }
      }
      const collectCellBounds = (objRef) => {
        if (!objRef || objRef.kind !== D.V.OBJECT || !objRef.objId) return;
        const c = D.overlayGet(state.heap, objRef.objId);
        if (!c || !c.fields) return;
        for (const k in c.fields) {
          const fv = c.fields[k];
          if (fv && fv.kind === D.V.CONCRETE && typeof fv.value === 'number') observeBound(fv.value);
          if (fv && fv.kind === D.V.OBJECT && fv.objId) {
            const fc = D.overlayGet(state.heap, fv.objId);
            if (fc && fc.fields && fc.fields.length && fc.fields.length.kind === D.V.CONCRETE) {
              observeBound(fc.fields.length.value);
            }
          }
        }
      };
      collectCellBounds(srcVal);
      collectCellBounds(iterObj);

      const snapshotIterState = (st) => {
        const parts = [];
        let outOfBounds = false;
        const checkVal = (v) => {
          if (v && v.kind === D.V.CONCRETE && typeof v.value === 'number' &&
              (v.value > maxThresh + 1 || v.value < minThresh - 1)) {
            outOfBounds = true;
          }
        };
        const ic = D.overlayGet(st.heap, iterObj.objId);
        if (ic && ic.fields) {
          const ks = Object.keys(ic.fields).sort();
          for (let i = 0; i < ks.length; i++) {
            const fv = ic.fields[ks[i]];
            checkVal(fv);
            parts.push('i:' + ks[i] + '=' + (fv ? D.valueFingerprint(fv, true) : ''));
          }
        }
        for (let ci = 0; ci < nextClosures.length; ci++) {
          const nc = nextClosures[ci];
          if (!nc.captures) continue;
          for (const cap of nc.captures) {
            if (!cap) continue;
            const envIds = cap.envCellIds ? Array.from(cap.envCellIds).sort() : (cap.envCellId ? [cap.envCellId] : []);
            for (let ei = 0; ei < envIds.length; ei++) {
              const ec = D.overlayGet(st.heap, envIds[ei]);
              const ev = ec && ec.fields ? ec.fields[cap.slotKey] : null;
              if (ev && ev.kind === D.V.OBJECT && ev.objId) {
                const cc = D.overlayGet(st.heap, ev.objId);
                if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) {
                  checkVal(cc.fields.v);
                  parts.push('c:' + cap.slotKey + '@' + envIds[ei] + '=' + D.valueFingerprint(cc.fields.v, true));
                }
              }
            }
          }
        }
        return { sig: parts.join('|'), outOfBounds };
      };

      const items = [];
      let exact = true;
      const seenStepSigs = new Set();
      while (true) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          exact = false;
          break;
        }
        const snap = snapshotIterState(state);
        if (seenStepSigs.has(snap.sig) || snap.outOfBounds) {
          exact = false;
          break;
        }
        seenStepSigs.add(snap.sig);
        const stepCall = await invokeCalleeValue(ctx, state, instr, nextMethod, iterObj, [], loc);
        state = stepCall.state;
        let stepObj = stepCall.value;
        if (usingAsync && stepObj && stepObj.rejectionValue) {
          state = D.addPendingThrown(state, stepObj.rejectionValue, ctx.typeDB);
        }
        stepObj = unwrapPromiseValue(stepObj);
        if (!stepObj || stepObj.kind !== D.V.OBJECT || !stepObj.objId) {
          exact = false;
          break;
        }
        const doneRead = await readPropForIter(ctx, state, instr, stepObj, { propName: 'done' }, loc);
        state = doneRead.state;
        const valRead = await readPropForIter(ctx, state, instr, stepObj, { propName: 'value' }, loc);
        state = valRead.state;
        const doneVal = doneRead.value;
        let valVal = valRead.value;
        const doneTruth = D.truthiness(doneVal);
        if (doneTruth === true) {
          break;
        }
        if (usingAsync && valVal && valVal.rejectionValue) {
          state = D.addPendingThrown(state, valVal.rejectionValue, ctx.typeDB);
        }
        if (usingAsync) valVal = unwrapPromiseValue(valVal);
        if (doneTruth === false) {
          items.push(valVal);
          continue;
        }
        if (valVal && valVal.kind !== D.V.BOTTOM) items.push(valVal);
        exact = false;
        break;
      }
      return { state, items, exact, iterObj };
    } finally {
      ctx.step.inCustomIter.delete(guardKey);
    }
  }

  return {
    serializeUrlSearchParamsValue,
    coerceObjectToPrimitive,
    materializeCustomIterable,
  };
}

module.exports = Object.freeze({ createCoercionIter });
