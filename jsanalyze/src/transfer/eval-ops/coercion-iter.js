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
const { isStringLikeValue } = require('../operators.js');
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

  // ECMA-262 §7.1.1 ToPrimitive(input, preferredType):
  //   1. If `input[Symbol.toPrimitive]` is a user callable, invoke it with `hint`.
  //   2. Try user-defined `toString` / `valueOf` in hint order (before built-in
  //      defaults, so instance overrides like `err.toString = fn` and Proxy
  //      `get` traps take precedence).
  //   3. Built-in fast paths (`URLSearchParams`, `URL`, `Error`, `Array`).
  // Zero overhead for non-Object values (immediate return).
  async function resolveCustomToPrimitive(ctx, state, instr, objVal, hint, loc) {
    const NON_CALLABLE_OPAQUE_TYPES = new Set([
      'String', 'Number', 'Boolean', 'BigInt', 'Symbol', 'Array', 'Object',
      'RegExp', 'Date', 'Map', 'Set', 'WeakMap', 'WeakSet', 'Error',
      'TypeError', 'RangeError', 'ReferenceError', 'SyntaxError', 'URIError', 'EvalError',
      'ArrayBuffer', 'SharedArrayBuffer', 'DataView', 'Promise', 'URL', 'URLSearchParams',
    ]);
    const mayBeCallableForPrim = (val, skipObjValueOf) => {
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
    };
    // 1. Custom `obj[Symbol.toPrimitive](hint)` (including Proxy `get` traps / targets)
    const symRead = await readPropForIter(ctx, state, instr, objVal, { propName: 'toPrimitive', propKind: 'symbol' }, loc);
    state = symRead.state;
    if (symRead.revoked) return { state, handled: true, value: D.bottom() };
    const symFn = symRead.value;
    if (symFn && D.disjunctVariants(symFn).some(v => v && (v.kind === D.V.CLOSURE || v.boundCall))) {
      const r = await invokeCalleeValue(
        ctx, state, instr, symFn, objVal, [D.concrete(hint || 'default', 'string', loc)], loc
      );
      return { state: r.state, handled: true, value: r.value };
    }
    const symMayBeCallable = mayBeCallableForPrim(symFn, false);
    // 2. OrdinaryToPrimitive (§7.1.1.1): try `toString` / `valueOf` in hint order
    //    (takes precedence over built-in Error/URL/Array prototype defaults).
    const order = hint === 'string' ? ['toString', 'valueOf'] : ['valueOf', 'toString'];
    let anyOrdinaryMayYieldPrim = symMayBeCallable;
    for (let oi = 0; oi < order.length; oi++) {
      const mName = order[oi];
      const fnRead = await readPropForIter(ctx, state, instr, objVal, { propName: mName }, loc);
      state = fnRead.state;
      if (fnRead.revoked) return { state, handled: true, value: D.bottom() };
      const fnVal = fnRead.value;
      const userClosures = fnVal
        ? D.disjunctVariants(fnVal).filter(v => v && (v.kind === D.V.CLOSURE || v.boundCall))
        : [];
      if (userClosures.length > 0) {
        const callTarget = userClosures.length === 1 ? userClosures[0] : D.disjunct(userClosures, loc);
        const r = await invokeCalleeValue(ctx, state, instr, callTarget, objVal, [], loc);
        state = r.state;
        const rv = r.value;
        if (rv && rv.kind !== D.V.OBJECT) {
          return { state, handled: true, value: rv };
        }
        // User closure returned an Object: check if any non-closure sibling may still yield a primitive.
        const nonClosure = D.disjunctVariants(fnVal).filter(v => v && v.kind !== D.V.CLOSURE && !v.boundCall);
        if (nonClosure.length > 0 && mayBeCallableForPrim(nonClosure.length === 1 ? nonClosure[0] : D.disjunct(nonClosure, loc), mName === 'valueOf')) {
          anyOrdinaryMayYieldPrim = true;
        }
        continue;
      }
      if (!anyOrdinaryMayYieldPrim && mayBeCallableForPrim(fnVal, mName === 'valueOf')) {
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

  async function coerceObjectToPrimitive(ctx, state, instr, val, hint, loc) {
    if (!val || val.kind === D.V.BOTTOM) return { state, value: val };
    const isRefinedJsonObj = (v) => !!(v && v.kind === D.V.OPAQUE && v.jsonDecoded &&
      v.refinedProps && GEN.refinementLive(ctx, v.refinedProps) &&
      (hasOwn(v.refinedProps, 'toString') || hasOwn(v.refinedProps, 'valueOf')));
    if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
      let anyCoercible = false;
      for (let i = 0; i < val.variants.length; i++) {
        const vi = val.variants[i];
        if (vi && (vi.kind === D.V.OBJECT || isRefinedJsonObj(vi))) { anyCoercible = true; break; }
      }
      if (!anyCoercible) return { state, value: val };
      const outVals = [];
      let curSt = state;
      let anyThrew = false;
      for (let i = 0; i < val.variants.length; i++) {
        const vv = val.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind !== D.V.OBJECT && vv.kind !== D.V.DISJUNCT && !isRefinedJsonObj(vv)) {
          outVals.push(vv);
          continue;
        }
        const wasDefThrow = D.isDefiniteThrow(curSt);
        const r = await coerceObjectToPrimitive(ctx, curSt, instr, vv, hint, loc);
        if (!wasDefThrow && D.isDefiniteThrow(r.state)) {
          anyThrew = true;
          curSt = D.setDefiniteThrow(r.state, false);
        } else {
          curSt = r.state;
        }
        if (r.value && r.value.kind !== D.V.BOTTOM) outVals.push(r.value);
      }
      if (outVals.length === 0 && anyThrew) {
        curSt = markDefiniteThrow(ctx, curSt, D.opaque([], 'TypeError', loc), loc);
        return { state: curSt, value: D.bottom() };
      }
      if (anyThrew) curSt = markMayThrow(curSt);
      return { state: curSt, value: outVals.length > 0 ? D.joinMany(outVals, ctx.typeDB) : val };
    }
    if (isRefinedJsonObj(val)) {
      const custom = await resolveCustomToPrimitive(ctx, state, instr, val, hint, loc);
      state = custom.state;
      if (custom.handled) return { state, value: custom.value };
      return { state, value: val };
    }
    if (val.kind !== D.V.OBJECT || !val.objId) return { state, value: val };
    const cell = D.overlayGet(state.heap, val.objId);
    if (!cell) return { state, value: val };
    if (!ctx.step.inToPrimitive) ctx.step.inToPrimitive = new Set();
    const guardKey = val.objId + ':' + hint;
    if (ctx.step.inToPrimitive.has(guardKey)) return { state, value: val };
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
    ctx.step.inToPrimitive.add(guardKey);
    try {
      const custom = await resolveCustomToPrimitive(ctx, state, instr, val, hint, loc);
      state = custom.state;
      if (custom.handled) return wrapObjVia(state, custom.value);
      // Unwrap transparent Proxy target for built-in default coercions below.
      let effVal = val;
      let effCell = cell;
      if (effCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, val, null);
        if (chain.targets.length === 1 && chain.targets[0].kind === D.V.OBJECT && chain.targets[0].objId) {
          const tc = D.overlayGet(state.heap, chain.targets[0].objId);
          if (tc) { effVal = chain.targets[0]; effCell = tc; }
        }
      }
      // 3. Built-in boxed primitive wrappers (`new String(v)` / `new Number(v)` / `new Boolean(v)`)
      //    and live objects with well-known string coercion
      const boxedPrim = D.cellMeta(effCell, 'primitiveValue');
      if (boxedPrim && boxedPrim.kind !== D.V.BOTTOM) {
        return wrapObjVia(state, boxedPrim);
      }
      if (hint !== 'number') {
        if (effCell.kind === 'URLSearchParams' || effVal.typeName === 'URLSearchParams') {
          const ser = serializeUrlSearchParamsValue(state, effVal, loc);
          if (ser) return wrapObjVia(state, ser);
        }
        if ((effCell.kind === 'URL' || effVal.typeName === 'URL') && effCell.fields && effCell.fields.href) {
          return wrapObjVia(state, effCell.fields.href);
        }
        if (effCell.kind === 'RegExp') {
          const reMeta = D.cellMeta(effCell, 'regexVal');
          if (reMeta && reMeta.kind === D.V.CONCRETE && reMeta.value && typeof reMeta.value === 'object') {
            const src = RX.regexSourceOf(reMeta.value);
            if (src) {
              const s = '/' + (src.pattern || '(?:)') + '/' + (src.flags || '');
              return wrapObjVia(state, D.withFormula(D.concrete(s, 'string', loc, reMeta.labels), SMT.mkConst(s)), reMeta._via);
            }
          }
        }
        if (effVal.typeName && ERROR_CTORS.has(effVal.typeName) && effCell.fields) {
          const nm = effCell.fields.name && effCell.fields.name.kind === D.V.CONCRETE
            ? String(effCell.fields.name.value) : effVal.typeName;
          const mv = effCell.fields.message;
          if (mv && mv.kind === D.V.CONCRETE && typeof mv.value === 'string') {
            const s = mv.value ? (nm + ': ' + mv.value) : nm;
            return wrapObjVia(state, D.withFormula(D.concrete(s, 'string', loc, mv.labels), SMT.mkConst(s)), mv._via);
          }
          if (mv && mv.kind === D.V.OPAQUE) {
            return wrapObjVia(state, D.opaque(mv.assumptionIds || [], 'String', loc, mv.labels), mv._via);
          }
        }
      }
      // 4. Built-in Array default coercion (`[a, b] -> "a,b"`)
      if (isArrayCell(effVal, effCell)) {
        const info = inspectArrayCell(effCell);
        const isExactArr = info.exactLen !== null &&
          !D.cellMeta(effCell, 'widened') && !D.cellMeta(effCell, 'any');
        if (isExactArr) {
          let allConc = true;
          const parts = [];
          let labels = effVal.labels || D.EMPTY_LABELS;
          let elemVia = effVal._via || null;
          const idSet = new Set(effVal.assumptionIds || []);
          let firstCoerced = null;
          for (let i = 0; i < info.exactLen; i++) {
            const k = String(i);
            let ev;
            if (effCell.getters && hasOwn(effCell.getters, k)) {
              const gVal = effCell.getters[k];
              if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                const gr = await invokeCalleeValue(ctx, state, instr, gVal, effVal, [], loc);
                state = gr.state;
                ev = unwrapPromiseValue(gr.value);
              } else {
                ev = D.concrete(undefined, undefined, loc);
              }
            } else {
              ev = hasOwn(info.fields, k) ? unwrapPromiseValue(info.fields[k]) : D.concrete(undefined, undefined, loc);
            }
            if (ev && (ev.kind === D.V.OBJECT || ev.kind === D.V.DISJUNCT)) {
              const er = await coerceObjectToPrimitive(ctx, state, instr, ev, 'string', loc);
              state = er.state;
              ev = er.value;
            }
            if (i === 0) firstCoerced = ev;
            if (ev && ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
            if (ev && ev._via && ev._via.length > 0) elemVia = D.mergeVia(elemVia, ev._via);
            if (ev && ev.assumptionIds) for (const id of ev.assumptionIds) idSet.add(id);
            if (ev && ev.kind === D.V.CONCRETE) {
              parts.push(ev.value == null ? '' : String(ev.value));
            } else {
              allConc = false;
            }
          }
          const ids = idSet.size > 0 ? Array.from(idSet) : [];
          if (allConc) {
            const joinedStr = parts.join(',');
            let out = D.withFormula(D.concrete(joinedStr, 'string', loc, labels), SMT.mkConst(joinedStr));
            if (ids.length > 0) out = D.withAssumptionIds(out, ids);
            return wrapObjVia(state, out, elemVia);
          }
          if (info.exactLen === 1 && firstCoerced && isStringLikeValue(firstCoerced)) {
            return wrapObjVia(state, firstCoerced, elemVia);
          }
          return wrapObjVia(state, D.opaque(ids, 'String', loc, labels), elemVia);
        }
        // Widened or dynamic-length Array: iteratively traverse all reachable
        // array elements with a visited object-id set so cyclic widened-array
        // graphs (e.g. `a = a.concat(b)` across merged objects) run in O(V + E)
        // instead of O(V!) while preserving every nested taint label, assumption
        // id, getter, and custom Symbol.toPrimitive/toString/valueOf side effect.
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
        for (let wi = 0; wi < arrWork.length; wi++) {
          const cur = arrWork[wi];
          absorbMeta(cur.v);
          const elemSources = [];
          if (cur.info.joinedElems) elemSources.push(cur.info.joinedElems);
          if (cur.c.getters) {
            for (const gk in cur.c.getters) {
              if (!/^\d+$/.test(gk)) continue;
              const gVal = cur.c.getters[gk];
              if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                const gr = await invokeCalleeValue(ctx, state, instr, gVal, cur.v, [], loc);
                state = gr.state;
                if (gr.value && gr.value.kind !== D.V.BOTTOM) elemSources.push(gr.value);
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
              const ec = D.overlayGet(state.heap, ev.objId);
              if (!ec) continue;
              const subGuard = ev.objId + ':string';
              if (ctx.step.inToPrimitive.has(subGuard)) continue;
              if (ec.kind !== 'Proxy' && isArrayCell(ev, ec)) {
                const eInfo = inspectArrayCell(ec);
                const eIsExact = eInfo.exactLen !== null &&
                  !D.cellMeta(ec, 'widened') && !D.cellMeta(ec, 'any');
                if (!eIsExact && !D.cellMeta(ec, 'primitiveValue')) {
                  ctx.step.inToPrimitive.add(subGuard);
                  let subCustom;
                  try {
                    subCustom = await resolveCustomToPrimitive(ctx, state, instr, ev, 'string', loc);
                  } finally {
                    ctx.step.inToPrimitive.delete(subGuard);
                  }
                  state = subCustom.state;
                  if (subCustom.handled) {
                    absorbMeta(subCustom.value);
                  } else {
                    arrWork.push({ v: ev, c: ec, info: eInfo });
                  }
                  continue;
                }
              }
              const er = await coerceObjectToPrimitive(ctx, state, instr, ev, 'string', loc);
              state = er.state;
              absorbMeta(er.value);
            }
          }
        }
        const ids = idSet.size > 0 ? Array.from(idSet) : [];
        return wrapObjVia(state, D.opaque(ids, 'String', loc, labels), elemVia);
      }
      return { state, value: val };
    } finally {
      ctx.step.inToPrimitive.delete(guardKey);
    }
  }

  async function readPropForIter(ctx, state, instr, objVal, propSpec, loc) {
    if (objVal && objVal.kind === D.V.OBJECT && objVal.objId) {
      const c = D.overlayGet(state.heap, objVal.objId);
      if (c && c.kind === 'Proxy') {
        const chain = resolveProxyChain(state, objVal, 'get');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markMayThrow(state);
          return { state, value: D.bottom(), revoked: true, proxyChain: chain };
        }
        if (chain.revoked) state = markMayThrow(state);
        const keyVal = propSpec.propKind === 'symbol'
          ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propSpec.propName }))
          : D.concrete(propSpec.propName, 'string', loc);
        let outVal = null;
        for (let ti = 0; ti < chain.traps.length; ti++) {
          const tr = chain.traps[ti];
          const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, keyVal, objVal], loc);
          state = r.state;
          if (r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        for (let ti = 0; ti < chain.targets.length; ti++) {
          const pv = propLookupForVariant(ctx, state, chain.targets[ti], propSpec, loc);
          if (pv && pv.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, pv, ctx.typeDB) : pv;
          }
        }
        return { state, value: outVal || D.concrete(undefined, undefined, loc), revoked: false, proxyChain: chain };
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
          v && v.kind === D.V.BOUND_METHOD && v.methodName === DEFAULT_ITERATOR_METHOD);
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
