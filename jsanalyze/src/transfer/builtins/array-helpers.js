// transfer/builtins/array-helpers.js — Shared Array/TypedArray/Proxy-Array helpers
// Strictly iterative, catch-free helper module shared by Array/Binary builtin handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const RX = require('../../regex.js');

function createArrayHelpers(deps) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, propLookupForVariant, writePropCore,
    writeHeapCell, invokeCalleeValue, siteObjId, resolveProxyChain, markMayThrow,
    isArrayCell, inspectArrayCell, allocArrayFromValues, isCallableValue, coerceTypedArrayWriteVal,
  } = deps;

  function toIntOrZero(n) {
    if (Number.isNaN(n)) return 0;
    const t = Math.trunc(n);
    return t === 0 ? 0 : t;
  }

  function normRelIndex(n, len) {
    const iv = toIntOrZero(n);
    return iv < 0 ? Math.max(len + iv, 0) : Math.min(iv, len);
  }

  function concreteToString(v) {
    if (!v) return null;
    if (v.kind === D.V.OPAQUE && v.typeName === 'Symbol') return { threw: true };
    if (v.kind !== D.V.CONCRETE) return null;
    if (typeof v.value === 'symbol') return { threw: true };
    if (v.value && typeof v.value === 'object') {
      const src = RX.regexSourceOf(v.value);
      if (src) return { str: '/' + (src.pattern || '(?:)') + '/' + (src.flags || '') };
      return null;
    }
    return { str: String(v.value) };
  }

  function isSymbolValue(v) {
    return !!(v && ((v.kind === D.V.CONCRETE && typeof v.value === 'symbol') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'Symbol')));
  }

  // Returns `'definite'` if every variant is provably non-callable, `'may'` if
  // some variants are non-callable and others may be callable, or `null`.
  function nonCallableKind(ctx, state, v) {
    if (!v || v.kind === D.V.BOTTOM) return null;
    const vars = D.disjunctVariants(v);
    if (vars.length === 0) return null;
    let anyNon = false;
    let allNon = true;
    for (let i = 0; i < vars.length; i++) {
      const x = vars[i];
      if (!x || x.kind === D.V.BOTTOM) continue;
      let isNon = false;
      if (x.kind === D.V.CONCRETE || x.kind === D.V.INTERVAL ||
          x.kind === D.V.STR_PATTERN || x.kind === D.V.ONE_OF || x.kind === D.V.KEY_LIST) {
        isNon = true;
      } else if (x.kind === D.V.OBJECT && x.objId) {
        const c = D.overlayGet(state.heap, x.objId);
        if (c && c.kind !== 'Proxy' && !isCallableValue(ctx, x)) isNon = true;
      } else if (x.kind === D.V.OPAQUE && (
                  x.jsonDecoded ||
                  (x.jsonOrProto && x.typeName === 'Object' && !(x.typeNames && x.typeNames.has('Function'))) ||
                  (x.typeName && !(x.typeNames && x.typeNames.size > 1) &&
                   (x.typeName === 'String' || x.typeName === 'Number' || x.typeName === 'Boolean' ||
                    x.typeName === 'BigInt' || x.typeName === 'Symbol' || x.typeName === 'Array')))) {
        isNon = true;
      }
      if (isNon) anyNon = true;
      else allNon = false;
    }
    if (!anyNon) return null;
    return allNon ? 'definite' : 'may';
  }

  const PROXY_ARRAY_READ_METHODS = new Set([
    'join', 'toString', 'concat', 'slice', 'at', 'toReversed', 'with',
    'toSorted', 'toSpliced', 'flat', 'forEach', 'map', 'flatMap', 'filter',
    'find', 'findLast', 'findIndex', 'findLastIndex', 'some', 'every',
    'reduce', 'reduceRight', 'includes', 'indexOf', 'lastIndexOf',
  ]);
  const PROXY_ARRAY_MUTATE_METHODS = new Set([
    'push', 'pop', 'shift', 'unshift', 'splice', 'reverse', 'sort', 'fill', 'copyWithin',
  ]);
  const TYPED_ARRAY_BPE = Object.freeze({
    Int8Array: 1, Uint8Array: 1, Uint8ClampedArray: 1,
    Int16Array: 2, Uint16Array: 2,
    Int32Array: 4, Uint32Array: 4,
    Float32Array: 4, Float64Array: 8,
    BigInt64Array: 8, BigUint64Array: 8,
  });

  function tryConcreteDefaultSort(info, cell, cmp, loc) {
    const hasCmp = cmp && cmp.kind !== D.V.BOTTOM &&
      !(cmp.kind === D.V.CONCRETE && cmp.value === undefined);
    if (hasCmp) return null;
    if (info.exactLen === null || info.exactLen > 256) return null;
    if (cell.maybeAbsentFields && cell.maybeAbsentFields.size > 0) return null;
    const items = [];
    for (let i = 0; i < info.exactLen; i++) {
      if (!hasOwn(info.fields, String(i))) {
        items.push({ hole: true, val: D.concrete(undefined, undefined, loc) });
        continue;
      }
      const v = info.fields[String(i)];
      if (!v || v.kind !== D.V.CONCRETE) return null;
      const t = typeof v.value;
      if (t === 'object' && v.value !== null) return null;
      items.push({ hole: false, val: v });
    }
    items.sort((a, b) => {
      if (a.hole && b.hole) return 0;
      if (a.hole) return 1;
      if (b.hole) return -1;
      const au = a.val.value === undefined;
      const bu = b.val.value === undefined;
      if (au && bu) return 0;
      if (au) return 1;
      if (bu) return -1;
      const as = String(a.val.value);
      const bs = String(b.val.value);
      return as < bs ? -1 : (as > bs ? 1 : 0);
    });
    return items;
  }

  function allocTypedArrayFromValues(ctx, state, instr, tag, taName, bpe, elems, exact, loc) {
    const taId = siteObjId(ctx, state, instr, tag);
    const fields = Object.create(null);
    const taMeta = Object.create(null);
    fields.BYTES_PER_ELEMENT = D.concrete(bpe, 'number', loc);
    let taLabels = D.EMPTY_LABELS;
    const taIds = [];
    const seenIds = new Set();
    const recordElemTaint = (v) => {
      if (!v) return;
      if (v.labels && v.labels.size > 0) taLabels = mergeLabelSets(taLabels, v.labels);
      if (v.assumptionIds) {
        for (let ai = 0; ai < v.assumptionIds.length; ai++) {
          const id = v.assumptionIds[ai];
          if (!seenIds.has(id)) { seenIds.add(id); taIds.push(id); }
        }
      }
    };
    const isBig = taName === 'BigInt64Array' || taName === 'BigUint64Array';
    const taSpec = { typeName: taName };
    let coerceThrew = false;
    const coerceElem = (raw) => {
      const ev = unwrapPromiseValue(raw);
      if (!ev || ev.kind === D.V.BOTTOM) {
        if (isBig) { coerceThrew = true; return null; }
        return D.concrete(0, 'number', loc);
      }
      recordElemTaint(ev);
      if ((ev.kind === D.V.CONCRETE && typeof ev.value === 'symbol') ||
          (ev.kind === D.V.OPAQUE && ev.typeName === 'Symbol')) {
        coerceThrew = true;
        return null;
      }
      if (ev.kind === D.V.CONCRETE) {
        if (isBig) {
          if (typeof ev.value === 'number' || ev.value === undefined || ev.value === null) {
            coerceThrew = true;
            return null;
          }
          return ev;
        }
        if (typeof ev.value === 'bigint') {
          coerceThrew = true;
          return null;
        }
        if (typeof ev.value === 'number') return ev;
        let numVal = D.concrete(Number(ev.value) || 0, 'number', loc, ev.labels);
        if (ev.assumptionIds && ev.assumptionIds.length > 0) numVal = D.withAssumptionIds(numVal, ev.assumptionIds);
        return numVal;
      }
      if (ev.kind === D.V.OPAQUE && ((isBig && ev.typeName === 'Number') || (!isBig && ev.typeName === 'BigInt'))) {
        coerceThrew = true;
        return null;
      }
      return coerceTypedArrayWriteVal(taSpec, ev, loc);
    };
    let elemLen = null;
    if (exact) {
      elemLen = elems.length;
      for (let i = 0; i < elems.length; i++) {
        const cv = coerceElem(elems[i]);
        if (coerceThrew) return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        fields[String(i)] = cv;
      }
    } else {
      let joined = null;
      for (let i = 0; i < elems.length; i++) {
        const cv = coerceElem(elems[i]);
        if (coerceThrew) return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        joined = joined ? D.join(joined, cv) : cv;
      }
      if (joined) taMeta.any = joined;
    }
    const lenVal = elemLen !== null
      ? D.withFormula(D.concrete(elemLen, 'number', loc), SMT.mkConst(elemLen))
      : D.opaque([], 'Number', loc);
    const byteLenVal = elemLen !== null
      ? D.withFormula(D.concrete(elemLen * bpe, 'number', loc), SMT.mkConst(elemLen * bpe))
      : D.opaque([], 'Number', loc);
    let abAny = taMeta.any || null;
    for (const fk in fields) {
      if (!/^\d+$/.test(fk)) continue;
      const fv = fields[fk];
      if (fv && fv.labels && fv.labels.size > 0) {
        abAny = abAny ? D.join(abAny, fv) : fv;
      }
    }
    const abId = siteObjId(ctx, state, instr, tag + 'b');
    const abCellObj = {
      kind: 'ArrayBuffer',
      fields: Object.freeze({ byteLength: byteLenVal }),
      typeName: 'ArrayBuffer',
      origin: loc,
    };
    if (abAny) {
      abCellObj.meta = Object.freeze({
        any: abAny,
        writer: D.concrete(taId, 'string', loc),
      });
    }
    state = writeHeapCell(state, abId, Object.freeze(abCellObj));
    fields.length = lenVal;
    fields.byteLength = byteLenVal;
    fields.byteOffset = D.concrete(0, 'number', loc);
    fields.buffer = D.objectRef(abId, 'ArrayBuffer', loc, taLabels);
    const taCellObj = {
      kind: 'TypedArray',
      fields: Object.freeze(fields),
      typeName: taName,
      origin: loc,
    };
    if (Object.keys(taMeta).length > 0) taCellObj.meta = Object.freeze(taMeta);
    state = writeHeapCell(state, taId, Object.freeze(taCellObj));
    let taRef = D.objectRef(taId, taName, loc, taLabels);
    if (taIds.length > 0) taRef = D.withAssumptionIds(taRef, taIds);
    return { state, value: taRef };
  }

  async function readProxyProp(ctx, state, instr, proxyVal, propName, loc) {
    const getChain = resolveProxyChain(state, proxyVal, 'get');
    if (getChain.revoked && getChain.traps.length === 0 && getChain.targets.length === 0) {
      return { state: markMayThrow(state), value: D.bottom(), revoked: true };
    }
    if (getChain.revoked) state = markMayThrow(state);
    let acc = null;
    for (let gi = 0; gi < getChain.traps.length; gi++) {
      const tr = getChain.traps[gi];
      const r = await invokeCalleeValue(
        ctx, state, instr, tr.trap, tr.handler,
        [tr.target, D.concrete(propName, 'string', loc), proxyVal], loc
      );
      state = r.state;
      if (r.value && r.value.kind !== D.V.BOTTOM) {
        acc = acc ? D.join(acc, r.value, ctx.typeDB) : r.value;
      }
    }
    for (let ti = 0; ti < getChain.targets.length; ti++) {
      const v = propLookupForVariant(ctx, state, getChain.targets[ti], { propName }, loc);
      if (v && v.kind !== D.V.BOTTOM) {
        acc = acc ? D.join(acc, v, ctx.typeDB) : v;
      }
    }
    return { state, value: acc || D.concrete(undefined, undefined, loc), revoked: false };
  }

  // Materialize a Proxy-wrapped Array's elements through its `get` trap chain
  // (`length` and `0..length-1`), matching ECMA-262 `Array.prototype.*` indexed
  // property reads without requiring `Symbol.iterator`.
  async function materializeProxyArray(ctx, state, instr, proxyVal, loc) {
    if (!proxyVal || proxyVal.kind !== D.V.OBJECT || !proxyVal.objId) return null;
    const cell = D.overlayGet(state.heap, proxyVal.objId);
    if (!cell || cell.kind !== 'Proxy') return null;
    const targetChain = resolveProxyChain(state, proxyVal, null);
    if (targetChain.revoked && targetChain.targets.length === 0) {
      return { state, items: [], exact: true, revoked: true };
    }
    const arrayTargets = [];
    for (let ti = 0; ti < targetChain.targets.length; ti++) {
      const pt = targetChain.targets[ti];
      if (pt && pt.kind === D.V.OBJECT && pt.objId) {
        const ptc = D.overlayGet(state.heap, pt.objId);
        if (isArrayCell(pt, ptc)) arrayTargets.push({ ref: pt, cell: ptc });
      }
    }
    if (arrayTargets.length === 0) return null;
    if (targetChain.revoked) state = markMayThrow(state);
    const getChain = resolveProxyChain(state, proxyVal, 'get');
    const hasGetTrap = getChain.traps.length > 0;
    const lenRead = await readProxyProp(ctx, state, instr, proxyVal, 'length', loc);
    state = lenRead.state;
    if (lenRead.revoked) return { state, items: [], exact: true, revoked: true };
    let exactLen = null;
    let exact = arrayTargets.length === 1 && targetChain.targets.length === 1;
    if (exact) {
      const info = inspectArrayCell(arrayTargets[0].cell);
      if (lenRead.value && lenRead.value.kind === D.V.CONCRETE &&
          typeof lenRead.value.value === 'number' &&
          Number.isInteger(lenRead.value.value) && lenRead.value.value >= 0) {
        exactLen = lenRead.value.value;
      } else if (!hasGetTrap && info.exactLen !== null) {
        exactLen = info.exactLen;
      }
    }
    const items = [];
    if (exact && exactLen !== null) {
      for (let i = 0; i < exactLen; i++) {
        const er = await readProxyProp(ctx, state, instr, proxyVal, String(i), loc);
        state = er.state;
        if (er.revoked) return { state, items: [], exact: true, revoked: true };
        items.push(er.value);
      }
      return { state, items, exact: true, revoked: false };
    }
    exact = false;
    let joined = null;
    for (let ai = 0; ai < getChain.targets.length; ai++) {
      const gt = getChain.targets[ai];
      if (gt && gt.kind === D.V.OBJECT && gt.objId) {
        const gtc = D.overlayGet(state.heap, gt.objId);
        if (isArrayCell(gt, gtc)) {
          const info = inspectArrayCell(gtc);
          if (info.joinedElems) joined = joined ? D.join(joined, info.joinedElems, ctx.typeDB) : info.joinedElems;
        }
      }
    }
    if (hasGetTrap) {
      const dynIdxKey = D.withSanitizedFor(
        D.opaque([], 'String', loc),
        D.freezeSet(['arr-idx', 'num', '!__proto__', '!constructor', '!prototype', '!str:length'])
      );
      for (let gi = 0; gi < getChain.traps.length; gi++) {
        const tr = getChain.traps[gi];
        const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, dynIdxKey, proxyVal], loc);
        state = r.state;
        if (r.value && r.value.kind !== D.V.BOTTOM) {
          joined = joined ? D.join(joined, r.value, ctx.typeDB) : r.value;
        }
      }
    }
    if (joined) items.push(joined);
    return { state, items, exact: false, revoked: false };
  }


  async function handleProxyArray(ctx, state, instr, tv, effectiveArgs, loc, weak, m, dispatchCell, allowGeneric) {
    if (!PROXY_ARRAY_READ_METHODS.has(m) && !PROXY_ARRAY_MUTATE_METHODS.has(m)) return null;
    const targetChain = resolveProxyChain(state, tv, null);
    if (targetChain.revoked && targetChain.targets.length === 0) {
      return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    }
    const arrayTargets = [];
    for (let ti = 0; ti < targetChain.targets.length; ti++) {
      const pt = targetChain.targets[ti];
      if (pt && pt.kind === D.V.OBJECT && pt.objId) {
        const ptc = D.overlayGet(state.heap, pt.objId);
        if (isArrayCell(pt, ptc)) arrayTargets.push(pt);
      }
    }
    const genericMutate = !!(allowGeneric && PROXY_ARRAY_MUTATE_METHODS.has(m));
    if (arrayTargets.length > 0 || genericMutate) {
      if (targetChain.revoked) state = markMayThrow(state);
      if (PROXY_ARRAY_READ_METHODS.has(m)) {
        const mat = await materializeProxyArray(ctx, state, instr, tv, loc);
        if (mat && mat.revoked) {
          return { state: mat.state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (mat) {
          state = mat.state;
          const snap = allocArrayFromValues(
            ctx, state, instr, 'pa_' + m, mat.items, mat.exact ? mat.items.length : null, loc
          );
          return await dispatchCell(ctx, snap.state, instr, snap.ref, effectiveArgs, loc, weak, m);
        }
      } else {
        const setChain = resolveProxyChain(state, tv, 'set');
        if (setChain.revoked && setChain.traps.length === 0 && setChain.targets.length === 0) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (genericMutate && setChain.traps.length === 0 && arrayTargets.length === 0) return null;
        if (setChain.revoked) state = markMayThrow(state);
        if (m === 'push' && setChain.traps.length > 0) {
          const getChainPush = resolveProxyChain(state, tv, 'get');
          const lenRead = await readProxyProp(ctx, state, instr, tv, 'length', loc);
          state = lenRead.state;
          if (lenRead.revoked) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let exactLen = null;
          if (lenRead.value && lenRead.value.kind === D.V.CONCRETE &&
              typeof lenRead.value.value === 'number' &&
              Number.isInteger(lenRead.value.value) && lenRead.value.value >= 0) {
            exactLen = lenRead.value.value;
          } else if (getChainPush.traps.length === 0 && arrayTargets.length === 1) {
            const ptc = D.overlayGet(state.heap, arrayTargets[0].objId);
            if (ptc) exactLen = inspectArrayCell(ptc).exactLen;
          }
          if (exactLen !== null && !weak) {
            for (let i = 0; i < effectiveArgs.length; i++) {
              state = await writePropCore(ctx, state, tv, String(exactLen + i), effectiveArgs[i], loc, false);
            }
            const retLen = D.concrete(exactLen + effectiveArgs.length, 'number', loc);
            state = await writePropCore(ctx, state, tv, 'length', retLen, loc, false);
            return { state, value: retLen };
          }
          let acc = null;
          for (let i = 0; i < effectiveArgs.length; i++) {
            acc = acc ? D.join(acc, effectiveArgs[i]) : effectiveArgs[i];
          }
          if (acc) state = await writePropCore(ctx, state, tv, '0', acc, loc, true);
          const retLen = D.interval(0, Infinity, loc, undefined, true);
          state = await writePropCore(ctx, state, tv, 'length', retLen, loc, true);
          return { state, value: retLen };
        }
        // ECMA-262 §23.1.3 + §10.5.9: Array.prototype mutators only mutate the
        // underlying target directly when no `set` trap intercepts `[[Set]]`.
        // Any Proxy variant with a `set` trap MUST route element/length updates
        // exclusively through `get`/`set`/`deleteProperty` traps so an opaque
        // backing target (such as a metadata tuple `[state]` behind a handler)
        // is never corrupted by direct target mutation.
        const untrappedArrayTargets = [];
        for (let ti = 0; ti < setChain.targets.length; ti++) {
          const st = setChain.targets[ti];
          if (st && st.kind === D.V.OBJECT && st.objId) {
            const stc = D.overlayGet(state.heap, st.objId);
            if (isArrayCell(st, stc)) untrappedArrayTargets.push(st);
          }
        }
        const multiWeak = weak || untrappedArrayTargets.length > 1 || setChain.traps.length > 0;
        let retVal = null;
        for (let ai = 0; ai < untrappedArrayTargets.length; ai++) {
          const r = await dispatchCell(ctx, state, instr, untrappedArrayTargets[ai], effectiveArgs, loc, multiWeak, m);
          if (r) {
            state = r.state;
            if (r.threw) return r;
            if (r.value) retVal = retVal ? D.join(retVal, r.value, ctx.typeDB) : r.value;
          }
        }
        if (setChain.traps.length > 0) {
          const idxKey = D.withSanitizedFor(
            D.opaque([], 'String', loc),
            D.freezeSet(['arr-idx', 'num', '!__proto__', '!constructor', '!prototype', '!str:length'])
          );
          const needsElemRead = (m === 'pop' || m === 'shift' || m === 'unshift' ||
            m === 'splice' || m === 'reverse' || m === 'sort' || m === 'copyWithin');
          let elemVal = null;
          if (needsElemRead) {
            const getChainMut = resolveProxyChain(state, tv, 'get');
            if (getChainMut.revoked) state = markMayThrow(state);
            for (let gi = 0; gi < getChainMut.traps.length; gi++) {
              const gtr = getChainMut.traps[gi];
              const gr = await invokeCalleeValue(ctx, state, instr, gtr.trap, gtr.handler, [gtr.target, idxKey, tv], loc);
              state = gr.state;
              if (gr.value && gr.value.kind !== D.V.BOTTOM) {
                elemVal = elemVal ? D.join(elemVal, gr.value, ctx.typeDB) : gr.value;
              }
            }
            for (let ti = 0; ti < getChainMut.targets.length; ti++) {
              const gt = getChainMut.targets[ti];
              if (gt && gt.kind === D.V.OBJECT && gt.objId) {
                const gtc = D.overlayGet(state.heap, gt.objId);
                if (isArrayCell(gt, gtc)) {
                  const info = inspectArrayCell(gtc);
                  if (info.joinedElems) elemVal = elemVal ? D.join(elemVal, info.joinedElems, ctx.typeDB) : info.joinedElems;
                }
              }
            }
          }
          const writtenParts = [];
          if (m === 'unshift') {
            for (let i = 0; i < effectiveArgs.length; i++) writtenParts.push(effectiveArgs[i]);
            if (elemVal) writtenParts.push(elemVal);
          } else if (m === 'fill') {
            writtenParts.push(effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc));
          } else if (m === 'splice') {
            for (let i = 2; i < effectiveArgs.length; i++) writtenParts.push(effectiveArgs[i]);
            if (elemVal) writtenParts.push(elemVal);
          } else if (m === 'shift' || m === 'reverse' || m === 'sort' || m === 'copyWithin') {
            if (elemVal) writtenParts.push(elemVal);
          }
          const writeVal = writtenParts.length === 1
            ? writtenParts[0]
            : (writtenParts.length > 1 ? D.joinMany(writtenParts, ctx.typeDB) : null);
          if (writeVal && writeVal.kind !== D.V.BOTTOM) {
            for (let ti = 0; ti < setChain.traps.length; ti++) {
              const tr = setChain.traps[ti];
              const r = await invokeCalleeValue(
                ctx, state, instr, tr.trap, tr.handler,
                [tr.target, idxKey, writeVal, tv], loc
              );
              state = r.state;
            }
          }
          if (m === 'pop' || m === 'shift' || m === 'splice') {
            const delChain = resolveProxyChain(state, tv, 'deleteProperty');
            if (delChain.revoked) state = markMayThrow(state);
            for (let di = 0; di < delChain.traps.length; di++) {
              const dtr = delChain.traps[di];
              const dr = await invokeCalleeValue(
                ctx, state, instr, dtr.trap, dtr.handler, [dtr.target, idxKey], loc
              );
              state = dr.state;
            }
          }
          if (m === 'pop' || m === 'shift' || m === 'unshift' || m === 'splice') {
            const lenKey = D.concrete('length', 'string', loc);
            const lenVal = D.interval(0, Infinity, loc, undefined, true);
            for (let ti = 0; ti < setChain.traps.length; ti++) {
              const tr = setChain.traps[ti];
              const r = await invokeCalleeValue(
                ctx, state, instr, tr.trap, tr.handler,
                [tr.target, lenKey, lenVal, tv], loc
              );
              state = r.state;
            }
          }
          let trapRet = null;
          if (m === 'splice') {
            const delElem = elemVal || D.concrete(undefined, undefined, loc);
            const spArr = allocArrayFromValues(ctx, state, instr, 'pa_splice', [], null, loc, { anyElem: delElem });
            state = spArr.state;
            trapRet = spArr.ref;
          } else if (m === 'pop' || m === 'shift') {
            trapRet = elemVal
              ? D.join(elemVal, D.concrete(undefined, undefined, loc), ctx.typeDB)
              : D.concrete(undefined, undefined, loc);
          } else if (m === 'unshift') {
            trapRet = D.interval(0, Infinity, loc, undefined, true);
          } else {
            trapRet = tv;
          }
          retVal = retVal ? D.join(retVal, trapRet, ctx.typeDB) : trapRet;
        }
        return { state, value: retVal || D.concrete(undefined, undefined, loc) };
      }
    }
    return null;
  }

  return {
    PROXY_ARRAY_MUTATE_METHODS,
    TYPED_ARRAY_BPE,
    toIntOrZero,
    normRelIndex,
    concreteToString,
    isSymbolValue,
    nonCallableKind,
    tryConcreteDefaultSort,
    allocTypedArrayFromValues,
    readProxyProp,
    materializeProxyArray,
    handleProxyArray,
  };
}

module.exports = { createArrayHelpers };
