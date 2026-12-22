// transfer/builtins/array.js — Array, Blob, WeakRef, Error & opaque-array iteration builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');
const { getFunctionById, noteArrayLengthShrunk } = require('../primitives.js');
const { checkBudget } = require('../../pipeline/context.js');
const { refineClosureCellIfRead } = require('../../worklist/refine.js');

function createArrayBuiltins(deps) {
  const {
    ERROR_CTORS,
    hasOwn, dbType, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, extractValueFormula, formulaForValue,
    iteratedElementType, iteratedElementTypeForValue, propLookupForVariant,
    writePropCore, replaceHeapCell, writeHeapCell,
    collectWebPairEntries, raiseGeneratorThrow, coerceObjectToPrimitive,
    invokeCalleeValue, getSpreadTail, siteObjId,
    materializeCustomIterable, resolveProxyChain, markMayThrow,
    isArrayCell, inspectArrayCell, allocArrayFromValues,
    isMapCell, isSetCell, isGeneratorCell,
    collectSetElements, collectMapEntries, isCallableValue,
    resolveOwnKeyRefToken, coerceTypedArrayWriteVal, valueStaysInJsonClosure,
  } = deps;

  function toIntOrZero(n) {
    return Number.isNaN(n) ? 0 : Math.trunc(n);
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
      } else if (x.kind === D.V.OPAQUE && x.typeName &&
                 (x.typeName === 'String' || x.typeName === 'Number' || x.typeName === 'Boolean' ||
                  x.typeName === 'BigInt' || x.typeName === 'Symbol' || x.typeName === 'Array')) {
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
    const coerceElem = (raw) => {
      const ev = unwrapPromiseValue(raw);
      if (!ev || ev.kind === D.V.BOTTOM) return D.concrete(isBig ? 0n : 0, isBig ? 'bigint' : 'number', loc);
      recordElemTaint(ev);
      if (ev.kind === D.V.CONCRETE) {
        if (isBig) return ev;
        if (typeof ev.value === 'number') return ev;
        let numVal = D.concrete(Number(ev.value) || 0, 'number', loc, ev.labels);
        if (ev.assumptionIds && ev.assumptionIds.length > 0) numVal = D.withAssumptionIds(numVal, ev.assumptionIds);
        return numVal;
      }
      return coerceTypedArrayWriteVal(taSpec, ev, loc);
    };
    let elemLen = null;
    if (exact) {
      elemLen = elems.length;
      for (let i = 0; i < elems.length; i++) {
        fields[String(i)] = coerceElem(elems[i]);
      }
    } else {
      let joined = null;
      for (let i = 0; i < elems.length; i++) {
        const cv = coerceElem(elems[i]);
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
      } else if (info.exactLen !== null) {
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
    for (let ai = 0; ai < arrayTargets.length; ai++) {
      const info = inspectArrayCell(arrayTargets[ai].cell);
      if (info.joinedElems) joined = joined ? D.join(joined, info.joinedElems, ctx.typeDB) : info.joinedElems;
    }
    const getChain = resolveProxyChain(state, proxyVal, 'get');
    const dynIdx = D.opaque([], 'Number', loc);
    for (let gi = 0; gi < getChain.traps.length; gi++) {
      const tr = getChain.traps[gi];
      const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, dynIdx, proxyVal], loc);
      state = r.state;
      if (r.value && r.value.kind !== D.V.BOTTOM) {
        joined = joined ? D.join(joined, r.value, ctx.typeDB) : r.value;
      }
    }
    if (joined) items.push(joined);
    return { state, items, exact: false, revoked: false };
  }

  async function handleInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 3. Array / WeakRef / Error instance methods ---
    if (tv.kind === D.V.OBJECT && tv.objId) {
      const cell = D.overlayGet(state.heap, tv.objId);
      if (cell && cell.kind === 'Blob') {
        if (m === 'text') {
          const contentVal = D.cellMeta(cell, 'blobContent') || D.concrete('', 'string', loc);
          return { state, value: wrapPromiseValue(contentVal, loc) };
        }
        if (m === 'arrayBuffer' || m === 'bytes') {
          const contentVal = D.cellMeta(cell, 'blobContent') || D.concrete('', 'string', loc);
          let labels = (contentVal.labels && contentVal.labels.size > 0) ? contentVal.labels : D.EMPTY_LABELS;
          if (tv.labels && tv.labels.size > 0) labels = mergeLabelSets(labels, tv.labels);
          const chainIds = [];
          if (contentVal.assumptionIds) {
            for (const id of contentVal.assumptionIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
          }
          if (tv.assumptionIds) {
            for (const id of tv.assumptionIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
          }
          let byteLenVal = D.opaque([], 'Number', loc);
          if (contentVal.kind === D.V.CONCRETE && typeof contentVal.value === 'string') {
            let utf8Len = 0;
            const s = contentVal.value;
            for (let si = 0; si < s.length; si++) {
              const cp = s.codePointAt(si);
              if (cp > 0xffff) si++;
              if (cp <= 0x7f) utf8Len += 1;
              else if (cp <= 0x7ff) utf8Len += 2;
              else if (cp <= 0xffff) utf8Len += 3;
              else utf8Len += 4;
            }
            byteLenVal = D.withFormula(D.concrete(utf8Len, 'number', loc), SMT.mkConst(utf8Len));
          }
          const byteAny = (labels.size > 0 || chainIds.length > 0)
            ? D.opaque(chainIds, 'Number', loc, labels)
            : null;
          const abId = siteObjId(ctx, state, instr, m === 'bytes' ? 'bbab' : 'bab');
          const abCellObj = {
            kind: 'ArrayBuffer',
            fields: Object.freeze({ byteLength: byteLenVal }),
            typeName: 'ArrayBuffer',
            origin: loc,
          };
          if (byteAny) abCellObj.meta = Object.freeze({ any: byteAny });
          state = writeHeapCell(state, abId, Object.freeze(abCellObj));
          let abRef = D.objectRef(abId, 'ArrayBuffer', loc, labels);
          if (chainIds.length > 0) abRef = D.withAssumptionIds(abRef, chainIds);
          if (contentVal.formula) abRef = D.withFormula(abRef, contentVal.formula);
          if (m === 'arrayBuffer') {
            return { state, value: wrapPromiseValue(abRef, loc) };
          }
          const u8Id = siteObjId(ctx, state, instr, 'bbu8');
          const u8Fields = Object.create(null);
          u8Fields.BYTES_PER_ELEMENT = D.concrete(1, 'number', loc);
          u8Fields.length = byteLenVal;
          u8Fields.byteLength = byteLenVal;
          u8Fields.byteOffset = D.concrete(0, 'number', loc);
          u8Fields.buffer = abRef;
          const u8CellObj = {
            kind: 'TypedArray',
            fields: Object.freeze(u8Fields),
            typeName: 'Uint8Array',
            origin: loc,
          };
          if (byteAny) u8CellObj.meta = Object.freeze({ any: byteAny });
          state = writeHeapCell(state, u8Id, Object.freeze(u8CellObj));
          let u8Ref = D.objectRef(u8Id, 'Uint8Array', loc, labels);
          if (chainIds.length > 0) u8Ref = D.withAssumptionIds(u8Ref, chainIds);
          if (contentVal.formula) u8Ref = D.withFormula(u8Ref, contentVal.formula);
          return { state, value: wrapPromiseValue(u8Ref, loc) };
        }
        if (m === 'slice') {
          const startArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
          const endArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
          const typeArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
          let nextContent = D.cellMeta(cell, 'blobContent') || D.concrete('', 'string', loc);
          if (nextContent.kind === D.V.CONCRETE && typeof nextContent.value === 'string' &&
              (!startArg || (startArg.kind === D.V.CONCRETE && (startArg.value === undefined || typeof startArg.value === 'number'))) &&
              (!endArg || (endArg.kind === D.V.CONCRETE && (endArg.value === undefined || typeof endArg.value === 'number')))) {
            const s = startArg && typeof startArg.value === 'number' ? startArg.value : 0;
            const e = endArg && typeof endArg.value === 'number' ? endArg.value : undefined;
            let sliced = D.concrete(nextContent.value.slice(s, e), 'string', loc, nextContent.labels);
            if (nextContent.assumptionIds) sliced = D.withAssumptionIds(sliced, nextContent.assumptionIds);
            sliced = D.withSanitizedFor(sliced, TF.propagate('substring', TF.factsOfValue(nextContent)));
            nextContent = sliced;
          } else if (nextContent.formula && nextContent.formula.stringResult && (startArg || endArg)) {
            const sNum = (!startArg || (startArg.kind === D.V.CONCRETE && startArg.value === undefined))
              ? 0
              : (startArg.kind === D.V.CONCRETE && typeof startArg.value === 'number' && startArg.value >= 0
                  ? Math.trunc(startArg.value) : null);
            const eNum = (!endArg || (endArg.kind === D.V.CONCRETE && endArg.value === undefined))
              ? undefined
              : (endArg.kind === D.V.CONCRETE && typeof endArg.value === 'number' && endArg.value >= 0
                  ? Math.trunc(endArg.value) : null);
            let nextF = null;
            if (sNum !== null && eNum !== null) {
              if (eNum === undefined) {
                const lenF = SMT.mkLength(nextContent.formula);
                if (lenF && !lenF.incompatible) {
                  nextF = sNum === 0
                    ? nextContent.formula
                    : SMT.mkSubstr(nextContent.formula, SMT.mkConst(sNum), SMT.mkArith('-', lenF, SMT.mkConst(sNum)));
                }
              } else {
                nextF = SMT.mkSubstr(nextContent.formula, SMT.mkConst(sNum), SMT.mkConst(Math.max(0, eNum - sNum)));
              }
            }
            let sliced = D.opaque(nextContent.assumptionIds || [], 'String', loc, nextContent.labels);
            if (nextF && !nextF.incompatible) sliced = D.withFormula(sliced, nextF);
            sliced = D.withSanitizedFor(sliced, TF.propagate('substring', TF.factsOfValue(nextContent)));
            nextContent = sliced;
          }
          let nextType = (cell.fields && cell.fields.type) || D.concrete('', 'string', loc);
          let nextMimeKnown = D.cellMeta(cell, 'blobMimeKnown') || D.concrete(true, 'boolean', loc);
          if (typeArg && !(typeArg.kind === D.V.CONCRETE && typeArg.value === undefined)) {
            if (typeArg.kind === D.V.CONCRETE) {
              nextType = D.concrete(String(typeArg.value == null ? '' : typeArg.value).toLowerCase(), 'string', loc);
              nextMimeKnown = D.concrete(true, 'boolean', loc);
            } else {
              nextType = D.opaque([], 'String', loc);
              nextMimeKnown = D.concrete(false, 'boolean', loc);
            }
          }
          const sliceId = siteObjId(ctx, state, instr, 'bsl');
          const nf = Object.create(null);
          nf.type = nextType;
          state = writeHeapCell(state, sliceId, Object.freeze({
            kind: 'Blob',
            fields: Object.freeze(nf),
            meta: Object.freeze({
              blobContent: nextContent,
              blobMimeKnown: nextMimeKnown,
            }),
            typeName: 'Blob',
            origin: loc,
          }));
          let ref = D.objectRef(sliceId, 'Blob', loc);
          if (nextContent.labels && nextContent.labels.size > 0) ref = D.withLabels(ref, nextContent.labels);
          if (nextContent.assumptionIds && nextContent.assumptionIds.length > 0) {
            ref = D.withAssumptionIds(ref, nextContent.assumptionIds);
          }
          return { state, value: ref };
        }
      }
      const propagateToBackingBuffer = (st, viewCell, writerId, byteVal) => {
        const bufRef = viewCell && viewCell.fields && viewCell.fields.buffer;
        if (!bufRef || bufRef.kind !== D.V.OBJECT || !bufRef.objId || !byteVal) return st;
        const bc = D.overlayGet(st.heap, bufRef.objId);
        if (!bc || bc.kind !== 'ArrayBuffer') return st;
        const prevAny = D.cellMeta(bc, 'any');
        const nextAny = prevAny ? D.join(prevAny, byteVal) : byteVal;
        const wVal = D.concrete(writerId, 'string', loc);
        const prevW = D.cellMeta(bc, 'writer');
        const nextW = prevW ? D.join(prevW, wVal) : wVal;
        return replaceHeapCell(st, bufRef.objId, D.cellPatchMaps(bc, {
          meta: { any: nextAny, writer: nextW },
        }), true);
      };

      if (cell && cell.kind === 'ArrayBuffer' && (m === 'slice' || m === 'transfer' || m === 'transferToFixedLength' || m === 'resize')) {
        const curLen = (cell.fields && cell.fields.byteLength && cell.fields.byteLength.kind === D.V.CONCRETE && typeof cell.fields.byteLength.value === 'number')
          ? cell.fields.byteLength.value : null;
        if (m === 'resize') {
          const newLenArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
          const nextLen = (newLenArg && newLenArg.kind === D.V.CONCRETE && typeof newLenArg.value === 'number' && newLenArg.value >= 0)
            ? D.withFormula(D.concrete(Math.trunc(newLenArg.value), 'number', loc), SMT.mkConst(Math.trunc(newLenArg.value)))
            : D.opaque([], 'Number', loc);
          state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, {
            fields: { byteLength: nextLen },
          }), weak);
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'transfer' || m === 'transferToFixedLength') {
          const newLenArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
          let outLen;
          if (!newLenArg || (newLenArg.kind === D.V.CONCRETE && newLenArg.value === undefined)) {
            outLen = (cell.fields && cell.fields.byteLength) || D.opaque([], 'Number', loc);
          } else if (newLenArg.kind === D.V.CONCRETE && typeof newLenArg.value === 'number' && newLenArg.value >= 0) {
            outLen = D.withFormula(D.concrete(Math.trunc(newLenArg.value), 'number', loc), SMT.mkConst(Math.trunc(newLenArg.value)));
          } else {
            outLen = D.opaque([], 'Number', loc);
          }
          const abId = siteObjId(ctx, state, instr, 'abt');
          const srcAny = D.cellMeta(cell, 'any');
          const abCellObj = {
            kind: 'ArrayBuffer',
            fields: Object.freeze({ byteLength: outLen, detached: D.concrete(false, 'boolean', loc) }),
            typeName: 'ArrayBuffer',
            origin: loc,
          };
          if (srcAny) abCellObj.meta = Object.freeze({ any: srcAny });
          state = writeHeapCell(state, abId, Object.freeze(abCellObj));
          // Detach source buffer per ES2024 ArrayBufferCopyAndDetach.
          if (!weak) {
            const detachedCell = D.cellDeleteMeta(
              D.cellPatchMaps(cell, {
                fields: {
                  byteLength: D.withFormula(D.concrete(0, 'number', loc), SMT.mkConst(0)),
                  detached: D.concrete(true, 'boolean', loc),
                },
              }),
              'any', 'writer'
            );
            state = replaceHeapCell(state, tv.objId, detachedCell, false);
          } else {
            state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, {
              fields: {
                byteLength: D.join((cell.fields && cell.fields.byteLength) || D.opaque([], 'Number', loc), D.concrete(0, 'number', loc)),
                detached: D.opaque([], 'Boolean', loc),
              },
            }), true);
          }
          let outRef = D.objectRef(abId, 'ArrayBuffer', loc, tv.labels);
          if (tv.assumptionIds && tv.assumptionIds.length > 0) outRef = D.withAssumptionIds(outRef, tv.assumptionIds);
          return { state, value: outRef };
        }
        let outLen = D.opaque([], 'Number', loc);
        if (curLen !== null) {
          const b0 = effectiveArgs[0] ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(0, 'number', loc);
          const b1 = effectiveArgs[1] ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(curLen, 'number', loc);
          const b0Ok = b0 && b0.kind === D.V.CONCRETE && (b0.value === undefined || typeof b0.value === 'number');
          const b1Ok = b1 && b1.kind === D.V.CONCRETE && (b1.value === undefined || typeof b1.value === 'number');
          if (b0Ok && b1Ok) {
            const s = (b0.value === undefined) ? 0 : normRelIndex(b0.value, curLen);
            const e = (b1.value === undefined) ? curLen : normRelIndex(b1.value, curLen);
            outLen = D.concrete(Math.max(e - s, 0), 'number', loc);
          }
        }
        const abId = siteObjId(ctx, state, instr, 'abs');
        const srcAny = D.cellMeta(cell, 'any');
        const abCellObj = {
          kind: 'ArrayBuffer', fields: Object.freeze({ byteLength: outLen }), typeName: 'ArrayBuffer', origin: loc,
        };
        if (srcAny) abCellObj.meta = Object.freeze({ any: srcAny });
        state = writeHeapCell(state, abId, Object.freeze(abCellObj));
        return { state, value: D.objectRef(abId, 'ArrayBuffer', loc, tv.labels) };
      }

      if (cell && cell.kind === 'TypedArray') {
        const bpe = (cell.fields && cell.fields.BYTES_PER_ELEMENT && cell.fields.BYTES_PER_ELEMENT.kind === D.V.CONCRETE)
          ? cell.fields.BYTES_PER_ELEMENT.value : 1;
        if (m === 'set') {
          const src = unwrapPromiseValue(effectiveArgs[0]);
          const offVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(0, 'number', loc);
          const off = (offVal && offVal.kind === D.V.CONCRETE && typeof offVal.value === 'number') ? toIntOrZero(offVal.value) : null;
          const nf = Object.assign(Object.create(null), cell.fields);
          let nextAny = D.cellMeta(cell, 'any') || null;
          let writtenJoined = null;
          if (src && src.kind === D.V.OBJECT && src.objId && off !== null && off >= 0) {
            const sc = D.overlayGet(state.heap, src.objId);
            if (sc && sc.fields) {
              const sInfo = inspectArrayCell(sc);
              let srcBufAny = null;
              if (sc.kind === 'TypedArray' && sc.fields.buffer &&
                  sc.fields.buffer.kind === D.V.OBJECT && sc.fields.buffer.objId) {
                const sbc = D.overlayGet(state.heap, sc.fields.buffer.objId);
                if (sbc && sbc.kind === 'ArrayBuffer') srcBufAny = D.cellMeta(sbc, 'any') || null;
              }
              if (sInfo.exactLen !== null) {
                for (let i = 0; i < sInfo.exactLen; i++) {
                  const ev = hasOwn(sInfo.fields, String(i)) ? sInfo.fields[String(i)] : D.concrete(0, 'number', loc);
                  nf[String(off + i)] = weak && nf[String(off + i)] ? D.join(nf[String(off + i)], ev) : ev;
                  writtenJoined = writtenJoined ? D.join(writtenJoined, ev) : ev;
                }
              } else if (sInfo.joinedElems) {
                nextAny = nextAny ? D.join(nextAny, sInfo.joinedElems) : sInfo.joinedElems;
                writtenJoined = writtenJoined ? D.join(writtenJoined, sInfo.joinedElems) : sInfo.joinedElems;
              }
              if (srcBufAny) {
                nextAny = nextAny ? D.join(nextAny, srcBufAny) : srcBufAny;
                writtenJoined = writtenJoined ? D.join(writtenJoined, srcBufAny) : srcBufAny;
              }
              if (!writtenJoined && src.labels && src.labels.size > 0) {
                const ov = D.opaque(src.assumptionIds || [], 'Number', loc, src.labels);
                nextAny = nextAny ? D.join(nextAny, ov) : ov;
                writtenJoined = ov;
              }
            }
          } else if (src) {
            const reached = collectReachableHeapTaint(state, [src]);
            const ov = D.opaque(reached.chainIds, 'Number', loc, reached.labels);
            nextAny = nextAny ? D.join(nextAny, ov) : ov;
            writtenJoined = ov;
          }
          const updates = { fields: nf };
          if (nextAny) updates.meta = { any: nextAny };
          state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, updates), weak);
          if (writtenJoined) {
            state = propagateToBackingBuffer(state, cell, tv.objId, writtenJoined);
          }
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'setFromBase64' || m === 'setFromHex') {
          const src = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete('', 'string', loc);
          const reached = collectReachableHeapTaint(state, src ? [src] : []);
          const byteVal = D.opaque(reached.chainIds, 'Number', loc, reached.labels);
          const prevAny = D.cellMeta(cell, 'any');
          const nextAny = prevAny ? D.join(prevAny, byteVal) : byteVal;
          const nf = Object.assign(Object.create(null), cell.fields);
          for (const k in nf) {
            if (/^\d+$/.test(k)) nf[k] = D.join(nf[k], byteVal);
          }
          state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, {
            fields: nf,
            meta: { any: nextAny },
          }), weak);
          state = propagateToBackingBuffer(state, cell, tv.objId, byteVal);
          const resId = siteObjId(ctx, state, instr, m === 'setFromHex' ? 'sfh' : 'sfb');
          const resFields = Object.create(null);
          resFields.read = D.interval(0, Infinity, loc, undefined, true);
          resFields.written = D.interval(0, Infinity, loc, undefined, true);
          state = writeHeapCell(state, resId, Object.freeze({
            kind: 'Object',
            fields: Object.freeze(resFields),
            typeName: 'Object',
            origin: loc,
          }));
          return { state, value: D.objectRef(resId, 'Object', loc) };
        }
        if (m === 'toBase64' || m === 'toHex' || m === 'join' || m === 'toString' || m === 'toLocaleString') {
          const reached = collectReachableHeapTaint(state, [tv]);
          return { state, value: D.opaque(reached.chainIds, 'String', loc, reached.labels) };
        }
        if (m === 'at') {
          const idxArg = unwrapPromiseValue(effectiveArgs[0]);
          const curLen = (cell.fields && cell.fields.length && cell.fields.length.kind === D.V.CONCRETE && typeof cell.fields.length.value === 'number')
            ? cell.fields.length.value : null;
          let bufAny = null;
          let bufSameWriter = true;
          if (cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
            const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
            if (bc && bc.kind === 'ArrayBuffer') {
              bufAny = D.cellMeta(bc, 'any') || null;
              const bw = D.cellMeta(bc, 'writer');
              bufSameWriter = !!(bw && bw.kind === D.V.CONCRETE && bw.value === tv.objId);
            }
          }
          const idxOk = !idxArg || (idxArg.kind === D.V.CONCRETE && (idxArg.value === undefined || typeof idxArg.value === 'number'));
          if (curLen !== null && idxOk) {
            let i = (idxArg && typeof idxArg.value === 'number') ? toIntOrZero(idxArg.value) : 0;
            if (i < 0) i = curLen + i;
            if (i < 0 || i >= curLen) return { state, value: D.concrete(undefined, undefined, loc) };
            const k = String(i);
            if (hasOwn(cell.fields, k)) {
              const fv = cell.fields[k];
              if (!bufSameWriter && bufAny && bufAny.labels && bufAny.labels.size > 0) {
                return { state, value: D.join(fv, bufAny) };
              }
              return { state, value: fv };
            }
          }
          let acc = D.cellMeta(cell, 'any') || null;
          if (bufAny) acc = acc ? D.join(acc, bufAny) : bufAny;
          for (const k in cell.fields) {
            if (/^\d+$/.test(k)) acc = acc ? D.join(acc, cell.fields[k]) : cell.fields[k];
          }
          if (!acc) {
            const reached = collectReachableHeapTaint(state, [tv]);
            acc = D.opaque(reached.chainIds, 'Number', loc, reached.labels);
          }
          return { state, value: D.join(acc, D.concrete(undefined, undefined, loc)) };
        }
        if (m === 'subarray' || m === 'slice') {
          const curLen = (cell.fields && cell.fields.length && cell.fields.length.kind === D.V.CONCRETE && typeof cell.fields.length.value === 'number')
            ? cell.fields.length.value : null;
          let cellAny = D.cellMeta(cell, 'any') || null;
          if (cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
            const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
            const bAny = bc && bc.kind === 'ArrayBuffer' ? D.cellMeta(bc, 'any') : null;
            if (bAny) cellAny = cellAny ? D.join(cellAny, bAny) : bAny;
          }
          const nf = Object.create(null);
          nf.BYTES_PER_ELEMENT = D.concrete(bpe, 'number', loc);
          let outLen = null;
          let copiedJoined = cellAny;
          if (curLen !== null) {
            const b0 = effectiveArgs[0] ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(0, 'number', loc);
            const b1 = effectiveArgs[1] ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(curLen, 'number', loc);
            const b0Ok = b0 && b0.kind === D.V.CONCRETE && (b0.value === undefined || typeof b0.value === 'number');
            const b1Ok = b1 && b1.kind === D.V.CONCRETE && (b1.value === undefined || typeof b1.value === 'number');
            if (b0Ok && b1Ok) {
              const s = b0.value === undefined ? 0 : normRelIndex(b0.value, curLen);
              const e = b1.value === undefined ? curLen : normRelIndex(b1.value, curLen);
              outLen = Math.max(e - s, 0);
              for (let i = 0; i < outLen; i++) {
                const k = String(s + i);
                const ev = hasOwn(cell.fields, k) ? cell.fields[k] : (cellAny || D.concrete(0, 'number', loc));
                nf[String(i)] = ev;
                copiedJoined = copiedJoined ? D.join(copiedJoined, ev) : ev;
              }
            }
          }
          const subId = siteObjId(ctx, state, instr, 'tas');
          nf.length = outLen !== null ? D.concrete(outLen, 'number', loc) : D.opaque([], 'Number', loc);
          nf.byteLength = outLen !== null ? D.concrete(outLen * bpe, 'number', loc) : D.opaque([], 'Number', loc);
          nf.byteOffset = D.concrete(0, 'number', loc);
          if (m === 'subarray' && cell.fields.buffer) {
            nf.buffer = cell.fields.buffer;
          } else {
            const sliceAbId = siteObjId(ctx, state, instr, 'tasab');
            const sliceAbObj = {
              kind: 'ArrayBuffer',
              fields: Object.freeze({ byteLength: nf.byteLength }),
              typeName: 'ArrayBuffer',
              origin: loc,
            };
            if (copiedJoined) {
              sliceAbObj.meta = Object.freeze({
                any: copiedJoined,
                writer: D.concrete(subId, 'string', loc),
              });
            }
            state = writeHeapCell(state, sliceAbId, Object.freeze(sliceAbObj));
            nf.buffer = D.objectRef(sliceAbId, 'ArrayBuffer', loc, tv.labels);
          }
          const subObj = {
            kind: 'TypedArray', fields: Object.freeze(nf), typeName: tv.typeName || 'Uint8Array', origin: loc,
          };
          if (outLen === null && cellAny) subObj.meta = Object.freeze({ any: cellAny });
          state = writeHeapCell(state, subId, Object.freeze(subObj));
          return { state, value: D.objectRef(subId, tv.typeName || 'Uint8Array', loc, tv.labels) };
        }
        if (m === 'fill') {
          const curLen = (cell.fields && cell.fields.length && cell.fields.length.kind === D.V.CONCRETE && typeof cell.fields.length.value === 'number')
            ? cell.fields.length.value : null;
          const fillVal = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(0, 'number', loc);
          const sArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
          const eArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
          const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
          const eOk = !eArg || (eArg.kind === D.V.CONCRETE && (eArg.value === undefined || typeof eArg.value === 'number'));
          const nf = Object.assign(Object.create(null), cell.fields);
          const prevAny = D.cellMeta(cell, 'any') || null;
          let nextAny = prevAny ? D.join(prevAny, fillVal) : fillVal;
          if (!weak && curLen !== null && sOk && eOk) {
            const s = (sArg && typeof sArg.value === 'number') ? normRelIndex(sArg.value, curLen) : 0;
            const e = (eArg && typeof eArg.value === 'number') ? normRelIndex(eArg.value, curLen) : curLen;
            for (let i = s; i < e; i++) nf[String(i)] = fillVal;
            if (s === 0 && e >= curLen) nextAny = fillVal;
          } else {
            for (const k in nf) {
              if (/^\d+$/.test(k)) nf[k] = D.join(nf[k], fillVal);
            }
          }
          state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, {
            fields: nf,
            meta: { any: nextAny },
          }), weak);
          state = propagateToBackingBuffer(state, cell, tv.objId, fillVal);
          return { state, value: tv };
        }
        if (m === 'copyWithin') {
          const curLen = (cell.fields && cell.fields.length && cell.fields.length.kind === D.V.CONCRETE && typeof cell.fields.length.value === 'number')
            ? cell.fields.length.value : null;
          let cellAny = D.cellMeta(cell, 'any') || null;
          if (cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
            const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
            const bAny = bc && bc.kind === 'ArrayBuffer' ? D.cellMeta(bc, 'any') : null;
            if (bAny) cellAny = cellAny ? D.join(cellAny, bAny) : bAny;
          }
          const nf = Object.assign(Object.create(null), cell.fields);
          let copiedJoined = null;
          const tArg = unwrapPromiseValue(effectiveArgs[0]);
          const sArg = unwrapPromiseValue(effectiveArgs[1]);
          const eArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
          const tOk = tArg && tArg.kind === D.V.CONCRETE && (tArg.value === undefined || typeof tArg.value === 'number');
          const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
          const eOk = !eArg || (eArg.kind === D.V.CONCRETE && (eArg.value === undefined || typeof eArg.value === 'number'));
          if (curLen !== null && tOk && sOk && eOk) {
            const to = tArg.value === undefined ? 0 : normRelIndex(tArg.value, curLen);
            const from = (sArg && typeof sArg.value === 'number') ? normRelIndex(sArg.value, curLen) : 0;
            const fin = (eArg && typeof eArg.value === 'number') ? normRelIndex(eArg.value, curLen) : curLen;
            const count = Math.min(fin - from, curLen - to);
            const snap = [];
            for (let k = 0; k < count; k++) {
              const sk = String(from + k);
              snap.push(hasOwn(cell.fields, sk) ? cell.fields[sk] : (cellAny || D.concrete(0, 'number', loc)));
            }
            for (let k = 0; k < count; k++) {
              const tk = String(to + k);
              const sv = snap[k];
              nf[tk] = (weak && hasOwn(nf, tk)) ? D.join(nf[tk], sv) : sv;
              copiedJoined = copiedJoined ? D.join(copiedJoined, sv) : sv;
            }
          } else {
            let allJoined = cellAny;
            for (const k in cell.fields) {
              if (/^\d+$/.test(k)) allJoined = allJoined ? D.join(allJoined, cell.fields[k]) : cell.fields[k];
            }
            if (allJoined) {
              for (const k in nf) {
                if (/^\d+$/.test(k)) nf[k] = D.join(nf[k], allJoined);
              }
              cellAny = cellAny ? D.join(cellAny, allJoined) : allJoined;
              copiedJoined = allJoined;
            }
          }
          const updates = { fields: nf };
          if (cellAny) updates.meta = { any: cellAny };
          state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, updates), weak);
          if (copiedJoined) state = propagateToBackingBuffer(state, cell, tv.objId, copiedJoined);
          return { state, value: tv };
        }
        if (m === 'with' || m === 'reverse' || m === 'toReversed' || m === 'sort' || m === 'toSorted') {
          const curLen = (cell.fields && cell.fields.length && cell.fields.length.kind === D.V.CONCRETE && typeof cell.fields.length.value === 'number')
            ? cell.fields.length.value : null;
          let cellAny = D.cellMeta(cell, 'any') || null;
          if (cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
            const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
            const bAny = bc && bc.kind === 'ArrayBuffer' ? D.cellMeta(bc, 'any') : null;
            if (bAny) cellAny = cellAny ? D.join(cellAny, bAny) : bAny;
          }
          let allJoined = cellAny;
          for (const k in cell.fields) {
            if (/^\d+$/.test(k)) allJoined = allJoined ? D.join(allJoined, cell.fields[k]) : cell.fields[k];
          }
          const isInPlace = m === 'reverse' || m === 'sort';
          if (m === 'sort' || m === 'toSorted') {
            const cmp = effectiveArgs[0];
            if (cmp && cmp.kind !== D.V.BOTTOM && !(cmp.kind === D.V.CONCRETE && cmp.value === undefined)) {
              const nck = nonCallableKind(ctx, state, cmp);
              if (nck === 'definite') {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (nck === 'may') state = markMayThrow(state);
              if (allJoined && isCallableValue(ctx, cmp)) {
                const r = await invokeCalleeValue(ctx, state, instr, cmp, D.concrete(undefined, undefined, loc), [allJoined, allJoined], loc);
                state = r.state;
              }
            }
          }
          const nf = Object.create(null);
          nf.BYTES_PER_ELEMENT = D.concrete(bpe, 'number', loc);
          nf.length = cell.fields.length || D.opaque([], 'Number', loc);
          nf.byteLength = cell.fields.byteLength || D.opaque([], 'Number', loc);
          nf.byteOffset = isInPlace ? (cell.fields.byteOffset || D.concrete(0, 'number', loc)) : D.concrete(0, 'number', loc);
          let outAny = cellAny;
          if (m === 'with') {
            const idxArg = unwrapPromiseValue(effectiveArgs[0]);
            const valArg = unwrapPromiseValue(effectiveArgs[1]) || D.concrete(0, 'number', loc);
            if (curLen !== null && idxArg && idxArg.kind === D.V.CONCRETE && typeof idxArg.value === 'number') {
              const rawIdx = toIntOrZero(idxArg.value);
              const idx = rawIdx < 0 ? curLen + rawIdx : rawIdx;
              if (!Number.isFinite(idx) || idx < 0 || idx >= curLen) {
                return { state, threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
              }
              for (let i = 0; i < curLen; i++) {
                nf[String(i)] = i === idx
                  ? valArg
                  : (hasOwn(cell.fields, String(i)) ? cell.fields[String(i)] : (cellAny || D.concrete(0, 'number', loc)));
              }
            } else {
              state = markMayThrow(state);
              outAny = allJoined ? D.join(allJoined, valArg) : valArg;
            }
            allJoined = allJoined ? D.join(allJoined, valArg) : valArg;
          } else if ((m === 'reverse' || m === 'toReversed') && curLen !== null) {
            for (let i = 0; i < curLen; i++) {
              const srcKey = String(curLen - 1 - i);
              const sv = hasOwn(cell.fields, srcKey) ? cell.fields[srcKey] : (cellAny || D.concrete(0, 'number', loc));
              nf[String(i)] = (isInPlace && weak && hasOwn(cell.fields, String(i))) ? D.join(cell.fields[String(i)], sv) : sv;
            }
          } else if ((m === 'sort' || m === 'toSorted') && curLen !== null && curLen <= 256 && !cellAny &&
                     (!effectiveArgs[0] || effectiveArgs[0].kind === D.V.BOTTOM ||
                      (effectiveArgs[0].kind === D.V.CONCRETE && effectiveArgs[0].value === undefined))) {
            const concElems = [];
            let allConcNum = true;
            for (let i = 0; i < curLen; i++) {
              const ev = hasOwn(cell.fields, String(i)) ? cell.fields[String(i)] : D.concrete(0, 'number', loc);
              if (!ev || ev.kind !== D.V.CONCRETE ||
                  (typeof ev.value !== 'number' && typeof ev.value !== 'bigint')) {
                allConcNum = false;
                break;
              }
              concElems.push(ev);
            }
            if (allConcNum) {
              concElems.sort((a, b) => {
                const x = a.value;
                const y = b.value;
                if (typeof x === 'bigint' && typeof y === 'bigint') {
                  return x < y ? -1 : (x > y ? 1 : 0);
                }
                const nx = Number(x);
                const ny = Number(y);
                if (Number.isNaN(nx) && Number.isNaN(ny)) return 0;
                if (Number.isNaN(nx)) return 1;
                if (Number.isNaN(ny)) return -1;
                if (nx < ny) return -1;
                if (nx > ny) return 1;
                if (Object.is(nx, -0) && Object.is(ny, 0)) return -1;
                if (Object.is(nx, 0) && Object.is(ny, -0)) return 1;
                return 0;
              });
              for (let i = 0; i < curLen; i++) {
                nf[String(i)] = (isInPlace && weak && hasOwn(cell.fields, String(i)))
                  ? D.join(cell.fields[String(i)], concElems[i])
                  : concElems[i];
              }
            } else if (allJoined) {
              for (const k in cell.fields) {
                if (/^\d+$/.test(k)) nf[k] = allJoined;
              }
              outAny = allJoined;
            }
          } else if (allJoined) {
            for (const k in cell.fields) {
              if (/^\d+$/.test(k)) nf[k] = allJoined;
            }
            outAny = allJoined;
          }
          if (isInPlace) {
            if (cell.fields.buffer) nf.buffer = cell.fields.buffer;
            const updates = { fields: nf };
            if (outAny) updates.meta = { any: outAny };
            state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, updates), weak);
            if (allJoined) state = propagateToBackingBuffer(state, cell, tv.objId, allJoined);
            return { state, value: tv };
          }
          const newId = siteObjId(ctx, state, instr, 'tac');
          const abId = siteObjId(ctx, state, instr, 'tacab');
          const abObj = {
            kind: 'ArrayBuffer',
            fields: Object.freeze({ byteLength: nf.byteLength }),
            typeName: 'ArrayBuffer',
            origin: loc,
          };
          if (allJoined) {
            abObj.meta = Object.freeze({ any: allJoined, writer: D.concrete(newId, 'string', loc) });
          }
          state = writeHeapCell(state, abId, Object.freeze(abObj));
          nf.buffer = D.objectRef(abId, 'ArrayBuffer', loc, tv.labels);
          const newObj = {
            kind: 'TypedArray', fields: Object.freeze(nf), typeName: tv.typeName || 'Uint8Array', origin: loc,
          };
          if (outAny) newObj.meta = Object.freeze({ any: outAny });
          state = writeHeapCell(state, newId, Object.freeze(newObj));
          return { state, value: D.objectRef(newId, tv.typeName || 'Uint8Array', loc, tv.labels) };
        }
      }

      if (cell && cell.kind === 'DataView') {
        if (m === 'setInt8' || m === 'setUint8' || m === 'setInt16' || m === 'setUint16' ||
            m === 'setInt32' || m === 'setUint32' || m === 'setFloat16' || m === 'setFloat32' ||
            m === 'setFloat64' || m === 'setBigInt64' || m === 'setBigUint64') {
          const valArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(0, 'number', loc);
          const reached = collectReachableHeapTaint(state, valArg ? [valArg] : []);
          const byteVal = (valArg && valArg.kind === D.V.CONCRETE && reached.labels.size === 0)
            ? valArg
            : D.opaque(reached.chainIds, 'Number', loc, reached.labels);
          state = propagateToBackingBuffer(state, cell, tv.objId, byteVal);
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'getInt8' || m === 'getUint8' || m === 'getInt16' || m === 'getUint16' ||
            m === 'getInt32' || m === 'getUint32' || m === 'getFloat16' || m === 'getFloat32' ||
            m === 'getFloat64' || m === 'getBigInt64' || m === 'getBigUint64') {
          const isBigInt = m === 'getBigInt64' || m === 'getBigUint64';
          const reached = collectReachableHeapTaint(state, [tv]);
          return { state, value: D.opaque(reached.chainIds, isBigInt ? 'BigInt' : 'Number', loc, reached.labels) };
        }
      }

      if (cell && cell.kind === 'WeakRef' && m === 'deref') {
        return {
          state,
          value: D.cellMeta(cell, 'weakTarget') || D.concrete(undefined, undefined, loc),
        };
      }
      if (cell && tv.typeName && ERROR_CTORS.has(tv.typeName) && m === 'toString') {
        const nameVal = (cell.fields && cell.fields.name) || D.concrete(tv.typeName, 'string', loc);
        const msgVal = (cell.fields && cell.fields.message) || D.concrete('', 'string', loc);
        const nameStr = (nameVal.kind === D.V.CONCRETE && typeof nameVal.value === 'string') ? nameVal.value : tv.typeName;
        if (msgVal.kind === D.V.CONCRETE && typeof msgVal.value === 'string') {
          const txt = msgVal.value ? (nameStr + ': ' + msgVal.value) : nameStr;
          let out = D.concrete(txt, 'string', loc, msgVal.labels);
          if (msgVal.assumptionIds) out = D.withAssumptionIds(out, msgVal.assumptionIds);
          if (msgVal.sanitizedFor) out = D.withSanitizedFor(out, msgVal.sanitizedFor);
          return { state, value: out };
        }
        let out = D.opaque(msgVal.assumptionIds || [], 'String', loc, msgVal.labels);
        if (msgVal.sanitizedFor) out = D.withSanitizedFor(out, msgVal.sanitizedFor);
        const msgF = formulaForValue(ctx, msgVal, loc);
        if (msgF) {
          const cf = SMT.mkConcat(SMT.mkConst(nameStr + ': '), msgF);
          if (cf) out = D.withFormula(out, cf);
        }
        return { state, value: out };
      }
      if (cell && cell.kind === 'Proxy' &&
          (PROXY_ARRAY_READ_METHODS.has(m) || PROXY_ARRAY_MUTATE_METHODS.has(m))) {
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
        if (arrayTargets.length > 0) {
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
              return await handleInstances(ctx, snap.state, instr, snap.ref, effectiveArgs, loc, weak, m);
            }
          } else {
            const setChain = resolveProxyChain(state, tv, 'set');
            if (setChain.revoked && setChain.traps.length === 0 && setChain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (setChain.revoked) state = markMayThrow(state);
            if (m === 'push' && setChain.traps.length > 0) {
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
              } else if (arrayTargets.length === 1) {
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
            const multiWeak = weak || arrayTargets.length > 1;
            let retVal = null;
            for (let ai = 0; ai < arrayTargets.length; ai++) {
              const r = await handleInstances(ctx, state, instr, arrayTargets[ai], effectiveArgs, loc, multiWeak, m);
              if (r) {
                state = r.state;
                if (r.threw) return r;
                if (r.value) retVal = retVal ? D.join(retVal, r.value, ctx.typeDB) : r.value;
              }
            }
            if (setChain.traps.length > 0) {
              const writtenArgs = m === 'unshift' ? effectiveArgs
                : (m === 'fill' && effectiveArgs.length > 0 ? [effectiveArgs[0]]
                  : (m === 'splice' && effectiveArgs.length > 2 ? effectiveArgs.slice(2) : []));
              for (let wi = 0; wi < writtenArgs.length; wi++) {
                for (let ti = 0; ti < setChain.traps.length; ti++) {
                  const tr = setChain.traps[ti];
                  const r = await invokeCalleeValue(
                    ctx, state, instr, tr.trap, tr.handler,
                    [tr.target, D.concrete(String(wi), 'string', loc), writtenArgs[wi], tv], loc
                  );
                  state = r.state;
                }
              }
            }
            return { state, value: retVal || D.concrete(undefined, undefined, loc) };
          }
        }
      }
      const arrCell = (tv.objId === 'builtin:Array.prototype' && (!cell || (cell.kind !== 'Array' && cell.kind !== 'Proxy')))
        ? Object.freeze(Object.assign(
            cell ? Object.assign({}, cell) : { origin: null },
            {
              kind: 'Array',
              typeName: 'Array',
              fields: (cell && cell.fields && hasOwn(cell.fields, 'length'))
                ? cell.fields
                : Object.freeze(Object.assign(Object.create(null), cell && cell.fields, {
                    length: D.concrete(0, 'number', loc),
                  })),
            }
          ))
        : cell;
      if (isArrayCell(tv, arrCell)) {
        const cell = arrCell;
        if (tv.objId === 'builtin:Array.prototype' && ctx && PROXY_ARRAY_MUTATE_METHODS.has(m)) {
          ctx.tamper.builtinProtoTouched = true;
        }
        const info = inspectArrayCell(cell);
        const mutWeak = weak || !!cell.isSummary;
        switch (m) {
          case 'push': {
            const nf = Object.assign(Object.create(null), info.fields);
            let retLen;
            let nextMeta = cell.meta ? Object.assign(Object.create(null), cell.meta) : null;
            if (nextMeta) {
              delete nextMeta.splitSource;
              delete nextMeta.splitSep;
              if (Object.keys(nextMeta).length === 0) nextMeta = null;
            }
            if (info.exactLen !== null) {
              for (let i = 0; i < effectiveArgs.length; i++) {
                nf[String(info.exactLen + i)] = effectiveArgs[i];
              }
              retLen = D.concrete(info.exactLen + effectiveArgs.length, 'number', loc);
            } else {
              const fl = info.fields.length;
              const k = effectiveArgs.length;
              let oldLo = 0;
              let oldHi = Infinity;
              if (fl && fl.kind === D.V.CONCRETE && typeof fl.value === 'number' && Number.isFinite(fl.value) && fl.value >= 0) {
                oldLo = fl.value;
                oldHi = fl.value;
              } else if (fl && fl.kind === D.V.INTERVAL && Number.isFinite(fl.lo) && fl.lo >= 0) {
                oldLo = fl.lo;
                oldHi = fl.hi >= oldLo ? fl.hi : Infinity;
              }
              let acc = info.joinedElems || nf['0'] || null;
              for (let i = 0; i < k; i++) {
                acc = acc ? D.join(acc, effectiveArgs[i]) : effectiveArgs[i];
              }
              if (acc && oldLo === 0) nf['0'] = acc;
              retLen = D.interval(oldLo + k, oldHi + k, loc, undefined, true);
              if (!nextMeta) nextMeta = Object.create(null);
              if (acc) nextMeta.any = nextMeta.any ? D.join(nextMeta.any, acc) : acc;
              nextMeta.widened = D.concrete(true, 'boolean', loc);
            }
            nf.length = retLen;
            const cellBase = Object.assign({}, cell, {
              kind: 'Array',
              fields: Object.freeze(nf),
              typeName: 'Array',
              origin: cell.origin,
            });
            if (nextMeta) cellBase.meta = Object.freeze(nextMeta);
            else delete cellBase.meta;
            const newCell = Object.freeze(cellBase);
            return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: retLen };
          }
          case 'pop': {
            if (info.exactLen !== null) {
              if (info.exactLen === 0) {
                return { state, value: D.concrete(undefined, undefined, loc) };
              }
              const lastKey = String(info.exactLen - 1);
              const hasLast = hasOwn(info.fields, lastKey);
              const maLast = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(lastKey));
              const popped = hasLast
                ? (maLast ? D.join(info.fields[lastKey], D.concrete(undefined, undefined, loc)) : info.fields[lastKey])
                : D.concrete(undefined, undefined, loc);
              const nf = Object.create(null);
              for (const k in info.fields) {
                if (k !== lastKey) nf[k] = info.fields[k];
              }
              nf.length = D.concrete(info.exactLen - 1, 'number', loc);
              const cellObj = Object.assign({}, cell, {
                kind: 'Array', fields: Object.freeze(nf), typeName: 'Array', origin: cell.origin,
              });
              if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(lastKey)) {
                const nextMA = new Set(cell.maybeAbsentFields);
                nextMA.delete(lastKey);
                if (nextMA.size > 0) cellObj.maybeAbsentFields = D.freezeSet(nextMA);
                else delete cellObj.maybeAbsentFields;
              }
              let newCell = D.cellDeleteMeta(Object.freeze(cellObj), 'splitSource', 'splitSep');
              newCell = D.cellWithMeta(newCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
              noteArrayLengthShrunk(ctx);
              return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: popped };
            }
            // ECMA-262 §23.1.3.22: exact `OneOf` integer length handling on `pop()`
            // (mirrors `shift()` below) so finite length sets like `OneOf[2, 3]`
            // pop to `OneOf[1, 2]` instead of widening to `[0, Infinity]`.
            if (!mutWeak && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'opaqueSource')) {
              const lvPop = info.fields.length;
              if (lvPop && lvPop.kind === D.V.ONE_OF && Array.isArray(lvPop.values) && lvPop.values.length > 0) {
                let minLen = Infinity, maxLen = -1, allNonNegInt = true;
                for (let li = 0; li < lvPop.values.length; li++) {
                  const v = lvPop.values[li];
                  if (typeof v !== 'number' || !Number.isInteger(v) || v < 0) { allNonNegInt = false; break; }
                  if (v < minLen) minLen = v;
                  if (v > maxLen) maxLen = v;
                }
                if (allNonNegInt && maxLen >= 0) {
                  let poppedVal = minLen === 0 ? D.concrete(undefined, undefined, loc) : null;
                  const nextLenVals = [];
                  for (let li = 0; li < lvPop.values.length; li++) {
                    const v = lvPop.values[li];
                    if (v > 0) {
                      const pk = String(v - 1);
                      if (hasOwn(info.fields, pk)) {
                        const fv = info.fields[pk];
                        poppedVal = poppedVal ? D.join(poppedVal, fv, ctx.typeDB) : fv;
                        if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(pk)) {
                          poppedVal = D.join(poppedVal, D.concrete(undefined, undefined, loc), ctx.typeDB);
                        }
                      } else {
                        poppedVal = poppedVal ? D.join(poppedVal, D.concrete(undefined, undefined, loc), ctx.typeDB) : D.concrete(undefined, undefined, loc);
                      }
                    }
                    const nv = v > 0 ? v - 1 : 0;
                    if (nextLenVals.indexOf(nv) === -1) nextLenVals.push(nv);
                  }
                  const nextMin = Math.max(0, minLen - 1);
                  const nextMax = Math.max(0, maxLen - 1);
                  const nf = Object.create(null);
                  const nextMA = new Set();
                  for (const k in info.fields) {
                    if (k === 'length') continue;
                    if (/^(?:0|[1-9]\d*)$/.test(k)) {
                      const idx = Number(k);
                      if (idx < 0xffffffff) {
                        if (idx >= nextMax) continue;
                        nf[k] = info.fields[k];
                        if ((cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) || idx >= nextMin) {
                          nextMA.add(k);
                        }
                        continue;
                      }
                    }
                    nf[k] = info.fields[k];
                    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextMA.add(k);
                  }
                  nextLenVals.sort((a, b) => a - b);
                  nf.length = nextLenVals.length === 1
                    ? D.concrete(nextLenVals[0], 'number', loc, lvPop.labels)
                    : D.oneOf(nextLenVals, 'number', loc, lvPop.labels);
                  const cellObj = Object.assign({}, cell, {
                    kind: 'Array', fields: Object.freeze(nf), typeName: 'Array', origin: cell.origin,
                  });
                  if (nextMA.size > 0) cellObj.maybeAbsentFields = D.freezeSet(nextMA);
                  else delete cellObj.maybeAbsentFields;
                  let newCell = D.cellDeleteMeta(Object.freeze(cellObj), 'splitSource', 'splitSep');
                  if (maxLen > 0) {
                    newCell = D.cellWithMeta(newCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
                    noteArrayLengthShrunk(ctx);
                  }
                  return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: poppedVal || D.concrete(undefined, undefined, loc) };
                }
              }
            }
            const popped = info.joinedElems
              ? D.join(info.joinedElems, D.concrete(undefined, undefined, loc))
              : D.concrete(undefined, undefined, loc);
            const flPop = info.fields.length;
            let nextPopLo = 0;
            let nextPopHi = Infinity;
            if (flPop && flPop.kind === D.V.INTERVAL && typeof flPop.lo === 'number') {
              nextPopLo = Math.max(0, flPop.lo - 1);
              nextPopHi = (!mutWeak && typeof flPop.hi === 'number' && Number.isFinite(flPop.hi))
                ? Math.max(0, flPop.hi - 1) : flPop.hi;
            }
            const nfPop = Object.create(null);
            const nextPopMA = new Set();
            for (const k in info.fields) {
              if (k === 'length') continue;
              if (/^(?:0|[1-9]\d*)$/.test(k)) {
                const idx = Number(k);
                if (idx < 0xffffffff) {
                  if (!mutWeak && Number.isFinite(nextPopHi) && idx >= nextPopHi) continue;
                  nfPop[k] = info.fields[k];
                  if ((cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) || idx >= nextPopLo) {
                    nextPopMA.add(k);
                  }
                  continue;
                }
              }
              nfPop[k] = info.fields[k];
              if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextPopMA.add(k);
            }
            nfPop.length = (flPop && flPop.kind === D.V.INTERVAL && typeof flPop.lo === 'number')
              ? D.interval(nextPopLo, nextPopHi, loc, flPop.labels, flPop.isInt)
              : D.interval(0, Infinity, loc, undefined, true);
            const popCellObj = Object.assign({}, cell, { fields: Object.freeze(nfPop) });
            if (nextPopMA.size > 0) popCellObj.maybeAbsentFields = D.freezeSet(nextPopMA);
            else delete popCellObj.maybeAbsentFields;
            let nextPopCell = Object.freeze(popCellObj);
            if (info.joinedElems && !D.cellMeta(nextPopCell, 'any') && nextPopHi > 0) {
              nextPopCell = D.cellWithMeta(nextPopCell, 'any', info.joinedElems);
            }
            nextPopCell = D.cellDeleteMeta(nextPopCell, 'splitSource', 'splitSep');
            nextPopCell = D.cellWithMeta(nextPopCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
            noteArrayLengthShrunk(ctx);
            state = replaceHeapCell(state, tv.objId, nextPopCell, mutWeak);
            return { state, value: popped };
          }
          case 'shift': {
            if (info.exactLen !== null) {
              if (info.exactLen === 0) {
                return { state, value: D.concrete(undefined, undefined, loc) };
              }
              const has0 = hasOwn(info.fields, '0');
              const ma0 = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has('0'));
              const shifted = has0
                ? (ma0 ? D.join(info.fields['0'], D.concrete(undefined, undefined, loc)) : info.fields['0'])
                : D.concrete(undefined, undefined, loc);
              const nf = Object.create(null);
              const nextMA = new Set();
              for (const k in info.fields) {
                if (k === 'length' || k === '0') continue;
                if (/^(?:0|[1-9]\d*)$/.test(k)) {
                  const idx = Number(k);
                  if (idx < 0xffffffff) {
                    const dk = String(idx - 1);
                    nf[dk] = info.fields[k];
                    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextMA.add(dk);
                    continue;
                  }
                }
                nf[k] = info.fields[k];
                if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextMA.add(k);
              }
              nf.length = D.concrete(info.exactLen - 1, 'number', loc);
              const cellObj = Object.assign({}, cell, {
                kind: 'Array', fields: Object.freeze(nf), typeName: 'Array', origin: cell.origin,
              });
              if (nextMA.size > 0) cellObj.maybeAbsentFields = D.freezeSet(nextMA);
              else delete cellObj.maybeAbsentFields;
              let newCell = D.cellDeleteMeta(Object.freeze(cellObj), 'splitSource', 'splitSep');
              newCell = D.cellWithMeta(newCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
              noteArrayLengthShrunk(ctx);
              return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: shifted };
            }
            if (!mutWeak && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'opaqueSource')) {
              const lv = info.fields.length;
              if (lv && lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0) {
                let minLen = Infinity, maxLen = -1, allNonNegInt = true;
                for (let li = 0; li < lv.values.length; li++) {
                  const v = lv.values[li];
                  if (typeof v !== 'number' || !Number.isInteger(v) || v < 0) { allNonNegInt = false; break; }
                  if (v < minLen) minLen = v;
                  if (v > maxLen) maxLen = v;
                }
                if (allNonNegInt) {
                  const has0 = hasOwn(info.fields, '0');
                  const canBeUndef = !has0 || minLen === 0 || !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has('0'));
                  const shifted = has0
                    ? (canBeUndef ? D.join(info.fields['0'], D.concrete(undefined, undefined, loc)) : info.fields['0'])
                    : D.concrete(undefined, undefined, loc);
                  const nf = Object.create(null);
                  const nextMA = new Set();
                  for (const k in info.fields) {
                    if (k === 'length' || k === '0') continue;
                    if (/^(?:0|[1-9]\d*)$/.test(k)) {
                      const idx = Number(k);
                      if (idx < 0xffffffff) {
                        if (idx < maxLen) {
                          const dk = String(idx - 1);
                          nf[dk] = info.fields[k];
                          if ((cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) || idx >= minLen) {
                            nextMA.add(dk);
                          }
                        }
                        continue;
                      }
                    }
                    nf[k] = info.fields[k];
                    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextMA.add(k);
                  }
                  const nextLenSet = new Set();
                  for (let li = 0; li < lv.values.length; li++) {
                    nextLenSet.add(Math.max(0, lv.values[li] - 1));
                  }
                  const nextLens = Array.from(nextLenSet);
                  nf.length = nextLens.length === 1
                    ? D.concrete(nextLens[0], 'number', loc)
                    : D.oneOf(nextLens, 'number', loc);
                  const cellObj = Object.assign({}, cell, {
                    kind: 'Array', fields: Object.freeze(nf), typeName: 'Array', origin: cell.origin,
                  });
                  if (nextMA.size > 0) cellObj.maybeAbsentFields = D.freezeSet(nextMA);
                  else delete cellObj.maybeAbsentFields;
                  let newCell = D.cellDeleteMeta(Object.freeze(cellObj), 'splitSource', 'splitSep');
                  if (maxLen > 0) {
                    newCell = D.cellWithMeta(newCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
                    noteArrayLengthShrunk(ctx);
                  }
                  return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: shifted };
                }
              }
            }
            // ECMA-262 §23.1.3.25: `Array.prototype.shift` on an array of
            // unknown exact length removes index 0, shifts every index `k >= 1`
            // down to `k - 1`, and shrinks `length` by 1 (floored at 0). Any
            // surviving index `>= nextLo` may now be absent (`undefined`), and
            // when `!mutWeak` any index `>= nextHi` is provably removed.
            const shifted = info.joinedElems
              ? D.join(info.joinedElems, D.concrete(undefined, undefined, loc))
              : D.concrete(undefined, undefined, loc);
            const flShift = info.fields.length;
            let nextShiftLo = 0;
            let nextShiftHi = Infinity;
            if (flShift && flShift.kind === D.V.INTERVAL && typeof flShift.lo === 'number') {
              nextShiftLo = Math.max(0, flShift.lo - 1);
              nextShiftHi = (!mutWeak && typeof flShift.hi === 'number' && Number.isFinite(flShift.hi))
                ? Math.max(0, flShift.hi - 1) : flShift.hi;
            }
            const nfShift = Object.create(null);
            const nextShiftMA = new Set();
            for (const k in info.fields) {
              if (k === 'length') continue;
              if (/^(?:0|[1-9]\d*)$/.test(k)) {
                const idx = Number(k);
                if (idx < 0xffffffff) {
                  if (!mutWeak) {
                    if (idx === 0) continue;
                    const dstIdx = idx - 1;
                    if (Number.isFinite(nextShiftHi) && dstIdx >= nextShiftHi) continue;
                    const dk = String(dstIdx);
                    nfShift[dk] = info.fields[k];
                    if ((cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) || dstIdx >= nextShiftLo) {
                      nextShiftMA.add(dk);
                    }
                  } else {
                    const nextKey = String(idx + 1);
                    const shiftedIn = hasOwn(info.fields, nextKey) ? info.fields[nextKey] : info.joinedElems;
                    nfShift[k] = shiftedIn ? D.join(info.fields[k], shiftedIn, ctx.typeDB) : info.fields[k];
                    if ((cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) || idx >= nextShiftLo) {
                      nextShiftMA.add(k);
                    }
                  }
                  continue;
                }
              }
              nfShift[k] = info.fields[k];
              if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextShiftMA.add(k);
            }
            nfShift.length = (flShift && flShift.kind === D.V.INTERVAL && typeof flShift.lo === 'number')
              ? D.interval(nextShiftLo, nextShiftHi, loc, flShift.labels, flShift.isInt)
              : D.interval(0, Infinity, loc, undefined, true);
            const shiftCellObj = Object.assign({}, cell, { fields: Object.freeze(nfShift) });
            if (nextShiftMA.size > 0) shiftCellObj.maybeAbsentFields = D.freezeSet(nextShiftMA);
            else delete shiftCellObj.maybeAbsentFields;
            let nextShiftCell = Object.freeze(shiftCellObj);
            if (info.joinedElems && !D.cellMeta(nextShiftCell, 'any') && nextShiftHi > 0) {
              nextShiftCell = D.cellWithMeta(nextShiftCell, 'any', info.joinedElems);
            }
            nextShiftCell = D.cellDeleteMeta(nextShiftCell, 'splitSource', 'splitSep');
            nextShiftCell = D.cellWithMeta(nextShiftCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
            noteArrayLengthShrunk(ctx);
            state = replaceHeapCell(state, tv.objId, nextShiftCell, mutWeak);
            return { state, value: shifted };
          }
          case 'unshift': {
            const nf = Object.create(null);
            const kShift = effectiveArgs.length;
            let retLen;
            let nextMeta = cell.meta ? Object.assign(Object.create(null), cell.meta) : null;
            if (nextMeta) {
              delete nextMeta.splitSource;
              delete nextMeta.splitSep;
              if (Object.keys(nextMeta).length === 0) nextMeta = null;
            }
            let handledUnshift = false;
            if (info.exactLen !== null) {
              for (const k in info.fields) {
                if (k === 'length') continue;
                if (/^(?:0|[1-9]\d*)$/.test(k) && Number(k) < 0xffffffff) {
                  nf[String(Number(k) + kShift)] = info.fields[k];
                } else {
                  nf[k] = info.fields[k];
                }
              }
              for (let i = 0; i < kShift; i++) nf[String(i)] = effectiveArgs[i];
              retLen = D.concrete(info.exactLen + kShift, 'number', loc);
              handledUnshift = true;
            } else if (!D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'opaqueSource')) {
              const lv = info.fields.length;
              if (lv && lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0) {
                let maxLen = -1, allNonNegInt = true;
                for (let li = 0; li < lv.values.length; li++) {
                  const v = lv.values[li];
                  if (typeof v !== 'number' || !Number.isInteger(v) || v < 0) { allNonNegInt = false; break; }
                  if (v > maxLen) maxLen = v;
                }
                if (allNonNegInt) {
                  const nextMA = new Set();
                  for (const k in info.fields) {
                    if (k === 'length') continue;
                    if (/^(?:0|[1-9]\d*)$/.test(k)) {
                      const idx = Number(k);
                      if (idx < 0xffffffff) {
                        if (idx < maxLen) {
                          const dk = String(idx + kShift);
                          nf[dk] = info.fields[k];
                          if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextMA.add(dk);
                        }
                        continue;
                      }
                    }
                    nf[k] = info.fields[k];
                    if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextMA.add(k);
                  }
                  for (let i = 0; i < kShift; i++) nf[String(i)] = effectiveArgs[i];
                  const nextLenSet = new Set();
                  for (let li = 0; li < lv.values.length; li++) nextLenSet.add(lv.values[li] + kShift);
                  const nextLens = Array.from(nextLenSet);
                  retLen = nextLens.length === 1
                    ? D.concrete(nextLens[0], 'number', loc)
                    : D.oneOf(nextLens, 'number', loc);
                  nf.length = retLen;
                  const cellBase = Object.assign({}, cell, {
                    kind: 'Array',
                    fields: Object.freeze(nf),
                    typeName: 'Array',
                    origin: cell.origin,
                  });
                  if (nextMA.size > 0) cellBase.maybeAbsentFields = D.freezeSet(nextMA);
                  else delete cellBase.maybeAbsentFields;
                  if (nextMeta) cellBase.meta = Object.freeze(nextMeta);
                  else delete cellBase.meta;
                  const newCell = Object.freeze(cellBase);
                  return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: retLen };
                }
              }
            }
            if (!handledUnshift) {
              if (kShift === 0) {
                return {
                  state,
                  value: info.fields.length || D.interval(0, Infinity, loc, undefined, true),
                };
              }
              const flUnshift = info.fields.length;
              let oldLo = 0;
              let oldHi = Infinity;
              if (flUnshift && flUnshift.kind === D.V.INTERVAL && typeof flUnshift.lo === 'number') {
                oldLo = Math.max(0, flUnshift.lo);
                oldHi = typeof flUnshift.hi === 'number' && flUnshift.hi >= oldLo ? flUnshift.hi : Infinity;
              }
              const nextUnshiftMA = new Set();
              if (!mutWeak) {
                for (const k in info.fields) {
                  if (k === 'length' || /^(?:0|[1-9]\d*)$/.test(k)) continue;
                  nf[k] = info.fields[k];
                  if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextUnshiftMA.add(k);
                }
                for (let i = 0; i < kShift; i++) nf[String(i)] = effectiveArgs[i];
                retLen = D.interval(oldLo + kShift, oldHi + kShift, loc, undefined, true);
              } else {
                for (const k in info.fields) {
                  if (k === 'length' || /^(?:0|[1-9]\d*)$/.test(k)) continue;
                  nf[k] = info.fields[k];
                  if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextUnshiftMA.add(k);
                }
                let acc = info.joinedElems || info.fields['0'] || null;
                for (let i = 0; i < kShift; i++) {
                  acc = acc ? D.join(acc, effectiveArgs[i]) : effectiveArgs[i];
                }
                if (acc) {
                  nf['0'] = acc;
                  if (oldLo === 0) nextUnshiftMA.add('0');
                }
                retLen = D.interval(oldLo, Infinity, loc, undefined, true);
              }
              let anyAcc = info.joinedElems || null;
              for (let i = 0; i < kShift; i++) {
                anyAcc = anyAcc ? D.join(anyAcc, effectiveArgs[i]) : effectiveArgs[i];
              }
              if (!nextMeta) nextMeta = Object.create(null);
              if (anyAcc) nextMeta.any = nextMeta.any ? D.join(nextMeta.any, anyAcc) : anyAcc;
              nextMeta.widened = D.concrete(true, 'boolean', loc);
              nf.length = retLen;
              const cellBase = Object.assign({}, cell, {
                kind: 'Array',
                fields: Object.freeze(nf),
                typeName: 'Array',
                origin: cell.origin,
              });
              if (nextUnshiftMA.size > 0) cellBase.maybeAbsentFields = D.freezeSet(nextUnshiftMA);
              else delete cellBase.maybeAbsentFields;
              if (nextMeta) cellBase.meta = Object.freeze(nextMeta);
              else delete cellBase.meta;
              const newCell = Object.freeze(cellBase);
              return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: retLen };
            }
            nf.length = retLen;
            const cellBase = Object.assign({}, cell, {
              kind: 'Array',
              fields: Object.freeze(nf),
              typeName: 'Array',
              origin: cell.origin,
            });
            if (nextMeta) cellBase.meta = Object.freeze(nextMeta);
            else delete cellBase.meta;
            const newCell = Object.freeze(cellBase);
            return { state: replaceHeapCell(state, tv.objId, newCell, mutWeak), value: retLen };
          }
          case 'join':
          case 'toString': {
            let sepVal = m === 'toString'
              ? D.concrete(',', 'string', loc)
              : (effectiveArgs[0] !== undefined ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(',', 'string', loc));
            if (!sepVal || (sepVal.kind === D.V.CONCRETE && sepVal.value === undefined)) {
              sepVal = D.concrete(',', 'string', loc);
            }
            // ECMA-262 §23.1.3.15: ToString(separator) runs BEFORE checking len === 0.
            let sepTaint = collectReachableHeapTaint(state, [sepVal]);
            if (isSymbolValue(sepVal)) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (sepVal.kind === D.V.OBJECT || sepVal.kind === D.V.DISJUNCT) {
              const scr = await coerceObjectToPrimitive(ctx, state, instr, sepVal, 'string', loc);
              state = scr.state;
              if (scr.threw || D.isDefiniteThrow(state)) {
                return { state, threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
              }
              if (scr.value && isSymbolValue(scr.value)) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (scr.value && scr.value.kind !== D.V.BOTTOM) {
                sepVal = scr.value;
                const postSepTaint = collectReachableHeapTaint(state, [sepVal]);
                if (postSepTaint.labels && postSepTaint.labels.size > 0) {
                  sepTaint = {
                    labels: mergeLabelSets(sepTaint.labels, postSepTaint.labels),
                    chainIds: sepTaint.chainIds.concat(postSepTaint.chainIds),
                  };
                }
              }
            }
            const sepConcInfo = concreteToString(sepVal);
            if (sepConcInfo && sepConcInfo.threw) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (info.exactLen === 0) {
              return { state, value: D.concrete('', 'string', loc) };
            }
            // `join` stringifies each element: an object element contributes
            // what its `toString` / `Symbol.toPrimitive` returns (user code,
            // run here), for both exact-length AND widened arrays.
            let widenedCoerced = null;
            if (info.exactLen !== null) {
              let changed = false;
              const items = [];
              for (let i = 0; i < info.exactLen; i++) {
                let ev = hasOwn(info.fields, String(i)) ? info.fields[String(i)] : undefined;
                if (ev && isSymbolValue(ev)) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (ev && D.disjunctVariants(ev).some(x => x && x.kind === D.V.OBJECT && x.objId)) {
                  const cr = await coerceObjectToPrimitive(ctx, state, instr, ev, 'string', loc);
                  state = cr.state;
                  if (cr.threw || D.isDefiniteThrow(state)) {
                    return { state, threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                  }
                  if (cr.value && isSymbolValue(cr.value)) {
                    return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  }
                  if (cr.value && cr.value.kind !== D.V.BOTTOM && cr.value !== ev) {
                    ev = cr.value;
                    changed = true;
                  }
                }
                items.push(ev);
              }
              if (changed) {
                const conv = allocArrayFromValues(ctx, state, instr, 'jcv', items, info.exactLen, loc);
                return await handleInstances(ctx, conv.state, instr, conv.ref, effectiveArgs, loc, weak, m);
              }
            } else if (info.joinedElems) {
              if (isSymbolValue(info.joinedElems)) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (D.disjunctVariants(info.joinedElems).some(x => x && x.kind === D.V.OBJECT && x.objId)) {
                const cr = await coerceObjectToPrimitive(ctx, state, instr, info.joinedElems, 'string', loc);
                state = cr.state;
                if (cr.value && cr.value.kind !== D.V.BOTTOM) widenedCoerced = cr.value;
              }
            }
            // Idiomatic JS `str.split(needle).join(repl)` is mathematically identical
            // to `str.replaceAll(needle, repl)` (with literal replacement — no `$`
            // special patterns). When the array came directly from `.split(needle)`
            // and has not been mutated, fold directly to `SMT.mkReplaceAll` and
            // track HTML-metachar escaping just like `replaceAll`.
            const splitSrc = D.cellMeta(cell, 'splitSource');
            const splitSep = D.cellMeta(cell, 'splitSep');
            if (splitSrc && splitSep && splitSep.kind === D.V.CONCRETE &&
                typeof splitSep.value === 'string' && splitSep.value.length > 0 &&
                sepConcInfo && (!sepTaint.labels || sepTaint.labels.size === 0)) {
              const needle = splitSep.value;
              const replStr = sepConcInfo.str;
              const srcLabels = splitSrc.labels || D.EMPTY_LABELS;
              const srcChain = splitSrc.assumptionIds ? splitSrc.assumptionIds.slice() : [];
              let outVal = D.opaque(srcChain, 'String', loc, srcLabels);
              const srcF = formulaForValue(ctx, splitSrc, loc);
              if (srcF && srcF.expr && srcF.stringResult) {
                const repF = SMT.mkReplaceAll(srcF, SMT.mkConst(needle), SMT.mkConst(replStr));
                if (repF && !repF.incompatible) outVal = D.withFormula(outVal, repF);
              }
              if (srcLabels.size > 0) {
                outVal = D.withSanitizedFor(outVal, TF.replaceFacts(
                  TF.factsOfValue(splitSrc), needle.length === 1 ? needle : null, [replStr], true
                ));
              }
              if (needle === replStr && info.joinedElems &&
                  info.joinedElems.sanitizedFor && info.joinedElems.sanitizedFor.size > 0) {
                if (!ctx.caches.joinedSplitMeta) ctx.caches.joinedSplitMeta = new WeakMap();
                ctx.caches.joinedSplitMeta.set(outVal, Object.freeze({ sep: needle, elem: info.joinedElems }));
              }
              return { state, value: outVal };
            }
            let labels = sepTaint.labels || D.EMPTY_LABELS;
            const chainIds = sepTaint.chainIds ? sepTaint.chainIds.slice() : [];
            const taintSeeds = widenedCoerced ? info.elemVals.concat([widenedCoerced]) : info.elemVals;
            const elemTaint = collectReachableHeapTaint(state, taintSeeds);
            if (elemTaint.labels && elemTaint.labels.size > 0) {
              labels = mergeLabelSets(labels, elemTaint.labels);
            }
            for (const id of elemTaint.chainIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
            // Sanitizer facts of the joined string (src/taint-facts.js): an
            // exact array is a concatenation in program order; otherwise the
            // number of pieces (and separators) is attacker-influenced.
            let finalSan = null;
            {
              const exactJoin = info.exactLen !== null && info.numKeys.length === info.exactLen;
              const joinParts = [];
              if (exactJoin) {
                for (let ji = 0; ji < info.exactLen; ji++) {
                  joinParts.push(info.fields[String(ji)] || D.concrete('', 'string', loc));
                }
              } else {
                for (const ev of info.elemVals) if (ev) joinParts.push(ev);
                if (widenedCoerced) joinParts.push(widenedCoerced);
              }
              finalSan = TF.joinFacts(ctx.typeDB, joinParts, sepVal, exactJoin);
            }
            // Single-element `[x].join(sep)` (or 0-or-1 element `[x].filter(pred).join(sep)`)
            // never inserts `sep`; map `x == null ? "" : String(x)` pointwise over
            // `Disjunct` variants so `strPattern`, concrete strings, formulas, and
            // taint labels on each variant survive (e.g. `["q=" + dyn | "q"].join("&")`).
            const isZeroOrOneLen = info.exactLen === null && info.numKeys.length === 1 &&
              hasOwn(info.fields, '0') && info.fields.length &&
              info.fields.length.kind === D.V.ONE_OF &&
              Array.isArray(info.fields.length.values) &&
              info.fields.length.values.every(n => n === 0 || n === 1);
            if (((info.exactLen === 1 && info.numKeys.length === 1) || isZeroOrOneLen) &&
                hasOwn(info.fields, '0')) {
              const ev0 = info.fields['0'];
              const vars0 = D.disjunctVariants(ev0);
              if (vars0.length > 0 && vars0.every(v =>
                  v && ((v.kind === D.V.CONCRETE && (v.value == null || concreteToString(v) !== null)) ||
                    (v.kind === D.V.OPAQUE && v.typeName === 'String')))) {
                let acc0 = isZeroOrOneLen ? D.concrete('', 'string', loc) : null;
                for (let vi = 0; vi < vars0.length; vi++) {
                  const v = vars0[vi];
                  let sv;
                  if (v.kind === D.V.CONCRETE) {
                    const cs = v.value == null ? { str: '' } : concreteToString(v);
                    if (cs && cs.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                    sv = D.concrete(cs ? cs.str : '', 'string', loc, v.labels);
                    if (v.assumptionIds && v.assumptionIds.length > 0) sv = D.withAssumptionIds(sv, v.assumptionIds);
                    if (v.sanitizedFor && v.labels && v.labels.size > 0) sv = D.withSanitizedFor(sv, v.sanitizedFor);
                  } else {
                    sv = v;
                  }
                  acc0 = acc0 ? D.join(acc0, sv) : sv;
                }
                if (acc0) return { state, value: acc0 };
              }
            }
            // Exact concrete fold when length and every element + separator are concrete.
            if (info.exactLen !== null && sepConcInfo &&
                info.numKeys.length === info.exactLen) {
              let allConcrete = true;
              const parts = [];
              for (let i = 0; i < info.exactLen; i++) {
                const ev = info.fields[String(i)];
                if (!ev || ev.kind !== D.V.CONCRETE) { allConcrete = false; break; }
                if (ev.value == null) { parts.push(''); continue; }
                const cs = concreteToString(ev);
                if (!cs) { allConcrete = false; break; }
                if (cs.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                parts.push(cs.str);
              }
              if (allConcrete) {
                let out = D.concrete(parts.join(sepConcInfo.str), 'string', loc, labels);
                if (chainIds.length > 0) out = D.withAssumptionIds(out, chainIds);
                if (finalSan && labels.size > 0) out = D.withSanitizedFor(out, finalSan);
                return { state, value: out };
              }
            }
            // Symbolic formula concat when length is exact and separator is concrete.
            let formula = null;
            if (info.exactLen !== null && sepConcInfo &&
                info.numKeys.length === info.exactLen) {
              const sepStr = sepConcInfo.str;
              const sepF = sepStr.length > 0 ? SMT.mkConst(sepStr) : null;
              let curF = null;
              let allFormulas = true;
              for (let i = 0; i < info.exactLen; i++) {
                const ev = info.fields[String(i)];
                let ef = extractValueFormula(ev);
                if (!ef && ev && ev.kind === D.V.CONCRETE) {
                  const cs = ev.value == null ? { str: '' } : concreteToString(ev);
                  if (cs && !cs.threw) ef = SMT.mkConst(cs.str);
                }
                if (!ef || !ef.stringResult) { allFormulas = false; break; }
                if (i > 0 && sepF) curF = SMT.mkConcat(curF, sepF);
                curF = curF ? SMT.mkConcat(curF, ef) : ef;
              }
              if (allFormulas && curF) formula = curF;
            }
            if (!formula && sepConcInfo && info.exactLen === null && info.numKeys.length === 1) {
              const ev0 = info.fields[String(info.numKeys[0])];
              const ef0 = extractValueFormula(ev0);
              if (ef0 && ef0.stringResult && ev0 && ev0.labels && ev0.labels.size > 0) {
                formula = SMT.mkWitnessOnly(ef0);
              }
            }
            let out = D.opaque(chainIds, 'String', loc, labels);
            if (formula) out = D.withFormula(out, formula);
            // Preserve static prefix/suffix across exact-length `arr.join(sep)`
            // so `["q=" + dyn].join("&")` and `["https://host", dyn].join("/")`
            // retain exact query keys and origins.
            if (info.exactLen !== null && sepConcInfo &&
                info.numKeys.length === info.exactLen) {
              const sepStr = sepConcInfo.str;
              let pre = '';
              for (let i = 0; i < info.exactLen; i++) {
                const ev = info.fields[String(i)];
                const cs = (ev && ev.kind === D.V.CONCRETE)
                  ? (ev.value == null ? { str: '' } : concreteToString(ev))
                  : null;
                if (cs && !cs.threw) {
                  pre += (i > 0 ? sepStr : '') + cs.str;
                } else {
                  if (ev && ev.strPattern && ev.strPattern.prefix) {
                    pre += (i > 0 ? sepStr : '') + ev.strPattern.prefix;
                  } else if (i > 0) {
                    pre += sepStr;
                  }
                  break;
                }
              }
              let suf = '';
              for (let i = info.exactLen - 1; i >= 0; i--) {
                const ev = info.fields[String(i)];
                const cs = (ev && ev.kind === D.V.CONCRETE)
                  ? (ev.value == null ? { str: '' } : concreteToString(ev))
                  : null;
                if (cs && !cs.threw) {
                  suf = cs.str + (i < info.exactLen - 1 ? sepStr : '') + suf;
                } else {
                  if (ev && ev.strPattern && ev.strPattern.suffix) {
                    suf = ev.strPattern.suffix + (i < info.exactLen - 1 ? sepStr : '') + suf;
                  } else if (i < info.exactLen - 1) {
                    suf = sepStr + suf;
                  }
                  break;
                }
              }
              if (pre || suf) {
                out = Object.freeze(Object.assign({}, out, {
                  strPattern: Object.freeze({ prefix: pre, suffix: suf }),
                }));
              }
            }
            if (finalSan) out = D.withSanitizedFor(out, finalSan);
            return { state, value: out };
          }
          case 'concat': {
            let exact = info.exactLen !== null;
            const outElems = [];
            const readIsConcatSpreadable = async (objVal, objCell) => {
              let spreadSym = null;
              if (objCell && objCell.kind === 'Proxy') {
                const getChain = resolveProxyChain(state, objVal, 'get');
                if (getChain.revoked && getChain.traps.length === 0 && getChain.targets.length === 0) {
                  return { revoked: true, truth: null, defined: false };
                }
                if (getChain.revoked) state = markMayThrow(state);
                const symKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: 'isConcatSpreadable' }));
                for (let gi = 0; gi < getChain.traps.length; gi++) {
                  const tr = getChain.traps[gi];
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, symKey, objVal], loc);
                  state = r.state;
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    spreadSym = spreadSym ? D.join(spreadSym, r.value, ctx.typeDB) : r.value;
                  }
                }
                for (let ti = 0; ti < getChain.targets.length; ti++) {
                  const sv = propLookupForVariant(ctx, state, getChain.targets[ti], { propName: 'isConcatSpreadable', propKind: 'symbol' }, loc);
                  if (sv && sv.kind !== D.V.BOTTOM) spreadSym = spreadSym ? D.join(spreadSym, sv, ctx.typeDB) : sv;
                }
              } else {
                spreadSym = propLookupForVariant(ctx, state, objVal, { propName: 'isConcatSpreadable', propKind: 'symbol' }, loc);
              }
              if (!spreadSym || spreadSym.kind === D.V.BOTTOM ||
                  (spreadSym.kind === D.V.CONCRETE && spreadSym.value === undefined)) {
                return { revoked: false, truth: null, defined: false };
              }
              return { revoked: false, truth: D.truthiness(spreadSym), defined: true };
            };
            // Check Symbol.isConcatSpreadable on `this` (`tv`) per ECMA-262 §23.1.3.1.
            const thisSpread = await readIsConcatSpreadable(tv, cell);
            if (thisSpread.revoked) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (thisSpread.defined && thisSpread.truth === false) {
              exact = true;
              outElems.push(tv);
            } else {
              if (thisSpread.defined && thisSpread.truth === null) {
                exact = false;
                outElems.push(tv);
              }
              if (exact && info.exactLen !== null) {
                for (let i = 0; i < info.exactLen; i++) {
                  outElems.push(hasOwn(info.fields, String(i)) ? info.fields[String(i)] : undefined);
                }
              } else {
                exact = false;
                if (info.joinedElems) outElems.push(info.joinedElems);
              }
            }
            const appendConcatVariant = async (arg, isMultiVariant) => {
              if (isMultiVariant) exact = false;
              if (arg && arg.kind === D.V.OBJECT && arg.objId) {
                const ac = D.overlayGet(state.heap, arg.objId);
                const sp = await readIsConcatSpreadable(arg, ac);
                if (sp.revoked) return { revoked: true };
                if (sp.defined && sp.truth === false) {
                  outElems.push(arg);
                  return { revoked: false };
                }
                const maybeNoSpread = sp.defined && sp.truth === null;
                if (maybeNoSpread) {
                  exact = false;
                  outElems.push(arg);
                }
                if (isArrayCell(arg, ac)) {
                  const ai = inspectArrayCell(ac);
                  if (exact && ai.exactLen !== null) {
                    for (let i = 0; i < ai.exactLen; i++) {
                      outElems.push(hasOwn(ai.fields, String(i)) ? ai.fields[String(i)] : undefined);
                    }
                  } else {
                    exact = false;
                    if (ai.joinedElems) outElems.push(ai.joinedElems);
                  }
                  return { revoked: false };
                }
                if (ac && ac.kind === 'Proxy') {
                  const mat = await materializeProxyArray(ctx, state, instr, arg, loc);
                  if (mat && mat.revoked) {
                    state = mat.state;
                    return { revoked: true };
                  }
                  if (mat) {
                    state = mat.state;
                    if (!mat.exact) exact = false;
                    for (let mi = 0; mi < mat.items.length; mi++) outElems.push(mat.items[mi]);
                    return { revoked: false };
                  }
                }
                if (sp.defined && (sp.truth === true || sp.truth === null)) {
                  if (ac && ac.kind === 'Proxy') {
                    const lr = await readProxyProp(ctx, state, instr, arg, 'length', loc);
                    state = lr.state;
                    if (lr.revoked) return { revoked: true };
                    if (lr.value && lr.value.kind === D.V.CONCRETE && typeof lr.value.value === 'number' &&
                        Number.isInteger(lr.value.value) && lr.value.value >= 0) {
                      for (let i = 0; i < lr.value.value; i++) {
                        const er = await readProxyProp(ctx, state, instr, arg, String(i), loc);
                        state = er.state;
                        if (er.revoked) return { revoked: true };
                        outElems.push(er.value);
                      }
                      return { revoked: false };
                    }
                  } else if (ac && ac.fields) {
                    const lv = ac.fields.length;
                    if (lv && lv.kind === D.V.CONCRETE && typeof lv.value === 'number' &&
                        Number.isInteger(lv.value) && lv.value >= 0) {
                      for (let i = 0; i < lv.value; i++) {
                        const k = String(i);
                        outElems.push(hasOwn(ac.fields, k) ? ac.fields[k] : undefined);
                      }
                      return { revoked: false };
                    }
                    exact = false;
                    for (const k in ac.fields) {
                      if (/^\d+$/.test(k)) outElems.push(ac.fields[k]);
                    }
                    return { revoked: false };
                  }
                }
              }
              outElems.push(arg);
              return { revoked: false };
            };
            for (const rawArg of effectiveArgs) {
              const argVars = D.disjunctVariants(rawArg);
              if (argVars.length === 0) {
                outElems.push(rawArg);
                continue;
              }
              for (let vi = 0; vi < argVars.length; vi++) {
                const ar = await appendConcatVariant(argVars[vi], argVars.length > 1);
                if (ar.revoked) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
              }
            }
            if (!exact) {
              let joined = null;
              for (const v of outElems) {
                if (v === undefined) continue;
                joined = joined ? D.join(joined, v) : v;
              }
              const res = allocArrayFromValues(ctx, state, instr, 'ac', joined ? [joined] : [], null, loc);
              return { state: res.state, value: res.ref };
            }
            const res = allocArrayFromValues(ctx, state, instr, 'ac', outElems, outElems.length, loc);
            return { state: res.state, value: res.ref };
          }
          case 'slice': {
            const sArg = effectiveArgs[0];
            const eArg = effectiveArgs[1];
            const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
            const eOk = !eArg || (eArg.kind === D.V.CONCRETE && (eArg.value === undefined || typeof eArg.value === 'number'));
            if (info.exactLen !== null && sOk && eOk) {
              const len = info.exactLen;
              const s = (!sArg || sArg.value === undefined) ? 0 : normRelIndex(sArg.value, len);
              const e = (!eArg || eArg.value === undefined) ? len : normRelIndex(eArg.value, len);
              const outElems = [];
              const outMA = new Set();
              for (let i = s; i < e; i++) {
                const sk = String(i);
                // Preserve sparse array holes per ECMA-262 §23.1.3.26.
                outElems.push(hasOwn(info.fields, sk) ? info.fields[sk] : undefined);
                if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(sk)) {
                  outMA.add(String(i - s));
                }
              }
              const srcBaseM = tv.objId ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
              const sliceTag = srcBaseM ? ('as_' + srcBaseM[1]) : 'as';
              const res = allocArrayFromValues(
                ctx, state, instr, sliceTag, outElems, outElems.length, loc,
                outMA.size > 0 ? { maybeAbsentFields: outMA } : undefined
              );
              return { state: res.state, value: res.ref };
            }
            if (!D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'opaqueSource') &&
                sOk && (!eArg || (eArg.kind === D.V.CONCRETE && eArg.value === undefined))) {
              const sRaw = (!sArg || sArg.value === undefined) ? 0 : toIntOrZero(sArg.value);
              const lv = info.fields.length;
              if (sRaw >= 0 && lv && lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0) {
                let minLen = Infinity, maxLen = -1, allNonNegInt = true;
                for (let li = 0; li < lv.values.length; li++) {
                  const v = lv.values[li];
                  if (typeof v !== 'number' || !Number.isInteger(v) || v < 0) { allNonNegInt = false; break; }
                  if (v < minLen) minLen = v;
                  if (v > maxLen) maxLen = v;
                }
                if (allNonNegInt) {
                  const outElems = [];
                  const outMA = new Set();
                  for (let i = sRaw; i < maxLen; i++) {
                    const sk = String(i);
                    const di = i - sRaw;
                    if (hasOwn(info.fields, sk)) {
                      outElems.push(info.fields[sk]);
                      if ((cell.maybeAbsentFields && cell.maybeAbsentFields.has(sk)) || i >= minLen) {
                        outMA.add(String(di));
                      }
                    } else {
                      outElems.push(undefined);
                    }
                  }
                  const outLenSet = new Set();
                  for (let li = 0; li < lv.values.length; li++) {
                    outLenSet.add(Math.max(0, lv.values[li] - sRaw));
                  }
                  const outLens = Array.from(outLenSet);
                  const lengthVal = outLens.length === 1
                    ? D.concrete(outLens[0], 'number', loc)
                    : D.oneOf(outLens, 'number', loc);
                  const srcBaseMb = tv.objId ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
                  const sliceTagB = srcBaseMb ? ('as_' + srcBaseMb[1]) : 'as';
                  const res = allocArrayFromValues(
                    ctx, state, instr, sliceTagB, outElems, null, loc,
                    { lengthVal, maybeAbsentFields: outMA.size > 0 ? outMA : null }
                  );
                  return { state: res.state, value: res.ref };
                }
              }
            }
            const srcBaseM2 = tv.objId ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
            const sliceTag2 = srcBaseM2 ? ('as_' + srcBaseM2[1]) : 'as';
            let maxSliceLen = info.exactLen !== null ? info.exactLen : null;
            if (maxSliceLen === null && info.fields && info.fields.length) {
              const lv = info.fields.length;
              if (lv.kind === D.V.INTERVAL && Number.isFinite(lv.hi) && lv.hi >= 0) {
                maxSliceLen = Math.floor(lv.hi);
              } else if (lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0 &&
                  lv.values.every(v => typeof v === 'number' && Number.isInteger(v) && v >= 0)) {
                maxSliceLen = Math.max(...lv.values);
              }
            }
            if (maxSliceLen === 0) {
              const res0 = allocArrayFromValues(ctx, state, instr, sliceTag2, [], 0, loc);
              return { state: res0.state, value: res0.ref };
            }
            let sliceElem = info.joinedElems;
            if (sliceElem && sOk && sArg && typeof sArg.value === 'number' &&
                Number.isInteger(sArg.value) && sArg.value > 0 && info.fields) {
              const sRaw = sArg.value;
              const kept = [];
              for (const fk in info.fields) {
                if (fk === 'length') continue;
                const ni = Number(fk);
                if (Number.isInteger(ni) && ni >= sRaw) {
                  const fv = info.fields[fk];
                  if (fv && fv.kind !== D.V.BOTTOM) kept.push(fv);
                }
              }
              const mAny = D.cellMeta(cell, 'any');
              if (mAny && mAny.kind !== D.V.BOTTOM) kept.push(mAny);
              const mCw = D.cellMeta(cell, 'computedWrite');
              if (mCw && mCw.kind !== D.V.BOTTOM) kept.push(mCw);
              const mOs = D.cellMeta(cell, 'opaqueSource');
              if (mOs && mOs.kind !== D.V.BOTTOM) kept.push(mOs);
              if (kept.length > 0) {
                sliceElem = D.joinMany(kept, ctx.typeDB);
              }
              if (hasOwn(info.fields, String(sRaw))) {
                const startEl = info.fields[String(sRaw)];
                const startSym = startEl && startEl.formula && startEl.formula.symName;
                const startMeta = startSym && ctx && ctx.symbols && ctx.symbols.table[startSym];
                if (startMeta && startMeta.parent && ctx.symbols.table[startMeta.parent] &&
                    ctx.symbols.table[startMeta.parent].splitRoot &&
                    typeof startMeta.splitIndex === 'number' && startMeta.splitIndex > 0) {
                  if (sliceElem.kind === D.V.DISJUNCT && Array.isArray(sliceElem.variants)) {
                    const tagged = sliceElem.variants.map((vv) =>
                      vv ? Object.freeze(Object.assign({}, vv, { _keySourceSym: startSym })) : vv
                    );
                    sliceElem = Object.freeze(Object.assign({}, sliceElem, { variants: Object.freeze(tagged), _keySourceSym: startSym }));
                  } else {
                    sliceElem = Object.freeze(Object.assign({}, sliceElem, { _keySourceSym: startSym }));
                  }
                }
              }
            }
            const sliceOpts = maxSliceLen !== null
              ? { lengthVal: D.interval(0, maxSliceLen, loc, undefined, true) }
              : undefined;
            const res = allocArrayFromValues(
              ctx, state, instr, sliceTag2, sliceElem ? [sliceElem] : [], null, loc, sliceOpts
            );
            return { state: res.state, value: res.ref };
          }
          case 'at': {
            const idxArg = unwrapPromiseValue(effectiveArgs[0]);
            const idxOk = !idxArg || (idxArg.kind === D.V.CONCRETE && (idxArg.value === undefined || typeof idxArg.value === 'number'));
            if (info.exactLen !== null && idxOk) {
              let idx = (idxArg && typeof idxArg.value === 'number') ? toIntOrZero(idxArg.value) : 0;
              if (idx < 0) idx = info.exactLen + idx;
              if (idx < 0 || idx >= info.exactLen) {
                return { state, value: D.concrete(undefined, undefined, loc) };
              }
              const ev = hasOwn(info.fields, String(idx))
                ? info.fields[String(idx)]
                : D.concrete(undefined, undefined, loc);
              return { state, value: ev };
            }
            const resVal = info.joinedElems
              ? D.join(info.joinedElems, D.concrete(undefined, undefined, loc))
              : D.concrete(undefined, undefined, loc);
            return { state, value: resVal };
          }
          case 'reverse': {
            if (info.exactLen !== null && !weak) {
              const nf = Object.create(null);
              for (const k in info.fields) {
                if (!/^\d+$/.test(k)) nf[k] = info.fields[k];
              }
              for (let i = 0; i < info.exactLen; i++) {
                const rev = info.exactLen - 1 - i;
                if (hasOwn(info.fields, String(i))) nf[String(rev)] = info.fields[String(i)];
              }
              nf.length = D.concrete(info.exactLen, 'number', loc);
              const newCell = D.cellDeleteMeta(
                Object.freeze(Object.assign({}, cell, {
                  kind: 'Array', fields: Object.freeze(nf), typeName: 'Array', origin: cell.origin,
                })),
                'splitSource', 'splitSep'
              );
              state = replaceHeapCell(state, tv.objId, newCell, mutWeak);
            } else if (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep')) {
              state = replaceHeapCell(state, tv.objId, D.cellDeleteMeta(cell, 'splitSource', 'splitSep'), false);
            }
            return { state, value: tv };
          }
          case 'toReversed': {
            if (info.exactLen !== null) {
              const revElems = [];
              for (let i = info.exactLen - 1; i >= 0; i--) {
                revElems.push(hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : D.concrete(undefined, undefined, loc));
              }
              const res = allocArrayFromValues(ctx, state, instr, 'tr', revElems, revElems.length, loc);
              return { state: res.state, value: res.ref };
            }
            const res = allocArrayFromValues(
              ctx, state, instr, 'tr', info.joinedElems ? [info.joinedElems] : [], null, loc
            );
            return { state: res.state, value: res.ref };
          }
          case 'with': {
            const idxArg = unwrapPromiseValue(effectiveArgs[0]);
            const valArg = effectiveArgs[1] !== undefined
              ? effectiveArgs[1]
              : D.concrete(undefined, undefined, loc);
            if (info.exactLen !== null && idxArg && idxArg.kind === D.V.CONCRETE && typeof idxArg.value === 'number') {
              const rawIdx = toIntOrZero(idxArg.value);
              const idx = rawIdx < 0 ? info.exactLen + rawIdx : rawIdx;
              if (!Number.isFinite(idx) || idx < 0 || idx >= info.exactLen) {
                return { state, threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
              }
              const outElems = [];
              for (let i = 0; i < info.exactLen; i++) {
                if (i === idx) {
                  outElems.push(valArg);
                } else {
                  outElems.push(hasOwn(info.fields, String(i))
                    ? info.fields[String(i)]
                    : D.concrete(undefined, undefined, loc));
                }
              }
              const res = allocArrayFromValues(ctx, state, instr, 'aw', outElems, outElems.length, loc);
              return { state: res.state, value: res.ref };
            }
            state = markMayThrow(state);
            const joined = info.joinedElems ? D.join(info.joinedElems, valArg) : valArg;
            const res = allocArrayFromValues(ctx, state, instr, 'aw', [joined], null, loc);
            return { state: res.state, value: res.ref };
          }
          case 'toSorted': {
            const cmp = effectiveArgs[0];
            if (cmp && cmp.kind !== D.V.BOTTOM && !(cmp.kind === D.V.CONCRETE && cmp.value === undefined)) {
              const nck = nonCallableKind(ctx, state, cmp);
              if (nck === 'definite') {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (nck === 'may') state = markMayThrow(state);
            }
            const sorted = tryConcreteDefaultSort(info, cell, cmp, loc);
            if (sorted) {
              const vals = sorted.map(it => it.val);
              const res = allocArrayFromValues(ctx, state, instr, 'ts', vals, vals.length, loc);
              return { state: res.state, value: res.ref };
            }
            if (cmp && cmp.kind !== D.V.BOTTOM && !(cmp.kind === D.V.CONCRETE && cmp.value === undefined) && info.joinedElems) {
              const r = await invokeCalleeValue(
                ctx, state, instr, cmp, D.concrete(undefined, undefined, loc),
                [info.joinedElems, info.joinedElems], loc
              );
              state = r.state;
            }
            if (info.exactLen !== null && info.exactLen <= 1) {
              const single = info.exactLen === 1
                ? [hasOwn(info.fields, '0') ? info.fields['0'] : D.concrete(undefined, undefined, loc)]
                : [];
              const res = allocArrayFromValues(ctx, state, instr, 'ts', single, single.length, loc);
              return { state: res.state, value: res.ref };
            }
            const isSparse = info.exactLen !== null && info.numKeys.length < info.exactLen;
            const elemVal = isSparse
              ? (info.joinedElems ? D.join(info.joinedElems, D.concrete(undefined, undefined, loc)) : D.concrete(undefined, undefined, loc))
              : info.joinedElems;
            if (info.exactLen !== null && info.exactLen <= 256) {
              const filled = [];
              for (let i = 0; i < info.exactLen; i++) {
                filled.push(elemVal || D.concrete(undefined, undefined, loc));
              }
              const res = allocArrayFromValues(ctx, state, instr, 'ts', filled, info.exactLen, loc);
              return { state: res.state, value: res.ref };
            }
            const res = allocArrayFromValues(
              ctx, state, instr, 'ts', elemVal ? [elemVal] : [], null, loc
            );
            return { state: res.state, value: res.ref };
          }
          case 'toSpliced': {
            const sArg = unwrapPromiseValue(effectiveArgs[0]);
            const dArg = unwrapPromiseValue(effectiveArgs[1]);
            const items = effectiveArgs.slice(2);
            const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
            const dOk = effectiveArgs.length < 2 || (dArg && dArg.kind === D.V.CONCRETE && (dArg.value === undefined || typeof dArg.value === 'number'));
            if (info.exactLen !== null && sOk && dOk) {
              const len = info.exactLen;
              const s = (!sArg || sArg.value === undefined) ? 0 : normRelIndex(sArg.value, len);
              const del = effectiveArgs.length < 2
                ? (len - s)
                : (dArg.value === undefined ? 0 : Math.max(0, Math.min(toIntOrZero(dArg.value), len - s)));
              const cur = [];
              for (let i = 0; i < len; i++) {
                cur.push(hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc));
              }
              cur.splice(s, del, ...items);
              const res = allocArrayFromValues(ctx, state, instr, 'tsp', cur, cur.length, loc);
              return { state: res.state, value: res.ref };
            }
            let joined = info.joinedElems || null;
            for (const it of items) joined = joined ? D.join(joined, it) : it;
            const res = allocArrayFromValues(ctx, state, instr, 'tsp', joined ? [joined] : [], null, loc);
            return { state: res.state, value: res.ref };
          }
          case 'splice': {
            const sArg = unwrapPromiseValue(effectiveArgs[0]);
            const dArg = unwrapPromiseValue(effectiveArgs[1]);
            const items = effectiveArgs.slice(2);
            const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
            const dOk = effectiveArgs.length < 2 || (dArg && dArg.kind === D.V.CONCRETE && (dArg.value === undefined || typeof dArg.value === 'number'));
            if (info.exactLen !== null && sOk && dOk) {
              const len = info.exactLen;
              const s = (!sArg || sArg.value === undefined) ? 0 : normRelIndex(sArg.value, len);
              const del = effectiveArgs.length < 2
                ? (len - s)
                : (dArg.value === undefined ? 0 : Math.max(0, Math.min(toIntOrZero(dArg.value), len - s)));
              const cur = [];
              const curMA = [];
              for (let i = 0; i < len; i++) {
                const ik = String(i);
                cur.push(hasOwn(info.fields, ik) ? info.fields[ik] : undefined);
                curMA.push(!!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(ik)));
              }
              const removed = cur.splice(s, del, ...items);
              const removedMA = curMA.splice(s, del, ...items.map(() => false));
              const nf = Object.create(null);
              const nextMA = new Set();
              for (const k in info.fields) {
                if (!/^\d+$/.test(k)) {
                  nf[k] = info.fields[k];
                  if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) nextMA.add(k);
                }
              }
              for (let i = 0; i < cur.length; i++) {
                if (cur[i] !== undefined) {
                  nf[String(i)] = cur[i];
                  if (curMA[i]) nextMA.add(String(i));
                }
              }
              nf.length = D.concrete(cur.length, 'number', loc);
              const cellObj = Object.assign({}, cell, { fields: Object.freeze(nf) });
              if (nextMA.size > 0) cellObj.maybeAbsentFields = D.freezeSet(nextMA);
              else delete cellObj.maybeAbsentFields;
              let newCell = D.cellDeleteMeta(
                Object.freeze(cellObj),
                'splitSource', 'splitSep'
              );
              if (cur.length < len) {
                newCell = D.cellWithMeta(newCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
                noteArrayLengthShrunk(ctx);
              }
              state = replaceHeapCell(state, tv.objId, newCell, mutWeak);
              const remMA = new Set();
              for (let i = 0; i < removedMA.length; i++) {
                if (removedMA[i]) remMA.add(String(i));
              }
              const res = allocArrayFromValues(
                ctx, state, instr, 'sp', removed, removed.length, loc,
                remMA.size > 0 ? { maybeAbsentFields: remMA, denseBounded: true } : undefined
              );
              return { state: res.state, value: res.ref };
            }
            const nf = Object.create(null);
            const nextSpliceMA = cell.maybeAbsentFields ? new Set(cell.maybeAbsentFields) : new Set();
            for (const k in info.fields) nf[k] = info.fields[k];
            let acc = info.joinedElems || nf['0'] || null;
            for (const it of items) acc = acc ? D.join(acc, it) : it;
            if (acc) {
              nf['0'] = acc;
              nextSpliceMA.add('0');
              for (const k of info.numKeys) {
                const sk = String(k);
                nf[sk] = acc;
                nextSpliceMA.add(sk);
              }
            }
            const flSp = info.fields.length;
            let oldSpLo = null;
            let oldSpHi = null;
            if (flSp) {
              if (flSp.kind === D.V.CONCRETE && typeof flSp.value === 'number' && Number.isInteger(flSp.value) && flSp.value >= 0) {
                oldSpLo = flSp.value; oldSpHi = flSp.value;
              } else if (flSp.kind === D.V.INTERVAL && typeof flSp.lo === 'number' && typeof flSp.hi === 'number') {
                oldSpLo = Math.max(0, flSp.lo); oldSpHi = Math.max(0, flSp.hi);
              } else if (flSp.kind === D.V.ONE_OF && Array.isArray(flSp.values) && flSp.values.length > 0 &&
                         flSp.values.every(x => typeof x === 'number' && Number.isInteger(x) && x >= 0)) {
                oldSpLo = Math.min(...flSp.values); oldSpHi = Math.max(...flSp.values);
              }
            }
            const hasSpreadSp = !!getSpreadTail(effectiveArgs);
            let dMaxSp = Infinity;
            if (effectiveArgs.length >= 2 && dArg) {
              if (dArg.kind === D.V.CONCRETE && typeof dArg.value === 'number') {
                dMaxSp = Math.max(0, toIntOrZero(dArg.value));
              } else if (dArg.kind === D.V.CONCRETE && dArg.value === undefined) {
                dMaxSp = 0;
              } else if (dArg.kind === D.V.INTERVAL && typeof dArg.hi === 'number' && Number.isFinite(dArg.hi)) {
                dMaxSp = Math.max(0, Math.floor(dArg.hi));
              }
            }
            const insCount = items.length;
            const nextSpLo = (oldSpLo !== null && Number.isFinite(dMaxSp))
              ? (Math.max(0, oldSpLo - dMaxSp) + insCount) : 0;
            const nextSpHi = (oldSpHi !== null && Number.isFinite(oldSpHi) && !hasSpreadSp)
              ? (oldSpHi + insCount) : Infinity;
            nf.length = D.interval(nextSpLo, nextSpHi, loc, flSp && flSp.labels, true);
            const nextMeta = Object.assign(Object.create(null), cell.meta || null);
            delete nextMeta.splitSource;
            delete nextMeta.splitSep;
            if (acc) nextMeta.any = nextMeta.any ? D.join(nextMeta.any, acc) : acc;
            nextMeta.widened = D.concrete(true, 'boolean', loc);
            nextMeta.lengthShrunk = D.concrete(true, 'boolean', loc);
            noteArrayLengthShrunk(ctx);
            const spliceCellObj = Object.assign({}, cell, {
              fields: Object.freeze(nf),
              meta: Object.freeze(nextMeta),
            });
            if (nextSpliceMA.size > 0) spliceCellObj.maybeAbsentFields = D.freezeSet(nextSpliceMA);
            else delete spliceCellObj.maybeAbsentFields;
            const newCell = Object.freeze(spliceCellObj);
            state = replaceHeapCell(state, tv.objId, newCell, mutWeak);
            const res = allocArrayFromValues(
              ctx, state, instr, 'sp', info.joinedElems ? [info.joinedElems] : [], null, loc,
              info.joinedElems ? { maybeAbsentFields: new Set(['0']) } : undefined
            );
            return { state: res.state, value: res.ref };
          }
          case 'flat': {
            const depthArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
            let depth = 1;
            let dynamicDepth = false;
            if (depthArg && depthArg.kind !== D.V.BOTTOM) {
              if (depthArg.kind === D.V.CONCRETE) {
                if (typeof depthArg.value === 'symbol' || typeof depthArg.value === 'bigint') {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (depthArg.value === undefined) depth = 1;
                else if (typeof depthArg.value === 'number') depth = Math.max(0, toIntOrZero(depthArg.value));
                else if (depthArg.value === null || depthArg.value === false || depthArg.value === '') depth = 0;
                else if (depthArg.value === true) depth = 1;
                else {
                  const n = Number(depthArg.value);
                  depth = Math.max(0, toIntOrZero(n));
                }
              } else if (depthArg.kind === D.V.OPAQUE && (depthArg.typeName === 'Symbol' || depthArg.typeName === 'BigInt')) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              } else {
                dynamicDepth = true;
                depth = 16;
              }
            }
            let exact = info.exactLen !== null && !dynamicDepth;
            const outElems = [];
            const visited = new Set([tv.objId]);
            let flatRevoked = false;
            const flatten = async (rootVals, rootDepth) => {
              const stack = [{ vals: rootVals, idx: 0, d: rootDepth, leaveId: null }];
              while (stack.length > 0) {
                const fr = stack[stack.length - 1];
                if (fr.idx >= fr.vals.length) {
                  stack.pop();
                  if (fr.leaveId != null) visited.delete(fr.leaveId);
                  continue;
                }
                const v = fr.vals[fr.idx++];
                if (fr.d > 0 && v && v.kind === D.V.OBJECT && v.objId && !visited.has(v.objId)) {
                  const subCell = D.overlayGet(state.heap, v.objId);
                  if (isArrayCell(v, subCell)) {
                    // Under dynamic depth, flattening might stop before entering `v`.
                    if (dynamicDepth) outElems.push(v);
                    visited.add(v.objId);
                    const si = inspectArrayCell(subCell);
                    if (si.exactLen !== null) {
                      const subVals = [];
                      for (let i = 0; i < si.exactLen; i++) {
                        // ECMA-262 §23.1.3.11: flat skips empty holes in sparse arrays.
                        if (hasOwn(si.fields, String(i))) subVals.push(si.fields[String(i)]);
                      }
                      stack.push({ vals: subVals, idx: 0, d: fr.d - 1, leaveId: v.objId });
                      continue;
                    } else {
                      exact = false;
                      if (si.joinedElems) outElems.push(si.joinedElems);
                      visited.delete(v.objId);
                      continue;
                    }
                  }
                  if (subCell && subCell.kind === 'Proxy') {
                    if (dynamicDepth) outElems.push(v);
                    const mat = await materializeProxyArray(ctx, state, instr, v, loc);
                    if (mat && mat.revoked) {
                      state = mat.state;
                      flatRevoked = true;
                      return;
                    }
                    if (mat) {
                      state = mat.state;
                      visited.add(v.objId);
                      if (mat.exact) {
                        stack.push({ vals: mat.items, idx: 0, d: fr.d - 1, leaveId: v.objId });
                      } else {
                        exact = false;
                        for (let mi = 0; mi < mat.items.length; mi++) outElems.push(mat.items[mi]);
                        visited.delete(v.objId);
                      }
                      continue;
                    }
                  }
                }
                outElems.push(v);
              }
            };
            if (info.exactLen !== null) {
              const topVals = [];
              for (let i = 0; i < info.exactLen; i++) {
                // ECMA-262 §23.1.3.11: flat skips empty holes in sparse arrays.
                if (hasOwn(info.fields, String(i))) topVals.push(info.fields[String(i)]);
              }
              await flatten(topVals, depth);
            } else if (info.joinedElems) {
              await flatten([info.joinedElems], depth);
            }
            if (flatRevoked) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (!exact) {
              let joined = null;
              for (const v of outElems) joined = joined ? D.join(joined, v) : v;
              const res = allocArrayFromValues(ctx, state, instr, 'af', joined ? [joined] : [], null, loc);
              return { state: res.state, value: res.ref };
            }
            const res = allocArrayFromValues(ctx, state, instr, 'af', outElems, outElems.length, loc);
            return { state: res.state, value: res.ref };
          }
          case 'fill': {
            const fillVal = effectiveArgs[0] || D.concrete(undefined, undefined, loc);
            const nf = Object.create(null);
            for (const k in info.fields) nf[k] = info.fields[k];
            if (!weak && info.exactLen !== null) {
              const len = info.exactLen;
              const sArg = effectiveArgs[1];
              const eArg = effectiveArgs[2];
              const sOk = sArg == null || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
              const eOk = eArg == null || (eArg.kind === D.V.CONCRETE && (eArg.value === undefined || typeof eArg.value === 'number'));
              if (sOk && eOk) {
                const s = (sArg && typeof sArg.value === 'number') ? normRelIndex(sArg.value, len) : 0;
                const e = (eArg && typeof eArg.value === 'number') ? normRelIndex(eArg.value, len) : len;
                for (let i = s; i < e; i++) nf[String(i)] = fillVal;
              } else {
                for (let i = 0; i < len; i++) {
                  const prev = hasOwn(nf, String(i)) ? nf[String(i)] : D.concrete(undefined, undefined, loc);
                  nf[String(i)] = D.join(prev, fillVal);
                }
              }
            } else {
              for (const k of info.numKeys) {
                nf[String(k)] = D.join(nf[String(k)], fillVal);
              }
              if (info.numKeys.length === 0) {
                nf['0'] = nf['0'] ? D.join(nf['0'], fillVal) : fillVal;
              }
            }
            const newCell = D.cellDeleteMeta(
              Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) })),
              'splitSource', 'splitSep'
            );
            state = replaceHeapCell(state, tv.objId, newCell, mutWeak);
            return { state, value: tv };
          }
          case 'sort': {
            const cmp = effectiveArgs[0];
            if (cmp && cmp.kind !== D.V.BOTTOM && !(cmp.kind === D.V.CONCRETE && cmp.value === undefined)) {
              const nck = nonCallableKind(ctx, state, cmp);
              if (nck === 'definite') {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (nck === 'may') state = markMayThrow(state);
            }
            const sorted = tryConcreteDefaultSort(info, cell, cmp, loc);
            if (sorted) {
              const nf = Object.create(null);
              for (const k in info.fields) nf[k] = info.fields[k];
              for (let i = 0; i < sorted.length; i++) {
                if (sorted[i].hole) delete nf[String(i)];
                else nf[String(i)] = sorted[i].val;
              }
              const newCell = D.cellDeleteMeta(
                Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) })),
                'splitSource', 'splitSep'
              );
              state = replaceHeapCell(state, tv.objId, newCell, mutWeak);
              return { state, value: tv };
            }
            if (cmp && cmp.kind !== D.V.BOTTOM && !(cmp.kind === D.V.CONCRETE && cmp.value === undefined) && info.joinedElems) {
              const r = await invokeCalleeValue(
                ctx, state, instr, cmp, D.concrete(undefined, undefined, loc),
                [info.joinedElems, info.joinedElems], loc
              );
              state = r.state;
            }
            // Re-read the heap cell after invoking comparator so any mutations
            // performed inside `cmp` are preserved rather than overwritten.
            const afterCell = D.overlayGet(state.heap, tv.objId) || cell;
            const afterInfo = inspectArrayCell(afterCell);
            const joined = afterInfo.joinedElems && info.joinedElems
              ? D.join(afterInfo.joinedElems, info.joinedElems)
              : (afterInfo.joinedElems || info.joinedElems);
            if (joined) {
              const nf = Object.create(null);
              let nextAbsent = afterCell.maybeAbsentFields ? new Set(afterCell.maybeAbsentFields) : null;
              const isSparse = afterInfo.exactLen !== null && afterInfo.numKeys.length < afterInfo.exactLen;
              const nextMeta = Object.assign(Object.create(null), afterCell.meta || null);
              delete nextMeta.splitSource;
              delete nextMeta.splitSep;
              if (afterInfo.exactLen !== null && afterInfo.exactLen <= 256) {
                for (const k in afterInfo.fields) nf[k] = afterInfo.fields[k];
                for (let i = 0; i < afterInfo.exactLen; i++) {
                  nf[String(i)] = joined;
                  if (isSparse) {
                    if (!nextAbsent) nextAbsent = new Set();
                    nextAbsent.add(String(i));
                  }
                }
              } else {
                // Keep non-numeric own properties (including `length`) and summarize
                // all array indices in `meta.any` (matching `toSorted`), avoiding
                // thousands of identical duplicate slot copies on large arrays.
                for (const k in afterInfo.fields) {
                  if (!/^(?:0|[1-9]\d*)$/.test(k)) nf[k] = afterInfo.fields[k];
                }
                if (nextAbsent) {
                  for (const ak of Array.from(nextAbsent)) {
                    if (/^(?:0|[1-9]\d*)$/.test(ak)) nextAbsent.delete(ak);
                  }
                }
                const elemVal = isSparse
                  ? D.join(joined, D.concrete(undefined, undefined, loc))
                  : joined;
                nf['0'] = elemVal;
                nextMeta.any = elemVal;
              }
              const baseObj = Object.assign({}, afterCell, { fields: Object.freeze(nf) });
              if (Object.keys(nextMeta).length > 0) baseObj.meta = Object.freeze(nextMeta);
              else delete baseObj.meta;
              if (nextAbsent && nextAbsent.size > 0) baseObj.maybeAbsentFields = D.freezeSet(nextAbsent);
              else delete baseObj.maybeAbsentFields;
              state = replaceHeapCell(state, tv.objId, Object.freeze(baseObj), mutWeak);
            }
            return { state, value: tv };
          }
          case 'copyWithin': {
            const nf = Object.create(null);
            for (const k in info.fields) nf[k] = info.fields[k];
            let nextAbsent = cell.maybeAbsentFields ? new Set(cell.maybeAbsentFields) : null;
            const tArg = effectiveArgs[0];
            const sArg = effectiveArgs[1];
            const eArg = effectiveArgs[2];
            if (info.exactLen !== null &&
                tArg && tArg.kind === D.V.CONCRETE && (typeof tArg.value === 'number' || tArg.value === undefined) &&
                (!sArg || (sArg.kind === D.V.CONCRETE && (typeof sArg.value === 'number' || sArg.value === undefined))) &&
                (!eArg || (eArg.kind === D.V.CONCRETE && (typeof eArg.value === 'number' || eArg.value === undefined)))) {
              const len = info.exactLen;
              const to = tArg.value === undefined ? 0 : normRelIndex(tArg.value, len);
              const from = (sArg && typeof sArg.value === 'number') ? normRelIndex(sArg.value, len) : 0;
              const fin = (eArg && typeof eArg.value === 'number') ? normRelIndex(eArg.value, len) : len;
              const count = Math.min(fin - from, len - to);
              const snap = [];
              for (let i = 0; i < count; i++) {
                const sk = String(from + i);
                snap.push({ present: hasOwn(info.fields, sk), val: info.fields[sk] });
              }
              for (let i = 0; i < count; i++) {
                const dstKey = String(to + i);
                if (!snap[i].present) {
                  // ECMA-262 §23.1.3.4: copying a sparse hole deletes the destination index.
                  if (!mutWeak) {
                    delete nf[dstKey];
                    if (nextAbsent) nextAbsent.delete(dstKey);
                  } else if (hasOwn(nf, dstKey)) {
                    if (!nextAbsent) nextAbsent = new Set();
                    nextAbsent.add(dstKey);
                  }
                } else {
                  nf[dstKey] = mutWeak && hasOwn(nf, dstKey) ? D.join(nf[dstKey], snap[i].val) : snap[i].val;
                }
              }
            } else if (info.joinedElems) {
              for (const k of info.numKeys) {
                nf[String(k)] = D.join(nf[String(k)], info.joinedElems);
              }
            }
            const baseObj = Object.assign({}, cell, { fields: Object.freeze(nf) });
            if (nextAbsent && nextAbsent.size > 0) baseObj.maybeAbsentFields = D.freezeSet(nextAbsent);
            else delete baseObj.maybeAbsentFields;
            const newCell = D.cellDeleteMeta(Object.freeze(baseObj), 'splitSource', 'splitSep');
            state = replaceHeapCell(state, tv.objId, newCell, mutWeak);
            return { state, value: tv };
          }
          case 'forEach':
          case 'map':
          case 'flatMap':
          case 'filter':
          case 'find':
          case 'findLast':
          case 'findIndex':
          case 'findLastIndex':
          case 'some':
          case 'every': {
            const cb = effectiveArgs[0];
            const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
            if (!cb || cb.kind === D.V.BOTTOM) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            const cbNck = nonCallableKind(ctx, state, cb);
            if (cbNck === 'definite') {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (cbNck === 'may') state = markMayThrow(state);
            const isFind = m === 'find' || m === 'findLast' || m === 'findIndex' || m === 'findLastIndex';
            const isReverseFind = m === 'findLast' || m === 'findLastIndex';
            const flattenOneLevel = async (rv, outList) => {
              const rvVars = D.disjunctVariants(rv);
              let allFlatExact = rvVars.length <= 1;
              for (let vi = 0; vi < rvVars.length; vi++) {
                const sub = rvVars[vi];
                if (sub && sub.kind === D.V.OBJECT && sub.objId) {
                  const subCell = D.overlayGet(state.heap, sub.objId);
                  if (subCell && isArrayCell(sub, subCell)) {
                    const subInfo = inspectArrayCell(subCell);
                    if (subInfo.exactLen !== null) {
                      for (let si = 0; si < subInfo.exactLen; si++) {
                        if (hasOwn(subInfo.fields, String(si))) outList.push(subInfo.fields[String(si)]);
                      }
                    } else {
                      allFlatExact = false;
                      if (subInfo.joinedElems) outList.push(subInfo.joinedElems);
                    }
                    continue;
                  }
                  if (subCell && subCell.kind === 'Proxy') {
                    const mat = await materializeProxyArray(ctx, state, instr, sub, loc);
                    if (mat && mat.revoked) {
                      state = mat.state;
                      return { revoked: true, exact: false };
                    }
                    if (mat) {
                      state = mat.state;
                      if (!mat.exact) allFlatExact = false;
                      for (let mi = 0; mi < mat.items.length; mi++) outList.push(mat.items[mi]);
                      continue;
                    }
                  }
                }
                outList.push(sub);
              }
              return { revoked: false, exact: allFlatExact };
            };
            if (info.exactLen !== null) {
              const mapped = [];
              const flatMapped = [];
              let flatExact = true;
              const filtered = [];
              let filterExact = true;
              let foundVal = null;
              let foundDefinite = false;
              let boolAllTrue = true;
              let boolAnyTrue = false;
              let boolUnknown = false;
              let mayHaveExited = false;
              const step = isReverseFind ? -1 : 1;
              const iStart = isReverseFind ? info.exactLen - 1 : 0;
              const iEnd = isReverseFind ? -1 : info.exactLen;
              for (let i = iStart; i !== iEnd; i += step) {
                // ECMA-262: find/findLast/findIndex/findLastIndex visit sparse holes as undefined;
                // forEach/map/flatMap/filter/some/every skip sparse holes.
                if (!isFind && !hasOwn(info.fields, String(i))) continue;
                const elem = hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : D.concrete(undefined, undefined, loc);
                const preIterState = state;
                const prevKey = ctx._activeForInKey;
                if (elem && elem.kind === D.V.CONCRETE && typeof elem.value === 'string') {
                  ctx._activeForInKey = elem.value;
                }
                const elemAliasOpts = (tv && tv.kind === D.V.OBJECT && tv.objId &&
                    (!isFind || hasOwn(info.fields, String(i))))
                  ? { arrElemAlias: { arrVal: tv, elemArgIdx: 0, idxArgIdx: 1, arrArgIdx: 2 } }
                  : null;
                const r = await invokeCalleeValue(
                  ctx, state, instr, cb, cbThis,
                  [elem, D.concrete(i, 'number', loc), tv], loc, elemAliasOpts
                );
                ctx._activeForInKey = prevKey;
                state = mayHaveExited ? D.joinStates(preIterState, r.state, ctx.typeDB) : r.state;
                if (m === 'map') {
                  mapped[i] = r.value;
                } else if (m === 'flatMap') {
                  const fl = await flattenOneLevel(r.value, flatMapped);
                  if (fl.revoked) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  if (!fl.exact) flatExact = false;
                } else if (m === 'filter') {
                  const t = D.truthiness(r.value);
                  if (t === true) filtered.push(elem);
                  else if (t === null) {
                    filterExact = false;
                    let keptElem = elem;
                    if (Array.isArray(r.splitOutputs) && r.splitOutputs.length > 0) {
                      let acc = null;
                      let allHaveParam0 = true;
                      for (let si = 0; si < r.splitOutputs.length; si++) {
                        const sp = r.splitOutputs[si];
                        if (!sp || !sp.value || sp.value.kind === D.V.BOTTOM ||
                            (sp.state && D.isDefiniteThrow(sp.state)) ||
                            D.truthiness(sp.value) === false) continue;
                        if (!sp.param0) { allHaveParam0 = false; break; }
                        acc = acc ? D.join(acc, sp.param0, ctx.typeDB) : sp.param0;
                      }
                      if (allHaveParam0 && acc && acc.kind !== D.V.BOTTOM) keptElem = acc;
                    }
                    filtered.push(keptElem);
                  }
                } else if (isFind) {
                  let candidate = (m === 'findIndex' || m === 'findLastIndex')
                    ? D.concrete(i, 'number', loc)
                    : elem;
                  const t = D.truthiness(r.value);
                  if (t === true) {
                    foundVal = foundVal ? D.join(foundVal, candidate) : candidate;
                    foundDefinite = true;
                    break;
                  } else if (t === null) {
                    if (m !== 'findIndex' && m !== 'findLastIndex' &&
                        Array.isArray(r.splitOutputs) && r.splitOutputs.length > 0) {
                      let acc = null;
                      let allHaveParam0 = true;
                      for (let si = 0; si < r.splitOutputs.length; si++) {
                        const sp = r.splitOutputs[si];
                        if (!sp || !sp.value || sp.value.kind === D.V.BOTTOM ||
                            (sp.state && D.isDefiniteThrow(sp.state)) ||
                            D.truthiness(sp.value) === false) continue;
                        if (!sp.param0) { allHaveParam0 = false; break; }
                        acc = acc ? D.join(acc, sp.param0, ctx.typeDB) : sp.param0;
                      }
                      if (allHaveParam0 && acc && acc.kind !== D.V.BOTTOM) candidate = acc;
                    }
                    foundVal = foundVal ? D.join(foundVal, candidate) : candidate;
                    mayHaveExited = true;
                  }
                } else if (m === 'some') {
                  const t = D.truthiness(r.value);
                  if (t === true) { boolAnyTrue = true; break; }
                  else if (t === null) { boolUnknown = true; mayHaveExited = true; }
                } else if (m === 'every') {
                  const t = D.truthiness(r.value);
                  if (t === false) { boolAllTrue = false; break; }
                  else if (t === null) { boolUnknown = true; mayHaveExited = true; }
                }
              }
              if (m === 'forEach') return { state, value: D.concrete(undefined, undefined, loc) };
              if (m === 'map') {
                const res = allocArrayFromValues(ctx, state, instr, 'am', mapped, info.exactLen, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'flatMap') {
                if (flatExact) {
                  const res = allocArrayFromValues(ctx, state, instr, 'afm', flatMapped, flatMapped.length, loc);
                  return { state: res.state, value: res.ref };
                }
                let joined = null;
                for (const v of flatMapped) joined = joined ? D.join(joined, v) : v;
                const res = allocArrayFromValues(ctx, state, instr, 'afm', joined ? [joined] : [], null, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'filter') {
                if (filterExact) {
                  const res = allocArrayFromValues(ctx, state, instr, 'afl', filtered, filtered.length, loc);
                  return { state: res.state, value: res.ref };
                }
                if (filtered.length === 1) {
                  const res = allocArrayFromValues(ctx, state, instr, 'afl', [filtered[0]], null, loc);
                  const ac = D.overlayGet(res.state.heap, res.ref.objId);
                  if (ac && ac.fields) {
                    const nf = Object.assign(Object.create(null), ac.fields);
                    nf.length = D.oneOf([0, 1], 'number', loc);
                    const nextState = replaceHeapCell(res.state, res.ref.objId, Object.freeze(Object.assign({}, ac, {
                      fields: Object.freeze(nf),
                    })), false);
                    return { state: nextState, value: res.ref };
                  }
                  return { state: res.state, value: res.ref };
                }
                let joined = null;
                for (const v of filtered) joined = joined ? D.join(joined, v) : v;
                const res = allocArrayFromValues(ctx, state, instr, 'afl', joined ? [joined] : [], null, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'find' || m === 'findLast') {
                const out = foundDefinite
                  ? foundVal
                  : (foundVal ? D.join(foundVal, D.concrete(undefined, undefined, loc)) : D.concrete(undefined, undefined, loc));
                return { state, value: out };
              }
              if (m === 'findIndex' || m === 'findLastIndex') {
                const out = foundDefinite
                  ? foundVal
                  : (foundVal ? D.join(foundVal, D.concrete(-1, 'number', loc)) : D.concrete(-1, 'number', loc));
                return { state, value: out };
              }
              if (m === 'some') {
                if (boolAnyTrue) return { state, value: D.concrete(true, 'boolean', loc) };
                if (!boolUnknown) return { state, value: D.concrete(false, 'boolean', loc) };
                return { state, value: D.opaque([], 'Boolean', loc) };
              }
              if (m === 'every') {
                if (!boolAllTrue) return { state, value: D.concrete(false, 'boolean', loc) };
                if (!boolUnknown) return { state, value: D.concrete(true, 'boolean', loc) };
                return { state, value: D.opaque([], 'Boolean', loc) };
              }
            }
            // Imprecise-length array: array may have 0, 1, or many elements —
            // run fixpoint loop starting from pre-call state so 0-element state
            // is preserved and multi-iteration state mutations converge soundly.
            if (info.joinedElems) {
              const idxVal = D.interval(0, Infinity, loc, undefined, true);
              const preIterCell = ((m === 'filter' || m === 'some' || m === 'every') && tv && tv.objId)
                ? D.overlayGet(state.heap, tv.objId) : null;
              let curState = state;
              let rvAcc = null;
              let iter = 0;
              let filterKeptAcc = null;
              let filterCanNarrow = (m === 'filter' || m === 'find' || m === 'findLast');
              let predElemAcc = null;
              let predCanNarrow = (m === 'some' || m === 'every') && !!(preIterCell && !preIterCell.isSummary);
              const wantPredTruth = m === 'every';
              const elemAliasOpts = (tv && tv.kind === D.V.OBJECT && tv.objId)
                ? { arrElemAlias: { arrVal: tv, elemArgIdx: 0, idxArgIdx: 1, arrArgIdx: 2 } }
                : null;
              const prevInLoopArr = ctx._inLoopBlock;
              ctx._inLoopBlock = true;
              try {
                while (true) {
                  if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
                    if (!rvAcc) rvAcc = D.top(loc);
                    break;
                  }
                  const r = await invokeCalleeValue(
                    ctx, curState, instr, cb, cbThis,
                    [info.joinedElems, idxVal, tv], loc, elemAliasOpts
                  );
                  if (filterCanNarrow) {
                    if (Array.isArray(r.splitOutputs) && r.splitOutputs.length > 0) {
                      for (let si = 0; si < r.splitOutputs.length; si++) {
                        const sp = r.splitOutputs[si];
                        if (!sp || !sp.value || sp.value.kind === D.V.BOTTOM ||
                            (sp.state && D.isDefiniteThrow(sp.state)) ||
                            D.truthiness(sp.value) === false) continue;
                        if (!sp.param0) { filterCanNarrow = false; break; }
                        filterKeptAcc = filterKeptAcc
                          ? D.join(filterKeptAcc, sp.param0, ctx.typeDB)
                          : sp.param0;
                      }
                    } else if (D.truthiness(r.value) !== false) {
                      filterCanNarrow = false;
                    }
                  }
                  if (predCanNarrow) {
                    if (Array.isArray(r.splitOutputs) && r.splitOutputs.length > 0) {
                      for (let si = 0; si < r.splitOutputs.length; si++) {
                        const sp = r.splitOutputs[si];
                        if (!sp || !sp.value || sp.value.kind === D.V.BOTTOM ||
                            (sp.state && D.isDefiniteThrow(sp.state)) ||
                            D.truthiness(sp.value) !== wantPredTruth) continue;
                        if (!sp.param0) { predCanNarrow = false; break; }
                        predElemAcc = predElemAcc
                          ? D.join(predElemAcc, sp.param0, ctx.typeDB)
                          : sp.param0;
                      }
                    } else if (D.truthiness(r.value) !== !wantPredTruth) {
                      predCanNarrow = false;
                    }
                  }
                  const nextRv = rvAcc
                    ? (iter === 0 ? D.join(rvAcc, r.value, ctx.typeDB) : D.widen(rvAcc, r.value, ctx.typeDB))
                    : r.value;
                  const nextState = iter === 0
                    ? D.joinStates(curState, r.state, ctx.typeDB)
                    : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
                  const rvConv = iter === 0 || m === 'forEach' || (rvAcc !== null && D.leq(nextRv, rvAcc, ctx.typeDB));
                  const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
                  rvAcc = nextRv;
                  curState = nextState;
                  if (rvConv && stConv) break;
                  iter++;
                }
              } finally {
                ctx._inLoopBlock = prevInLoopArr;
              }
              state = curState;
              if (m === 'forEach') return { state, value: D.concrete(undefined, undefined, loc) };
              if (m === 'map') {
                const res = allocArrayFromValues(ctx, state, instr, 'am', [rvAcc], null, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'flatMap') {
                const flatOut = [];
                const fl = await flattenOneLevel(rvAcc, flatOut);
                if (fl.revoked) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                let j = null;
                for (let fi = 0; fi < flatOut.length; fi++) j = j ? D.join(j, flatOut[fi], ctx.typeDB) : flatOut[fi];
                const res = allocArrayFromValues(ctx, state, instr, 'afm', j ? [j] : [], null, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'filter') {
                const keptElem = (filterCanNarrow && filterKeptAcc) ? filterKeptAcc : info.joinedElems;
                const res = allocArrayFromValues(ctx, state, instr, 'afl', [keptElem], null, loc);
                if (filterCanNarrow && filterKeptAcc && filterKeptAcc !== info.joinedElems &&
                    preIterCell && !preIterCell.isSummary &&
                    tv && tv.objId && D.overlayGet(res.state.heap, tv.objId) === preIterCell) {
                  const resCell = D.overlayGet(res.state.heap, res.ref.objId);
                  if (resCell) {
                    if (!ctx.caches.filterMeta) ctx.caches.filterMeta = new WeakMap();
                    ctx.caches.filterMeta.set(resCell, Object.freeze({
                      srcId: tv.objId,
                      srcCell: preIterCell,
                      keptElem,
                    }));
                  }
                }
                return { state: res.state, value: res.ref };
              }
              if (m === 'find' || m === 'findLast') {
                const foundElem = (filterCanNarrow && filterKeptAcc) ? filterKeptAcc : info.joinedElems;
                return { state, value: D.join(foundElem, D.concrete(undefined, undefined, loc)) };
              }
              if (m === 'findIndex' || m === 'findLastIndex') {
                return { state, value: D.interval(-1, Infinity, loc, undefined, true) };
              }
              // ECMA-262 §23.1.3.27 (`some`) & §23.1.3.5 (`every`): when `!arr.some(cb)`
              // or `arr.every(cb)` holds and the callback did not mutate `arr`, every
              // element of `arr` satisfies the callback's falsy/truthy predicate
              // refinement (`predElemAcc.sanitizedFor`).
              if ((m === 'some' || m === 'every') && predCanNarrow && predElemAcc &&
                  tv && tv.objId && D.overlayGet(state.heap, tv.objId) === preIterCell) {
                const pVars = D.disjunctVariants(predElemAcc);
                let commonSan = null;
                for (let vi = 0; vi < pVars.length; vi++) {
                  const pv = pVars[vi];
                  if (!pv || !pv.labels || pv.labels.size === 0) continue;
                  if (!pv.sanitizedFor || pv.sanitizedFor.size === 0) { commonSan = null; break; }
                  if (commonSan === null) commonSan = new Set(pv.sanitizedFor);
                  else {
                    for (const f of commonSan) if (!pv.sanitizedFor.has(f)) commonSan.delete(f);
                  }
                }
                if (commonSan && commonSan.size > 0) {
                  const addSan = (v) => {
                    if (!v || v.kind === D.V.BOTTOM || !v.labels || v.labels.size === 0) return v;
                    const merged = v.sanitizedFor ? D.freezeSet([...v.sanitizedFor, ...commonSan]) : D.freezeSet(commonSan);
                    return D.withSanitizedFor(v, merged);
                  };
                  let changedFields = null;
                  if (preIterCell.fields) {
                    for (const fk in preIterCell.fields) {
                      if (fk === 'length') continue;
                      const fv = preIterCell.fields[fk];
                      const nf = addSan(fv);
                      if (nf !== fv) {
                        if (!changedFields) changedFields = Object.assign(Object.create(null), preIterCell.fields);
                        changedFields[fk] = nf;
                      }
                    }
                  }
                  let changedMeta = null;
                  if (preIterCell.meta) {
                    for (const mk of ['any', 'computedWrite']) {
                      if (preIterCell.meta[mk] !== undefined) {
                        const mv = preIterCell.meta[mk];
                        const nm = addSan(mv);
                        if (nm !== mv) {
                          if (!changedMeta) changedMeta = Object.assign(Object.create(null), preIterCell.meta);
                          changedMeta[mk] = nm;
                        }
                      }
                    }
                  }
                  if (changedFields || changedMeta) {
                    let nextCell = D.cellPatchMaps(preIterCell, {
                      fields: changedFields || undefined,
                      meta: changedMeta || undefined,
                    });
                    if (D.cellMeta(nextCell, 'splitSource') || D.cellMeta(nextCell, 'splitSep')) {
                      nextCell = D.cellDeleteMeta(nextCell, 'splitSource', 'splitSep');
                    }
                    const refinedState = D.withHeap(state, D.overlaySet(state.heap, tv.objId, nextCell));
                    return {
                      state,
                      value: D.opaque([], 'Boolean', loc),
                      splitOutputs: m === 'some'
                        ? [
                            { state, value: D.concrete(true, 'boolean', loc) },
                            { state: refinedState, value: D.concrete(false, 'boolean', loc) },
                          ]
                        : [
                            { state: refinedState, value: D.concrete(true, 'boolean', loc) },
                            { state, value: D.concrete(false, 'boolean', loc) },
                          ],
                    };
                  }
                }
              }
              return { state, value: D.opaque([], 'Boolean', loc) };
            }
            if (m === 'map' || m === 'flatMap' || m === 'filter') {
              const res = allocArrayFromValues(ctx, state, instr, 'am', [], 0, loc);
              return { state: res.state, value: res.ref };
            }
            if (m === 'findIndex' || m === 'findLastIndex') return { state, value: D.concrete(-1, 'number', loc) };
            if (m === 'some') return { state, value: D.concrete(false, 'boolean', loc) };
            if (m === 'every') return { state, value: D.concrete(true, 'boolean', loc) };
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          case 'reduce':
          case 'reduceRight': {
            const cb = effectiveArgs[0];
            const hasInit = effectiveArgs.length >= 2;
            if (!cb || cb.kind === D.V.BOTTOM) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            const cbNck = nonCallableKind(ctx, state, cb);
            if (cbNck === 'definite') {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (cbNck === 'may') state = markMayThrow(state);
            const lenField = info.fields && info.fields.length;
            const boundedHi = (info.exactLen === null && cell.denseBounded &&
                !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'widened') &&
                lenField && lenField.kind === D.V.INTERVAL &&
                Number.isInteger(lenField.lo) && lenField.lo >= 0 &&
                Number.isInteger(lenField.hi) && Number.isFinite(lenField.hi))
              ? lenField.hi : null;
            const effLen = info.exactLen !== null ? info.exactLen : boundedHi;
            const ma = cell.maybeAbsentFields || null;
            if (effLen !== null) {
              const isRight = m === 'reduceRight';
              const step = isRight ? -1 : 1;
              let acc = hasInit ? effectiveArgs[1] : null;
              let startIdx = isRight ? effLen - 1 : 0;
              const endIdx = isRight ? -1 : effLen;
              let canWalkBounded = true;
              if (!hasInit) {
                while (startIdx !== endIdx && !hasOwn(info.fields, String(startIdx))) startIdx += step;
                if (startIdx === endIdx) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (ma && ma.has(String(startIdx))) {
                  if (info.exactLen === null) {
                    // When length is bounded-interval and the first slot may be
                    // absent without an initialValue, a later slot could become
                    // the initial accumulator — fall through to the sound fixpoint.
                    canWalkBounded = false;
                  } else {
                    state = markMayThrow(state);
                  }
                }
                if (canWalkBounded) {
                  acc = info.fields[String(startIdx)];
                  startIdx += step;
                }
              }
              if (canWalkBounded) {
                for (let i = startIdx; i !== endIdx; i += step) {
                  const ik = String(i);
                  if (!hasOwn(info.fields, ik)) continue;
                  const preState = state;
                  const elemAliasOpts = (tv && tv.kind === D.V.OBJECT && tv.objId)
                    ? { arrElemAlias: { arrVal: tv, elemArgIdx: 1, idxArgIdx: 2, arrArgIdx: 3 } }
                    : null;
                  const r = await invokeCalleeValue(
                    ctx, state, instr, cb, D.concrete(undefined, undefined, loc),
                    [acc, info.fields[ik], D.concrete(i, 'number', loc), tv], loc, elemAliasOpts
                  );
                  if (ma && ma.has(ik)) {
                    state = D.joinStates(preState, r.state, ctx.typeDB);
                    acc = D.join(acc, r.value, ctx.typeDB);
                  } else {
                    state = r.state;
                    acc = r.value;
                  }
                }
                return { state, value: acc || D.concrete(undefined, undefined, loc) };
              }
            }
            if (info.joinedElems) {
              if (!hasInit) state = markMayThrow(state);
              const acc0 = hasInit ? effectiveArgs[1] : info.joinedElems;
              const idxVal = D.interval(0, Infinity, loc, undefined, true);
              let curAcc = acc0;
              let curState = state;
              let iter = 0;
              const elemAliasOpts = (tv && tv.kind === D.V.OBJECT && tv.objId)
                ? { arrElemAlias: { arrVal: tv, elemArgIdx: 1, idxArgIdx: 2, arrArgIdx: 3 } }
                : null;
              const prevInLoopRed = ctx._inLoopBlock;
              ctx._inLoopBlock = true;
              try {
                while (true) {
                  if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
                  const r = await invokeCalleeValue(
                    ctx, curState, instr, cb, D.concrete(undefined, undefined, loc),
                    [curAcc, info.joinedElems, idxVal, tv], loc, elemAliasOpts
                  );
                  const nextAcc = iter === 0
                    ? D.join(curAcc, r.value, ctx.typeDB)
                    : D.widen(curAcc, r.value, ctx.typeDB);
                  const nextState = iter === 0
                    ? D.joinStates(curState, r.state, ctx.typeDB)
                    : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
                  const accConv = D.leq(nextAcc, curAcc, ctx.typeDB);
                  const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
                  curAcc = nextAcc;
                  curState = nextState;
                  if (accConv && stConv) break;
                  iter++;
                }
              } finally {
                ctx._inLoopBlock = prevInLoopRed;
              }
              return { state: curState, value: curAcc };
            }
            if (!hasInit) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            return { state, value: effectiveArgs[1] };
          }
          case 'includes':
          case 'indexOf':
          case 'lastIndexOf': {
            const searchVal = unwrapPromiseValue(effectiveArgs[0]);
            const hasFromArg = effectiveArgs.length >= 2;
            const fromArg = hasFromArg ? unwrapPromiseValue(effectiveArgs[1]) : null;
            const hasValidFrom = !hasFromArg ||
              (fromArg && fromArg.kind === D.V.CONCRETE && (fromArg.value === undefined || typeof fromArg.value === 'number'));
            const hasMaybeAbsent = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.size > 0);
            if (info.exactLen !== null && hasValidFrom && !hasMaybeAbsent) {
              const len = info.exactLen;
              const elems = [];
              let allConcretePrim = true;
              if (m === 'lastIndexOf') {
                // ECMA-262 §23.1.3.18: passed `undefined` coerces to 0; omitted defaults to len - 1.
                let start = !hasFromArg
                  ? (len - 1)
                  : ((fromArg && typeof fromArg.value === 'number') ? toIntOrZero(fromArg.value) : 0);
                if (start < 0) start = len + start;
                if (start >= len) start = len - 1;
                for (let i = start; i >= 0; i--) {
                  if (!hasOwn(info.fields, String(i))) continue;
                  const ev = info.fields[String(i)];
                  elems.push({ idx: i, val: ev });
                  if (!ev || ev.kind !== D.V.CONCRETE || (typeof ev.value === 'object' && ev.value !== null)) {
                    allConcretePrim = false;
                  }
                }
              } else {
                let start = (fromArg && typeof fromArg.value === 'number') ? toIntOrZero(fromArg.value) : 0;
                if (start < 0) start = Math.max(len + start, 0);
                for (let i = start; i < len; i++) {
                  if (m === 'indexOf' && !hasOwn(info.fields, String(i))) continue;
                  const ev = hasOwn(info.fields, String(i))
                    ? info.fields[String(i)]
                    : D.concrete(undefined, undefined, loc);
                  elems.push({ idx: i, val: ev });
                  if (!ev || ev.kind !== D.V.CONCRETE || (typeof ev.value === 'object' && ev.value !== null)) {
                    allConcretePrim = false;
                  }
                }
              }
              if (allConcretePrim) {
                if (searchVal && searchVal.kind === D.V.CONCRETE) {
                  const sv = searchVal.value;
                  let foundIdx = -1;
                  for (let ei = 0; ei < elems.length; ei++) {
                    const ev = elems[ei].val.value;
                    const eq = (m === 'includes')
                      ? (sv === ev || (Number.isNaN(sv) && Number.isNaN(ev)))
                      : (sv === ev);
                    if (eq) { foundIdx = elems[ei].idx; break; }
                  }
                  return {
                    state,
                    value: m === 'includes'
                      ? D.concrete(foundIdx >= 0, 'boolean', loc)
                      : D.concrete(foundIdx, 'number', loc),
                  };
                }
                const argF = searchVal ? formulaForValue(ctx, searchVal, loc) : null;
                if (argF && argF.expr && !argF.incompatible) {
                  if (m === 'includes') {
                    let disj = null;
                    for (let ei = 0; ei < elems.length; ei++) {
                      const cf = SMT.mkConst(elems[ei].val.value);
                      const eqF = SMT.mkCmp('===', argF, cf);
                      if (!eqF || eqF.incompatible) { disj = null; break; }
                      disj = disj ? SMT.mkOr(disj, eqF) : eqF;
                    }
                    if (elems.length === 0) {
                      return { state, value: D.concrete(false, 'boolean', loc) };
                    }
                    if (disj && !disj.incompatible) {
                      return { state, value: D.withFormula(D.opaque([], 'Boolean', loc), disj) };
                    }
                  } else {
                    if (elems.length === 0) {
                      return { state, value: D.concrete(-1, 'number', loc) };
                    }
                    let iteF = SMT.mkConst(-1);
                    for (let ei = elems.length - 1; ei >= 0; ei--) {
                      const cf = SMT.mkConst(elems[ei].val.value);
                      const eqF = SMT.mkCmp('===', argF, cf);
                      if (!eqF || eqF.incompatible) { iteF = null; break; }
                      iteF = SMT.mkIte(eqF, SMT.mkConst(elems[ei].idx), iteF);
                      if (!iteF || iteF.incompatible) { iteF = null; break; }
                    }
                    if (iteF && !iteF.incompatible) {
                      return {
                        state,
                        value: D.withFormula(D.interval(-1, Math.max(-1, len - 1), loc, undefined, true), iteF),
                      };
                    }
                  }
                }
              }
            }
            // Even on widened or OneOf-length arrays, if every possible element
            // in `info.joinedElems` (covering own indices + `meta.any`) is provably
            // disjoint from a concrete non-object `searchVal` (and no opaqueSource,
            // getters, or inherited prototype elements exist), the search is
            // guaranteed to miss (`false` / `-1`).
            if (searchVal && searchVal.kind === D.V.CONCRETE &&
                (typeof searchVal.value !== 'object' || searchVal.value === null) &&
                !(m === 'includes' && (searchVal.value === undefined || Number.isNaN(searchVal.value))) &&
                !D.cellMeta(cell, 'opaqueSource') &&
                !cell.protoUnknown && cell.proto === undefined && !cell.protos &&
                (!cell.getters || Object.keys(cell.getters).length === 0)) {
              const sv = searchVal.value;
              const canMatchAny = (val) => {
                if (!val || val.kind === D.V.BOTTOM) return false;
                for (const vv of D.disjunctVariants(val)) {
                  if (!vv || vv.kind === D.V.BOTTOM) continue;
                  if (vv.kind === D.V.CONCRETE) {
                    if (vv.value === sv) return true;
                    continue;
                  }
                  if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
                    for (let i = 0; i < vv.values.length; i++) {
                      if (vv.values[i] === sv) return true;
                    }
                    continue;
                  }
                  if (vv.kind === D.V.INTERVAL) {
                    if (typeof sv === 'number' && sv >= vv.lo && sv <= vv.hi) return true;
                    continue;
                  }
                  if (vv.kind === D.V.STR_PATTERN) {
                    if (typeof sv !== 'string') continue;
                    if (vv.prefix && !sv.startsWith(vv.prefix)) continue;
                    if (vv.suffix && !sv.endsWith(vv.suffix)) continue;
                    if (vv.prefix && vv.suffix && sv.length < vv.prefix.length + vv.suffix.length) continue;
                    if (vv.sanitizedFor && vv.sanitizedFor.has('!' + sv)) continue;
                    return true;
                  }
                  if (vv.kind === D.V.OPAQUE) {
                    if (vv.typeName) {
                      const st = sv === null ? 'null' : (sv === undefined ? 'undefined' : typeof sv);
                      const tn = vv.typeName;
                      if (tn === 'String' || tn === 'string') { if (st !== 'string') continue; }
                      else if (tn === 'Number' || tn === 'number') { if (st !== 'number') continue; }
                      else if (tn === 'Boolean' || tn === 'boolean') { if (st !== 'boolean') continue; }
                      else if (tn === 'BigInt' || tn === 'bigint') { if (st !== 'bigint') continue; }
                      else if (tn === 'Symbol' || tn === 'symbol') { if (st !== 'symbol') continue; }
                      else if (tn === 'Function') continue;
                    }
                    if (typeof sv === 'string' && vv.sanitizedFor && vv.sanitizedFor.has('!' + sv)) continue;
                    return true;
                  }
                  if (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD) {
                    continue;
                  }
                  return true;
                }
                return false;
              };
              const arrProto = D.overlayGet(state.heap, 'builtin:Array.prototype');
              const objProto = D.overlayGet(state.heap, 'builtin:Object.prototype');
              const protoHasIdx = !!(
                (arrProto && (D.cellMeta(arrProto, 'any') || D.cellMeta(arrProto, 'computedWrite') ||
                  (arrProto.fields && Object.keys(arrProto.fields).some(k => /^(?:0|[1-9]\d*)$/.test(k))))) ||
                (objProto && (D.cellMeta(objProto, 'any') || D.cellMeta(objProto, 'computedWrite') ||
                  (objProto.fields && Object.keys(objProto.fields).some(k => /^(?:0|[1-9]\d*)$/.test(k)))))
              );
              if (!protoHasIdx && !canMatchAny(info.joinedElems)) {
                return {
                  state,
                  value: m === 'includes'
                    ? D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false))
                    : D.withFormula(D.concrete(-1, 'number', loc), SMT.mkConst(-1)),
                };
              }
            }
            if (m === 'includes') {
              return { state, value: D.opaque([], 'Boolean', loc) };
            }
            let maxIdxLen = info.exactLen !== null ? info.exactLen : null;
            if (maxIdxLen === null && info.fields && info.fields.length) {
              const lv = info.fields.length;
              if (lv.kind === D.V.INTERVAL && Number.isFinite(lv.hi) && lv.hi >= 0) {
                maxIdxLen = Math.floor(lv.hi);
              } else if (lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0 &&
                  lv.values.every(v => typeof v === 'number' && Number.isInteger(v) && v >= 0)) {
                maxIdxLen = Math.max(...lv.values);
              }
            }
            if (maxIdxLen === 0) {
              return { state, value: D.concrete(-1, 'number', loc) };
            }
            const hiIdx = maxIdxLen !== null ? (maxIdxLen - 1) : Infinity;
            return {
              state,
              value: D.interval(-1, hiIdx, loc, undefined, true),
            };
          }
          default:
            break;
        }
      }
    }
    return null;
  }

  async function handleStatics(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    const tvBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    if (tvBuiltin === 'ArrayBuffer' && m === 'isView') {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.concrete(false, 'boolean', loc) };
      const vars = D.disjunctVariants(arg);
      let acc = null;
      for (const v of vars) {
        let res = null;
        if (v.kind === D.V.OBJECT && v.objId) {
          const c = D.overlayGet(state.heap, v.objId);
          res = !!(c && (c.kind === 'TypedArray' || c.kind === 'DataView'));
        } else if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.CLOSURE ||
            v.kind === D.V.BOUND_METHOD || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
            v.kind === D.V.KEY_LIST) {
          res = false;
        } else if (v.kind === D.V.OPAQUE && (v.jsonDecoded || v.jsonOrProto)) {
          res = false;
        } else if (v.kind === D.V.OPAQUE && v.typeName) {
          if (v.typeName === 'DataView' || hasOwn(TYPED_ARRAY_BPE, v.typeName)) {
            res = true;
          } else if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
              v.typeName === 'BigInt' || v.typeName === 'Symbol' || v.typeName === 'Function' ||
              v.typeName === 'Array' || v.typeName === 'ArrayBuffer' || v.typeName === 'SharedArrayBuffer' ||
              v.typeName.startsWith('Global')) {
            res = false;
          }
        }
        const bv = res !== null ? D.withFormula(D.concrete(res, 'boolean', loc), SMT.mkConst(res)) : D.opaque([], 'Boolean', loc);
        acc = acc ? D.join(acc, bv) : bv;
      }
      return { state, value: acc || D.opaque([], 'Boolean', loc) };
    }
    // --- 6. Array & TypedArray static methods ---
    const isTypedArrayCtor = !!(tvBuiltin && hasOwn(TYPED_ARRAY_BPE, tvBuiltin));
    if (tvBuiltin === 'Array' || isTypedArrayCtor) {
      if (m === 'of') {
        if (isTypedArrayCtor) {
          return allocTypedArrayFromValues(
            ctx, state, instr, 'tao', tvBuiltin, TYPED_ARRAY_BPE[tvBuiltin], effectiveArgs, true, loc
          );
        }
        const res = allocArrayFromValues(ctx, state, instr, 'ao', effectiveArgs, effectiveArgs.length, loc);
        return { state: res.state, value: res.ref };
      }
      if (tvBuiltin === 'Array' && m === 'isArray') {
        // ECMA-262 §23.1.2.2: Array.isArray does NOT unwrap Promises, and
        // `Array.prototype` IS an Array exotic object (`Array.isArray(Array.prototype) === true`).
        const arg = effectiveArgs[0];
        if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.concrete(false, 'boolean', loc) };
        let threwRevoked = false;
        let sawNonRevoked = false;
        const isArrayVariant = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return D.concrete(false, 'boolean', loc);
          if (v.kind === D.V.KEY_LIST) { sawNonRevoked = true; return D.concrete(true, 'boolean', loc); }
          if (v.kind === D.V.OBJECT && v.objId) {
            if (v.objId === 'builtin:Array.prototype') {
              sawNonRevoked = true;
              return D.concrete(true, 'boolean', loc);
            }
            const c = D.overlayGet(state.heap, v.objId);
            if (c && c.kind === 'Proxy') {
              const chain = resolveProxyChain(state, v, null);
              if (chain.revoked) threwRevoked = true;
              if (chain.targets.length === 0) return null;
              let sub = null;
              for (let ti = 0; ti < chain.targets.length; ti++) {
                const r = isArrayVariant(chain.targets[ti]);
                if (r) sub = sub ? D.join(sub, r) : r;
              }
              return sub;
            }
            sawNonRevoked = true;
            return D.concrete(isArrayCell(v, c), 'boolean', loc);
          }
          sawNonRevoked = true;
          if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF ||
              v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
              v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) {
            return D.concrete(false, 'boolean', loc);
          }
          if (v.kind === D.V.OPAQUE && v.typeName === 'Array' && !(v.typeNames && v.typeNames.size > 1)) {
            return D.concrete(true, 'boolean', loc);
          }
          if (v.kind === D.V.OPAQUE && v.notArray) {
            return D.concrete(false, 'boolean', loc);
          }
          const isDefNonArrayTypeName = (tn) => !!(
            tn && tn !== 'Array' && tn !== 'Object' && (
              tn === 'String' || tn === 'Boolean' || tn === 'Number' || tn === 'Function' ||
              tn === 'Symbol' || tn === 'BigInt' || tn.startsWith('Global') ||
              (ctx.typeDB && dbType(ctx.typeDB, tn))
            )
          );
          if (v.kind === D.V.OPAQUE) {
            if (v.typeNames && v.typeNames.size > 0) {
              let allNonArr = true;
              for (const tn of v.typeNames) {
                if (!isDefNonArrayTypeName(tn)) { allNonArr = false; break; }
              }
              if (allNonArr) return D.concrete(false, 'boolean', loc);
            } else if (isDefNonArrayTypeName(v.typeName)) {
              return D.concrete(false, 'boolean', loc);
            }
          }
          return D.opaque([], 'Boolean', loc);
        };
        const narrowOpaqueArraySplit = (vv, isTrue) => {
          if (!vv || vv.kind !== D.V.OPAQUE || vv.domCell) return vv;
          if (isTrue) {
            if (vv.notArray) return D.bottom();
            if (vv.typeNames && vv.typeNames.size > 0) {
              if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return D.bottom();
            } else if (vv.typeName && vv.typeName !== 'Object' && vv.typeName !== 'Array') {
              return vv;
            }
            const copy = Object.assign({}, vv, { typeName: 'Array' });
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
            if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
            return Object.freeze(copy);
          }
          if (vv.typeNames && vv.typeNames.size > 0) {
            if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return vv;
            const kept = [];
            for (const tn of vv.typeNames) {
              if (tn !== 'Array') kept.push(tn);
            }
            if (kept.length === 0) return D.bottom();
            const copy = Object.assign({}, vv, { typeName: kept[0] });
            delete copy.typeNames;
            if (kept.indexOf('Object') !== -1) copy.notArray = true;
            const base = Object.freeze(copy);
            return kept.length === 1 ? base : D.withTypeNames(base, kept);
          }
          if ((!vv.typeName || vv.typeName === 'Object') && !vv.notArray) {
            return Object.freeze(Object.assign({}, vv, { notArray: true }));
          }
          return vv;
        };
        const vars = D.disjunctVariants(arg);
        let acc = null;
        let trueVars = null;
        let falseVars = null;
        let unkVars = null;
        for (let i = 0; i < vars.length; i++) {
          const v = vars[i];
          const r = isArrayVariant(v);
          if (r) {
            acc = acc ? D.join(acc, r) : r;
            if (vars.length >= 2) {
              if (r.kind === D.V.CONCRETE && r.value === true) {
                if (!trueVars) trueVars = [];
                trueVars.push(v);
              } else if (r.kind === D.V.CONCRETE && r.value === false) {
                if (!falseVars) falseVars = [];
                falseVars.push(v);
              } else {
                if (!unkVars) unkVars = [];
                unkVars.push(v);
              }
            }
          }
        }
        if (threwRevoked && !sawNonRevoked) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (threwRevoked) state = markMayThrow(state);
        const outVal = acc || D.opaque([], 'Boolean', loc);
        if (!threwRevoked && vars.length >= 2 &&
            instr && !instr.hasSpread && Array.isArray(instr.args) &&
            typeof instr.args[0] === 'string' && instr.dest != null) {
          const tBucket = trueVars ? trueVars.slice() : [];
          const fBucket = falseVars ? falseVars.slice() : [];
          if (unkVars) {
            for (let ui = 0; ui < unkVars.length; ui++) {
              const tvU = narrowOpaqueArraySplit(unkVars[ui], true);
              if (tvU && tvU.kind !== D.V.BOTTOM) tBucket.push(tvU);
              const fvU = narrowOpaqueArraySplit(unkVars[ui], false);
              if (fvU && fvU.kind !== D.V.BOTTOM) fBucket.push(fvU);
            }
          }
          if (tBucket.length > 0 && fBucket.length > 0 &&
              (tBucket.length < vars.length || fBucket.length < vars.length)) {
            const argReg = instr.args[0];
            const curFn = (ctx && ctx.module && ctx._currentFnId)
              ? getFunctionById(ctx.module, ctx._currentFnId)
              : null;
            const wantSplit = !curFn || !curFn._ctrlOrRetRegs || curFn._ctrlOrRetRegs.has(instr.dest);
            if (wantSplit && D.getReg(state, argReg) === arg) {
              const baseState = D.freezeState(state);
              const tArg = tBucket.length === 1 ? tBucket[0] : D.joinMany(tBucket, ctx.typeDB);
              const fArg = fBucket.length === 1 ? fBucket[0] : D.joinMany(fBucket, ctx.typeDB);
              const callerDefs = curFn && curFn._defs;
              let tSt = D.refineReg(baseState, argReg, tArg);
              let fSt = D.refineReg(baseState, argReg, fArg);
              if (callerDefs) {
                tSt = refineClosureCellIfRead(tSt, callerDefs, argReg, tArg);
                fSt = refineClosureCellIfRead(fSt, callerDefs, argReg, fArg);
              }
              return {
                state: baseState,
                value: outVal,
                splitOutputs: [
                  { state: tSt, value: D.concrete(true, 'boolean', loc) },
                  { state: fSt, value: D.concrete(false, 'boolean', loc) },
                ],
              };
            }
          }
        }
        return { state, value: outVal };
      }
      if (m === 'from' || (!isTypedArrayCtor && m === 'fromAsync')) {
        const isAsync = m === 'fromAsync';
        const failFrom = (st, errVal) => isAsync
          ? { state: st, value: wrapPromiseValue(null, loc, errVal) }
          : { state: st, threw: true, thrownValue: errVal };
        const iter = unwrapPromiseValue(effectiveArgs[0]);
        const mapFn = effectiveArgs[1];
        const mapThis = effectiveArgs[2] || D.concrete(undefined, undefined, loc);
        // Validate nullish `items` and non-callable `mapFn` per ECMA-262.
        if (mapFn && mapFn.kind !== D.V.BOTTOM && !(mapFn.kind === D.V.CONCRETE && mapFn.value === undefined)) {
          const nck = nonCallableKind(ctx, state, mapFn);
          if (nck === 'definite') return failFrom(state, D.opaque([], 'TypeError', loc));
          if (nck === 'may' && !isAsync) state = markMayThrow(state);
        }
        if (!iter || (iter.kind === D.V.CONCRETE && (iter.value === null || iter.value === undefined))) {
          return failFrom(state, D.opaque([], 'TypeError', loc));
        }
        const iterVars = D.disjunctVariants(iter);
        if (iterVars.length > 0 && iterVars.every(iv => iv && iv.kind === D.V.CONCRETE && (iv.value === null || iv.value === undefined))) {
          return failFrom(state, D.opaque([], 'TypeError', loc));
        }
        const prevThrows = isAsync ? D.getThrows(state) : null;
        const prevFlag = isAsync ? ctx._instrThrew : false;
        if (isAsync) { state = D.clearThrows(state); ctx._instrThrew = false; }
        let elems = [];
        let exact = true;
        const web = collectWebPairEntries(ctx, state, iter, loc);
        if (web) {
          exact = !web.hasTainted;
          for (let i = 0; i < web.entries.length; i++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'afw' + i,
              [web.entries[i].key, web.entries[i].val], 2, loc
            );
            state = pair.state;
            elems.push(pair.ref);
          }
          if (web.hasTainted) {
            const kVal = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
            const vVal = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
            const pair = allocArrayFromValues(ctx, state, instr, 'afwt', [kVal, vVal], 2, loc);
            state = pair.state;
            elems.push(pair.ref);
          }
        } else if (iter && iter.kind === D.V.OBJECT && iter.objId) {
          const c = D.overlayGet(state.heap, iter.objId);
          if (isArrayCell(iter, c) || (c && (c.kind === 'Arguments' || c.kind === 'TypedArray'))) {
            const info = inspectArrayCell(c);
            let bufAny = null;
            if (c && c.kind === 'TypedArray' && c.fields && c.fields.buffer &&
                c.fields.buffer.kind === D.V.OBJECT && c.fields.buffer.objId) {
              const bc = D.overlayGet(state.heap, c.fields.buffer.objId);
              if (bc && bc.kind === 'ArrayBuffer') bufAny = D.cellMeta(bc, 'any') || null;
            }
            if (info.exactLen !== null) {
              for (let i = 0; i < info.exactLen; i++) {
                const ev = hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : (c && c.kind === 'TypedArray' ? (bufAny || D.cellMeta(c, 'any') || D.concrete(0, 'number', loc)) : D.concrete(undefined, undefined, loc));
                elems.push(ev);
              }
            } else {
              exact = false;
              const j = info.joinedElems ? (bufAny ? D.join(info.joinedElems, bufAny) : info.joinedElems) : bufAny;
              if (j) elems.push(j);
            }
          } else if (isSetCell(iter, c) || isGeneratorCell(iter, c)) {
            state = raiseGeneratorThrow(state, c);
            const se = collectSetElements(c);
            exact = se.exact;
            elems = se.items.slice();
          } else if (isMapCell(iter, c)) {
            const me = collectMapEntries(c, loc);
            exact = !me.hasDynamic && !(c.maybeAbsentEntries && c.maybeAbsentEntries.size > 0);
            for (let i = 0; i < me.entries.length; i++) {
              const pair = allocArrayFromValues(ctx, state, instr, 'afm' + i, [me.entries[i].key, me.entries[i].val], 2, loc);
              state = pair.state;
              elems.push(pair.ref);
            }
          } else {
            const customIt = await materializeCustomIterable(ctx, state, instr, iter, isAsync, loc);
            if (customIt) {
              state = customIt.state;
              exact = customIt.exact;
              elems = customIt.items.slice();
            } else if (c && c.fields && c.fields.length &&
                       c.fields.length.kind === D.V.CONCRETE &&
                       typeof c.fields.length.value === 'number' &&
                       Number.isInteger(c.fields.length.value) &&
                       c.fields.length.value >= 0 && c.fields.length.value <= 64 &&
                       !(c.maybeAbsentFields && c.maybeAbsentFields.size > 0) &&
                       !D.cellMeta(c, 'opaqueSource')) {
              for (let i = 0; i < c.fields.length.value; i++) {
                elems.push(hasOwn(c.fields, String(i)) ? c.fields[String(i)] : D.concrete(undefined, undefined, loc));
              }
            } else {
              exact = false;
              const reached = collectReachableHeapTaint(state, [iter]);
              elems.push(D.opaque(reached.chainIds, null, loc, reached.labels));
            }
          }
        } else if (iter && iter.kind === D.V.CONCRETE && typeof iter.value === 'string') {
          for (const chStr of Array.from(iter.value)) {
            let ch = D.concrete(chStr, 'string', loc, iter.labels);
            if (iter.assumptionIds) ch = D.withAssumptionIds(ch, iter.assumptionIds);
            elems.push(ch);
          }
        } else if (iter) {
          exact = false;
          let joined = null;
          for (const iv of iterVars) {
            const iterType = iteratedElementTypeForValue(ctx, iv);
            const reached = collectReachableHeapTaint(state, [iv]);
            const e = D.opaque(reached.chainIds, iterType, loc, reached.labels);
            joined = joined ? D.join(joined, e) : e;
          }
          if (joined) elems.push(joined);
        }
        if (isAsync) {
          for (let i = 0; i < elems.length; i++) {
            elems[i] = unwrapPromiseValue(elems[i]);
          }
        }
        if (mapFn && mapFn.kind !== D.V.BOTTOM && !(mapFn.kind === D.V.CONCRETE && mapFn.value === undefined)) {
          if (exact) {
            const mapped = [];
            for (let i = 0; i < elems.length; i++) {
              const r = await invokeCalleeValue(ctx, state, instr, mapFn, mapThis, [elems[i], D.concrete(i, 'number', loc)], loc);
              state = r.state;
              mapped.push(isAsync ? unwrapPromiseValue(r.value) : r.value);
            }
            elems = mapped;
          } else if (elems.length > 0) {
            let joinedElem = null;
            for (let i = 0; i < elems.length; i++) joinedElem = joinedElem ? D.join(joinedElem, elems[i], ctx.typeDB) : elems[i];
            const idxVal = D.interval(0, Infinity, loc, undefined, true);
            let curState = state;
            let rvAcc = null;
            let it = 0;
            const prevInLoopAf = ctx._inLoopBlock;
            ctx._inLoopBlock = true;
            try {
              while (true) {
                if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
                  if (!rvAcc) rvAcc = D.top(loc);
                  break;
                }
                const r = await invokeCalleeValue(ctx, curState, instr, mapFn, mapThis, [joinedElem, idxVal], loc);
                const stepVal = isAsync ? unwrapPromiseValue(r.value) : r.value;
                const nextRv = rvAcc
                  ? (it === 0 ? D.join(rvAcc, stepVal, ctx.typeDB) : D.widen(rvAcc, stepVal, ctx.typeDB))
                  : stepVal;
                const nextState = it === 0
                  ? D.joinStates(curState, r.state, ctx.typeDB)
                  : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
                const rvConv = it === 0 || (rvAcc !== null && D.leq(nextRv, rvAcc, ctx.typeDB));
                const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
                rvAcc = nextRv;
                curState = nextState;
                if (rvConv && stConv) break;
                it++;
              }
            } finally {
              ctx._inLoopBlock = prevInLoopAf;
            }
            state = curState;
            elems = rvAcc ? [rvAcc] : [];
          }
        }
        if (isAsync) {
          const thrown = D.pendingThrown(state);
          const defThrew = ctx._instrThrew || D.isDefiniteThrow(state);
          ctx._instrThrew = prevFlag;
          state = D.withThrows(state, prevThrows);
          if (defThrew && thrown) {
            return { state, value: wrapPromiseValue(null, loc, thrown) };
          }
          const res = allocArrayFromValues(ctx, state, instr, 'afa', elems, exact ? elems.length : null, loc);
          return { state: res.state, value: wrapPromiseValue(res.ref, loc, thrown || null) };
        }
        if (isTypedArrayCtor) {
          return allocTypedArrayFromValues(
            ctx, state, instr, 'taf', tvBuiltin, TYPED_ARRAY_BPE[tvBuiltin], elems, exact, loc
          );
        }
        const res = allocArrayFromValues(ctx, state, instr, 'af', elems, exact ? elems.length : null, loc);
        return { state: res.state, value: res.ref };
      }
    }
    return null;
  }

  async function handleOpaqueIter(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    if (ctx && tv && tv.kind === D.V.OPAQUE && PROXY_ARRAY_MUTATE_METHODS.has(m) &&
        (tv.jsonDecoded || !tv.typeName || tv.typeName === 'Array' || tv.typeName === 'Object')) {
      ctx.opaque.jsonTreeMutated = true;
      if (m === 'pop' || m === 'shift' || m === 'splice' || m === 'unshift' || m === 'push') {
        ctx.opaque.arraySparseMutated = true;
      }
    }
    // ECMA-262 §23.1.3.26 `Array.prototype.slice` invoked generically via `.call()` on
    // opaque array-like WebIDL collections (`NodeList`, `HTMLCollection`, `NamedNodeMap`,
    // `FileList`, `DOMTokenList`, or typed `Opaque('Array')`): preserve the collection's
    // element type (`innerType`) and taint/sanitizer facts on the returned `Array`.
    if (tv.kind === D.V.OPAQUE && (m === 'slice' || m === 'concat') &&
        tv.typeName !== 'String' && tv.typeName !== 'ArrayBuffer' && tv.typeName !== 'SharedArrayBuffer' &&
        !TYPED_ARRAY_BPE[tv.typeName]) {
      const elemType = iteratedElementTypeForValue(ctx, tv);
      if (elemType || tv.typeName === 'Array') {
        if (m === 'slice') {
          let out = D.opaque(tv.assumptionIds || [], 'Array', loc, tv.labels);
          if (elemType) out = Object.freeze(Object.assign({}, out, { innerType: elemType }));
          if (tv.labels && tv.labels.size > 0) {
            out = D.withSanitizedFor(out, TF.propagate('substring', TF.factsOfValue(tv)));
          }
          if (tv.jsonDecoded && !(ctx && ctx.opaque.jsonPropMutated)) {
            out = Object.freeze(Object.assign({}, out, { jsonDecoded: true }));
          } else if (tv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
            out = Object.freeze(Object.assign({}, out, { jsonOrProto: true }));
          }
          return { state, value: out };
        }
        // ECMA-262 §23.1.3.1 (`Array.prototype.concat`) on an opaque Array:
        // when prototypes/meta are untampered and all arguments stay in the
        // jsonOrProto closure (no Proxy / Symbol.isConcatSpreadable getters),
        // concat has no side effects and yields a plain Array preserving labels
        // and JSON / jsonOrProto closure.
        if (!(ctx && (ctx.tamper.builtinProtoTouched || ctx.opaque.metaMutated)) &&
            effectiveArgs.every(av => valueStaysInJsonClosure(state, av, true))) {
          let labels = tv.labels || D.EMPTY_LABELS;
          let ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          if (effectiveArgs.length > 0) {
            const reached = collectReachableHeapTaint(state, effectiveArgs);
            if (reached.labels && reached.labels.size > 0) {
              labels = mergeLabelSets(labels, reached.labels);
            }
            if (reached.chainIds && reached.chainIds.length > 0) {
              const seen = new Set(ids);
              for (let ri = 0; ri < reached.chainIds.length; ri++) {
                if (!seen.has(reached.chainIds[ri])) { seen.add(reached.chainIds[ri]); ids.push(reached.chainIds[ri]); }
              }
            }
          }
          let out = D.opaque(ids, 'Array', loc, labels);
          if (tv.jsonDecoded && !(ctx && ctx.opaque.jsonPropMutated) &&
              effectiveArgs.every(av => valueStaysInJsonClosure(state, av, false))) {
            out = Object.freeze(Object.assign({}, out, { jsonDecoded: true }));
          } else if ((tv.jsonDecoded || tv.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
            out = Object.freeze(Object.assign({}, out, { jsonOrProto: true }));
          }
          return { state, value: out };
        }
      }
    }
    // --- 10. Opaque / JSON-decoded array iteration methods (`forEach`, `map`, `filter`,
    //     `flatMap`, `find`, `findLast`, `findIndex`, `findLastIndex`, `some`, `every`,
    //     `reduce`, `reduceRight`) ---
    // When an array comes from `JSON.parse(h)`, `ev.data.items`, `response.json()`, or
    // an opaque parameter, walking its synchronous callback preserves:
    //   (a) sinks directly inside the callback (`items.forEach(x => el.innerHTML += x.name)`),
    //   (b) outer closure-boxed mutations (`items.forEach(x => { html += x.name; })`),
    //   (c) JSON-encoded array-element child symbols (`[0].name`) for exact JSON array PoCs,
    //   (d) sanitizer precision (`items.map(x => Number(x.id)).join(",")` yields 0 flows).
    if ((m === 'forEach' || m === 'map' || m === 'flatMap' || m === 'filter' ||
         m === 'find' || m === 'findLast' || m === 'findIndex' || m === 'findLastIndex' ||
         m === 'some' || m === 'every' || m === 'reduce' || m === 'reduceRight') &&
        !(ctx && ctx.tamper.builtinProtoTouched) && !(ctx && ctx.opaque.metaMutated)) {
      if ((tv.kind === D.V.CONCRETE && (tv.value === null || typeof tv.value !== 'object')) ||
          tv.kind === D.V.INTERVAL || tv.kind === D.V.STR_PATTERN ||
          (tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0 &&
           tv.values.every(x => x === null || typeof x !== 'object'))) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      if (tv.kind === D.V.OBJECT && tv.objId) {
        const wc = D.overlayGet(state.heap, tv.objId);
        if (wc && (wc.builtinBase === 'String' || wc.builtinBase === 'Number' || wc.builtinBase === 'Boolean') &&
            !(wc.fields && hasOwn(wc.fields, m)) && !(wc.getters && hasOwn(wc.getters, m)) &&
            !D.cellMeta(wc, 'computedWrite') && !D.cellMeta(wc, 'any') && !D.cellMeta(wc, 'opaqueSource')) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
      }
    }
    if ((tv.kind === D.V.OPAQUE || tv.kind === D.V.TOP) &&
        (m === 'forEach' || m === 'map' || m === 'flatMap' || m === 'filter' ||
         m === 'find' || m === 'findLast' || m === 'findIndex' || m === 'findLastIndex' ||
         m === 'some' || m === 'every' || m === 'reduce' || m === 'reduceRight')) {
      const dbMethod = (ctx.typeDB && tv.typeName) ? TDB.lookupMethod(ctx.typeDB, tv.typeName, m) : null;
      if (tv.kind === D.V.OPAQUE && tv.typeName && !dbMethod &&
          tv.typeName !== 'Object' && tv.typeName !== 'Array' && tv.typeName !== 'Iterator' &&
          !iteratedElementType(ctx, tv.typeName) &&
          (tv.typeName === 'String' || tv.typeName === 'Number' || tv.typeName === 'Boolean' ||
           tv.typeName === 'BigInt' || tv.typeName === 'Symbol' || tv.typeName === 'Function' ||
           (ctx.typeDB && dbType(ctx.typeDB, tv.typeName)))) {
        if (!(ctx && ctx.tamper.builtinProtoTouched) && !(ctx && ctx.opaque.metaMutated)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        return null;
      }
      const hasDedicatedCb = !!(dbMethod && Array.isArray(dbMethod.callbackArgs) && dbMethod.callbackArgs.length > 0);
      const cb = effectiveArgs[0];
      if (!hasDedicatedCb && cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
        let elem;
        if (tv.formula && tv.formula.symName && tv.labels && tv.labels.size > 0) {
          elem = propLookupForVariant(ctx, state, tv, {
            object: instr.thisArg, propName: '0', dest: instr.dest, isOwnKey: !!tv.jsonDecoded,
          }, loc);
        } else {
          const elemType = (tv.innerType && dbType(ctx.typeDB, tv.innerType))
            ? tv.innerType
            : iteratedElementType(ctx, tv.typeName);
          elem = D.opaque(tv.assumptionIds || [], elemType, loc, tv.labels);
          if (tv.labels && tv.labels.size > 0) {
            elem = D.withSanitizedFor(elem, TF.propagate('substring', TF.factsOfValue(tv)));
          }
          if (tv.jsonDecoded) {
            elem = Object.freeze(Object.assign({}, elem, { jsonDecoded: true }));
          }
        }
        let idxVal = D.interval(0, Infinity, loc, undefined, true);
        if (tv.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arrayNonIdxMutated)) &&
            resolveOwnKeyRefToken && instr && instr.thisArg != null) {
          const ownTok = resolveOwnKeyRefToken(ctx, state, instr.thisArg, false);
          if (ownTok) {
            idxVal = Object.freeze(Object.assign({}, idxVal, { ownKeyOf: D.freezeSet([ownTok]) }));
          }
        }
        if (m === 'reduce' || m === 'reduceRight') {
          const hasInit = effectiveArgs.length >= 2;
          if (!hasInit) state = markMayThrow(state);
          const acc0 = hasInit ? effectiveArgs[1] : elem;
          let curAcc = acc0;
          let curState = state;
          let firstRetVal = null;
          let iter = 0;
          const prevInLoopORed = ctx._inLoopBlock;
          ctx._inLoopBlock = true;
          try {
            while (true) {
              if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
              const r = await invokeCalleeValue(
                ctx, curState, instr, cb, D.concrete(undefined, undefined, loc),
                [curAcc, elem, idxVal, tv], loc
              );
              if (iter === 0) firstRetVal = r.value;
              const nextAcc = iter === 0
                ? D.join(curAcc, r.value, ctx.typeDB)
                : D.widen(curAcc, r.value, ctx.typeDB);
              const nextState = iter === 0
                ? D.joinStates(curState, r.state, ctx.typeDB)
                : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
              const accConv = D.leq(nextAcc, curAcc, ctx.typeDB);
              const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
              curAcc = nextAcc;
              curState = nextState;
              if (accConv && stConv) break;
              iter++;
            }
          } finally {
            ctx._inLoopBlock = prevInLoopORed;
          }
          if (!curAcc.formula && firstRetVal && firstRetVal.formula &&
              firstRetVal.labels && firstRetVal.labels.size > 0) {
            curAcc = D.withFormula(curAcc, SMT.mkWitnessOnly(firstRetVal.formula));
          }
          return { state: curState, value: curAcc };
        }
        const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
        let curState = state;
        let firstIterState = null;
        let rvAcc = null;
        let iter = 0;
        const extractNarrowedElemTypes = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return null;
          const vs = D.disjunctVariants(v);
          if (vs.length === 0) return null;
          const ts = new Set();
          for (let vi = 0; vi < vs.length; vi++) {
            const pv = vs[vi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.CONCRETE) {
              const t = typeof pv.value;
              if (t === 'string') ts.add('String');
              else if (t === 'number') ts.add('Number');
              else if (t === 'boolean') ts.add('Boolean');
              else if (t === 'bigint') ts.add('BigInt');
              else if (t === 'symbol') ts.add('Symbol');
              else return null;
            } else if (pv.kind === D.V.INTERVAL) {
              ts.add('Number');
            } else if (pv.kind === D.V.STR_PATTERN) {
              ts.add('String');
            } else if (pv.kind === D.V.ONE_OF && Array.isArray(pv.values) && pv.values.length > 0) {
              for (let oi = 0; oi < pv.values.length; oi++) {
                const t = typeof pv.values[oi];
                if (t === 'string') ts.add('String');
                else if (t === 'number') ts.add('Number');
                else if (t === 'boolean') ts.add('Boolean');
                else if (t === 'bigint') ts.add('BigInt');
                else return null;
              }
            } else if (pv.kind === D.V.OPAQUE && pv.typeName) {
              ts.add(pv.typeName);
            } else {
              return null;
            }
          }
          return ts.size > 0 ? Array.from(ts).sort() : null;
        };
        let predElemAcc = null;
        const isFilterOrFind = m === 'filter' || m === 'find' || m === 'findLast';
        let predCanNarrow = (m === 'some' || m === 'every' || isFilterOrFind) &&
          tv.kind === D.V.OPAQUE && tv.typeName === 'Array' &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arrayNonIdxMutated));
        const wantPredTruth = m === 'every' || isFilterOrFind;
        const prevInLoopOArr = ctx._inLoopBlock;
        ctx._inLoopBlock = true;
        try {
          while (true) {
            if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
              if (!rvAcc) rvAcc = D.top(loc);
              break;
            }
            const r = await invokeCalleeValue(ctx, curState, instr, cb, cbThis, [elem, idxVal, tv], loc);
            if (iter === 0) firstIterState = r.state;
            if (predCanNarrow) {
              if (Array.isArray(r.splitOutputs) && r.splitOutputs.length > 0) {
                for (let si = 0; si < r.splitOutputs.length; si++) {
                  const sp = r.splitOutputs[si];
                  if (!sp || !sp.value || sp.value.kind === D.V.BOTTOM ||
                      (sp.state && D.isDefiniteThrow(sp.state)) ||
                      D.truthiness(sp.value) !== wantPredTruth) continue;
                  if (!sp.param0) { predCanNarrow = false; break; }
                  predElemAcc = predElemAcc
                    ? D.join(predElemAcc, sp.param0, ctx.typeDB)
                    : sp.param0;
                }
              } else if (D.truthiness(r.value) !== !wantPredTruth) {
                predCanNarrow = false;
              }
            }
            const nextRv = rvAcc
              ? (iter === 0 ? D.join(rvAcc, r.value, ctx.typeDB) : D.widen(rvAcc, r.value, ctx.typeDB))
              : r.value;
            const nextState = iter === 0
              ? D.joinStates(curState, r.state, ctx.typeDB)
              : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
            const rvConv = iter === 0 || m === 'forEach' || (rvAcc !== null && D.leq(nextRv, rvAcc, ctx.typeDB));
            const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
            rvAcc = nextRv;
            curState = nextState;
            if (rvConv && stConv) break;
            iter++;
          }
        } finally {
          ctx._inLoopBlock = prevInLoopOArr;
        }
        if (firstIterState && firstIterState.heap) {
          const delta = D.overlaysDelta(firstIterState.heap, state.heap);
          for (const bid of delta.keys) {
            const fc = D.overlayGet(firstIterState.heap, bid);
            if (!fc || !fc.fields) continue;
            const cc = D.overlayGet(curState.heap, bid);
            if (!cc || !cc.fields) continue;
            let patchedFields = null;
            for (const fk in fc.fields) {
              const fVal = fc.fields[fk];
              const ff = extractValueFormula(fVal);
              if (!ff || !fVal || !fVal.labels || fVal.labels.size === 0) continue;
              const cVal = cc.fields[fk];
              if (!cVal || extractValueFormula(cVal) || !cVal.labels || cVal.labels.size === 0) continue;
              if (!patchedFields) patchedFields = Object.create(null);
              patchedFields[fk] = D.withFormula(cVal, SMT.mkWitnessOnly(ff));
            }
            if (patchedFields) {
              curState = replaceHeapCell(curState, bid, D.cellPatchMaps(cc, { fields: patchedFields }), false);
            }
          }
        }
        const preIterHeap = state.heap;
        state = curState;
        if (m === 'forEach') return { state, value: D.concrete(undefined, undefined, loc) };
        if (m === 'map') {
          const res = allocArrayFromValues(ctx, state, instr, 'oam', [rvAcc], null, loc);
          return { state: res.state, value: res.ref };
        }
        if (m === 'flatMap') {
          const flatVars = D.disjunctVariants(rvAcc);
          let flatJoined = null;
          for (let vi = 0; vi < flatVars.length; vi++) {
            let fv = flatVars[vi];
            if (fv && fv.kind === D.V.OBJECT && fv.objId) {
              const subCell = D.overlayGet(state.heap, fv.objId);
              if (subCell && isArrayCell(fv, subCell)) {
                fv = inspectArrayCell(subCell).joinedElems || D.concrete(undefined, undefined, loc);
              } else if (subCell && subCell.kind === 'Proxy') {
                const mat = await materializeProxyArray(ctx, state, instr, fv, loc);
                if (mat && mat.revoked) {
                  return { state: mat.state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (mat) {
                  state = mat.state;
                  let j = null;
                  for (let mi = 0; mi < mat.items.length; mi++) j = j ? D.join(j, mat.items[mi], ctx.typeDB) : mat.items[mi];
                  fv = j || D.concrete(undefined, undefined, loc);
                }
              }
            }
            if (fv && fv.kind !== D.V.BOTTOM) flatJoined = flatJoined ? D.join(flatJoined, fv, ctx.typeDB) : fv;
          }
          const res = allocArrayFromValues(ctx, state, instr, 'oafm', flatJoined ? [flatJoined] : [], null, loc);
          return { state: res.state, value: res.ref };
        }
        if (m === 'filter') {
          if (predCanNarrow && !predElemAcc && D.truthiness(rvAcc) === false) {
            const emptyRes = allocArrayFromValues(ctx, state, instr, 'oafl', [], null, loc);
            return { state: emptyRes.state, value: emptyRes.ref };
          }
          const outElem = (predCanNarrow && predElemAcc) ? predElemAcc : elem;
          const res = allocArrayFromValues(ctx, state, instr, 'oafl', [outElem], null, loc);
          return { state: res.state, value: res.ref };
        }
        if (m === 'find' || m === 'findLast') {
          if (predCanNarrow && !predElemAcc && D.truthiness(rvAcc) === false) {
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          const foundElem = (predCanNarrow && predElemAcc) ? predElemAcc : elem;
          return { state, value: D.join(foundElem, D.concrete(undefined, undefined, loc)) };
        }
        if (m === 'findIndex' || m === 'findLastIndex') {
          return { state, value: D.interval(-1, Infinity, loc, undefined, true) };
        }
        // ECMA-262 §23.1.3.5 (`every`) & §23.1.3.27 (`some`): when the callback
        // is heap-pure and narrows every passing element to known types (e.g.
        // `arr.every(g => typeof g === 'number' || typeof g === 'string')`),
        // refine the receiver's `elemTypes` on the truthy (`every`) / falsy (`some`) split.
        if ((m === 'every' || m === 'some') && predCanNarrow && predElemAcc &&
            (state.heap === preIterHeap || D.overlaysDelta(state.heap, preIterHeap).keys.size === 0) &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arrayNonIdxMutated)) &&
            instr && instr.thisArg != null && D.getReg(state, instr.thisArg) === tv) {
          const narrowed = extractNarrowedElemTypes(predElemAcc);
          if (narrowed && narrowed.length > 0) {
            const etStr = narrowed.join('|');
            if (tv.elemTypes !== etStr) {
              const refinedTv = Object.freeze(Object.assign({}, tv, { elemTypes: etStr }));
              const refinedState = D.setReg(state, instr.thisArg, refinedTv);
              return {
                state,
                value: D.opaque([], 'Boolean', loc),
                splitOutputs: m === 'some'
                  ? [
                      { state, value: D.concrete(true, 'boolean', loc) },
                      { state: refinedState, value: D.concrete(false, 'boolean', loc) },
                    ]
                  : [
                      { state: refinedState, value: D.concrete(true, 'boolean', loc) },
                      { state, value: D.concrete(false, 'boolean', loc) },
                    ],
              };
            }
          }
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }
    return null;
  }

  const COALESCE_ITER_METHODS = new Set([
    'forEach', 'map', 'flatMap', 'filter',
    'find', 'findLast', 'findIndex', 'findLastIndex',
    'some', 'every', 'reduce', 'reduceRight',
  ]);

  // Soundly coalesce >= 2 imprecise-length Array / opaque-iterable variants
  // of a Disjunct receiver into a single fixpoint callback loop (exact small
  // arrays and non-iterable variants stay in `remaining` for per-variant dispatch).
  async function coalesceSummaryIterVariants(ctx, state, instr, variants, effectiveArgs, loc, m) {
    if (!COALESCE_ITER_METHODS.has(m) || !Array.isArray(variants) || variants.length < 2) return null;
    const cb = effectiveArgs[0];
    if (!cb || cb.kind === D.V.BOTTOM || !isCallableValue(ctx, cb)) return null;
    const arrProto = state && state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
    if (arrProto && ((arrProto.fields && hasOwn(arrProto.fields, m)) || (arrProto.getters && hasOwn(arrProto.getters, m)))) {
      return null;
    }
    const coalescedRecvs = [];
    const coalescedElems = [];
    const remaining = [];
    for (let vi = 0; vi < variants.length; vi++) {
      const tv = variants[vi];
      if (!tv || tv.kind === D.V.BOTTOM) continue;
      if (tv.kind === D.V.OBJECT && tv.objId && state && state.heap) {
        const cell = D.overlayGet(state.heap, tv.objId);
        if (cell && isArrayCell(tv, cell) &&
            !(cell.fields && hasOwn(cell.fields, m)) && !(cell.getters && hasOwn(cell.getters, m)) &&
            !D.cellMeta(cell, 'computedWrite') && !D.cellMeta(cell, 'opaqueSource')) {
          const info = inspectArrayCell(cell);
          if ((info.exactLen === null || info.exactLen > 32) && info.joinedElems) {
            coalescedRecvs.push(tv);
            coalescedElems.push(info.joinedElems);
            continue;
          }
        }
      } else if (tv.kind === D.V.OPAQUE || tv.kind === D.V.TOP) {
        const dbMethod = (ctx.typeDB && tv.typeName) ? TDB.lookupMethod(ctx.typeDB, tv.typeName, m) : null;
        const isNonIterableTyped = tv.kind === D.V.OPAQUE && tv.typeName && !dbMethod &&
          tv.typeName !== 'Object' && tv.typeName !== 'Array' && tv.typeName !== 'Iterator' &&
          !iteratedElementType(ctx, tv.typeName) &&
          (tv.typeName === 'String' || tv.typeName === 'Number' || tv.typeName === 'Boolean' ||
           tv.typeName === 'BigInt' || tv.typeName === 'Symbol' || tv.typeName === 'Function' ||
           (ctx.typeDB && dbType(ctx.typeDB, tv.typeName)));
        const hasDedicatedCb = !!(dbMethod && Array.isArray(dbMethod.callbackArgs) && dbMethod.callbackArgs.length > 0);
        if (!isNonIterableTyped && !hasDedicatedCb) {
          let elem;
          if (tv.formula && tv.formula.symName && tv.labels && tv.labels.size > 0) {
            elem = propLookupForVariant(ctx, state, tv, {
              object: instr.thisArg, propName: '0', dest: instr.dest, isOwnKey: !!tv.jsonDecoded,
            }, loc);
          } else {
            const elemType = (tv.innerType && dbType(ctx.typeDB, tv.innerType))
              ? tv.innerType
              : iteratedElementType(ctx, tv.typeName);
            elem = D.opaque(tv.assumptionIds || [], elemType, loc, tv.labels);
            if (tv.labels && tv.labels.size > 0) {
              elem = D.withSanitizedFor(elem, TF.propagate('substring', TF.factsOfValue(tv)));
            }
            if (tv.jsonDecoded) {
              elem = Object.freeze(Object.assign({}, elem, { jsonDecoded: true }));
            }
          }
          coalescedRecvs.push(tv);
          coalescedElems.push(elem);
          continue;
        }
      }
      remaining.push(tv);
    }
    if (coalescedRecvs.length < 2) return null;
    const mergedElem = D.joinMany(coalescedElems, ctx.typeDB);
    const mergedRecv = D.joinMany(coalescedRecvs, ctx.typeDB);
    const idxVal = D.interval(0, Infinity, loc, undefined, true);
    if (m === 'reduce' || m === 'reduceRight') {
      const hasInit = effectiveArgs.length >= 2;
      let curAcc = hasInit ? effectiveArgs[1] : mergedElem;
      let curState = state;
      let iter = 0;
      const prevInLoop = ctx._inLoopBlock;
      ctx._inLoopBlock = true;
      try {
        while (true) {
          if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
          const r = await invokeCalleeValue(
            ctx, curState, instr, cb, D.concrete(undefined, undefined, loc),
            [curAcc, mergedElem, idxVal, mergedRecv], loc
          );
          const nextAcc = iter === 0
            ? D.join(curAcc, r.value, ctx.typeDB)
            : D.widen(curAcc, r.value, ctx.typeDB);
          const nextState = iter === 0
            ? D.joinStates(curState, r.state, ctx.typeDB)
            : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
          const accConv = D.leq(nextAcc, curAcc, ctx.typeDB);
          const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
          curAcc = nextAcc;
          curState = nextState;
          if (accConv && stConv) break;
          iter++;
        }
      } finally {
        ctx._inLoopBlock = prevInLoop;
      }
      return { result: { state: curState, value: curAcc }, remaining };
    }
    const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
    let curState = state;
    let rvAcc = null;
    let iter = 0;
    const prevInLoop = ctx._inLoopBlock;
    ctx._inLoopBlock = true;
    try {
      while (true) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          if (!rvAcc) rvAcc = D.top(loc);
          break;
        }
        const r = await invokeCalleeValue(ctx, curState, instr, cb, cbThis, [mergedElem, idxVal, mergedRecv], loc);
        const nextRv = rvAcc
          ? (iter === 0 ? D.join(rvAcc, r.value, ctx.typeDB) : D.widen(rvAcc, r.value, ctx.typeDB))
          : r.value;
        const nextState = iter === 0
          ? D.joinStates(curState, r.state, ctx.typeDB)
          : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
        const rvConv = iter === 0 || m === 'forEach' || (rvAcc !== null && D.leq(nextRv, rvAcc, ctx.typeDB));
        const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
        rvAcc = nextRv;
        curState = nextState;
        if (rvConv && stConv) break;
        iter++;
      }
    } finally {
      ctx._inLoopBlock = prevInLoop;
    }
    let outVal;
    let outState = curState;
    if (m === 'forEach') {
      outVal = D.concrete(undefined, undefined, loc);
    } else if (m === 'map') {
      const res = allocArrayFromValues(ctx, outState, instr, 'cam', [rvAcc], null, loc);
      outState = res.state;
      outVal = res.ref;
    } else if (m === 'flatMap') {
      const flatVars = D.disjunctVariants(rvAcc);
      let flatJoined = null;
      for (let vi = 0; vi < flatVars.length; vi++) {
        let fv = flatVars[vi];
        if (fv && fv.kind === D.V.OBJECT && fv.objId) {
          const subCell = D.overlayGet(outState.heap, fv.objId);
          if (subCell && isArrayCell(fv, subCell)) {
            fv = inspectArrayCell(subCell).joinedElems || D.concrete(undefined, undefined, loc);
          }
        }
        if (fv && fv.kind !== D.V.BOTTOM) flatJoined = flatJoined ? D.join(flatJoined, fv, ctx.typeDB) : fv;
      }
      const res = allocArrayFromValues(ctx, outState, instr, 'cafm', flatJoined ? [flatJoined] : [], null, loc);
      outState = res.state;
      outVal = res.ref;
    } else if (m === 'filter') {
      const res = allocArrayFromValues(ctx, outState, instr, 'cafl', [mergedElem], null, loc);
      outState = res.state;
      outVal = res.ref;
    } else if (m === 'find' || m === 'findLast') {
      outVal = D.join(mergedElem, D.concrete(undefined, undefined, loc));
    } else if (m === 'findIndex' || m === 'findLastIndex') {
      outVal = D.interval(-1, Infinity, loc, undefined, true);
    } else {
      outVal = D.opaque([], 'Boolean', loc);
    }
    return { result: { state: outState, value: outVal }, remaining };
  }

  return {
    handleInstances,
    handleStatics,
    handleOpaqueIter,
    coalesceSummaryIterVariants,
  };
}

module.exports = { createArrayBuiltins };
