// transfer/builtins/array.js — Array, Blob, WeakRef, Error & opaque-array iteration builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');

function createArrayBuiltins(deps) {
  const {
    ERROR_CTORS,
    hasOwn, dbType, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, extractValueFormula, formulaForValue,
    iteratedElementType, iteratedElementTypeForValue, propLookupForVariant,
    writePropCore, replaceHeapCell, writeHeapCell,
    collectWebPairEntries, raiseGeneratorThrow, coerceObjectToPrimitive,
    invokeCalleeValue, siteObjId,
    materializeCustomIterable, resolveProxyChain, markMayThrow,
    isArrayCell, inspectArrayCell, allocArrayFromValues,
    isMapCell, isSetCell, isGeneratorCell,
    collectSetElements, collectMapEntries, isCallableValue,
  } = deps;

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
      return ev;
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
          if (b0 && b0.kind === D.V.CONCRETE && typeof b0.value === 'number' &&
              b1 && b1.kind === D.V.CONCRETE && typeof b1.value === 'number') {
            const s = b0.value < 0 ? Math.max(curLen + Math.trunc(b0.value), 0) : Math.min(Math.trunc(b0.value), curLen);
            const e = b1.value < 0 ? Math.max(curLen + Math.trunc(b1.value), 0) : Math.min(Math.trunc(b1.value), curLen);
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
          const off = (offVal && offVal.kind === D.V.CONCRETE && typeof offVal.value === 'number') ? Math.trunc(offVal.value) : null;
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
          if (curLen !== null && idxArg && idxArg.kind === D.V.CONCRETE && typeof idxArg.value === 'number') {
            let i = Math.trunc(idxArg.value);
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
            if (b0 && b0.kind === D.V.CONCRETE && typeof b0.value === 'number' &&
                b1 && b1.kind === D.V.CONCRETE && typeof b1.value === 'number') {
              const s = b0.value < 0 ? Math.max(curLen + Math.trunc(b0.value), 0) : Math.min(Math.trunc(b0.value), curLen);
              const e = b1.value < 0 ? Math.max(curLen + Math.trunc(b1.value), 0) : Math.min(Math.trunc(b1.value), curLen);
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
          const fillVal = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(0, 'number', loc);
          const nf = Object.assign(Object.create(null), cell.fields);
          for (const k in nf) {
            if (/^\d+$/.test(k)) nf[k] = weak ? D.join(nf[k], fillVal) : fillVal;
          }
          state = replaceHeapCell(state, tv.objId, D.cellPatchMaps(cell, {
            fields: nf,
            meta: { any: fillVal },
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
          const tOk = tArg && tArg.kind === D.V.CONCRETE && typeof tArg.value === 'number';
          const sOk = sArg && sArg.kind === D.V.CONCRETE && typeof sArg.value === 'number';
          const eOk = !eArg || (eArg.kind === D.V.CONCRETE && (eArg.value === undefined || typeof eArg.value === 'number'));
          if (curLen !== null && tOk && sOk && eOk) {
            const normIdx = (v) => {
              const iv = Math.trunc(v);
              return iv < 0 ? Math.max(curLen + iv, 0) : Math.min(iv, curLen);
            };
            const to = normIdx(tArg.value);
            const from = normIdx(sArg.value);
            const fin = (eArg && typeof eArg.value === 'number') ? normIdx(eArg.value) : curLen;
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
            if (cmp && cmp.kind !== D.V.BOTTOM && allJoined && isCallableValue(ctx, cmp)) {
              const r = await invokeCalleeValue(ctx, state, instr, cmp, D.concrete(undefined, undefined, loc), [allJoined, allJoined], loc);
              state = r.state;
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
              const rawIdx = Number.isNaN(idxArg.value) ? 0 : Math.trunc(idxArg.value);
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
      if (isArrayCell(tv, cell)) {
        const info = inspectArrayCell(cell);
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
            if (info.exactLen !== null && !weak) {
              for (let i = 0; i < effectiveArgs.length; i++) {
                nf[String(info.exactLen + i)] = effectiveArgs[i];
              }
              retLen = D.concrete(info.exactLen + effectiveArgs.length, 'number', loc);
            } else {
              let acc = info.joinedElems || nf['0'] || null;
              for (let i = 0; i < effectiveArgs.length; i++) {
                acc = acc ? D.join(acc, effectiveArgs[i]) : effectiveArgs[i];
              }
              if (acc) nf['0'] = acc;
              retLen = D.interval(0, Infinity, loc, undefined, true);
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
            return { state: replaceHeapCell(state, tv.objId, newCell, weak), value: retLen };
          }
          case 'pop': {
            if (info.exactLen !== null) {
              if (info.exactLen === 0) {
                return { state, value: D.concrete(undefined, undefined, loc) };
              }
              const lastKey = String(info.exactLen - 1);
              const popped = hasOwn(info.fields, lastKey)
                ? info.fields[lastKey]
                : D.concrete(undefined, undefined, loc);
              const nf = Object.create(null);
              for (const k in info.fields) {
                if (k !== lastKey) nf[k] = info.fields[k];
              }
              nf.length = D.concrete(info.exactLen - 1, 'number', loc);
              const newCell = D.cellDeleteMeta(
                Object.freeze(Object.assign({}, cell, {
                  kind: 'Array', fields: Object.freeze(nf), typeName: 'Array', origin: cell.origin,
                })),
                'splitSource', 'splitSep'
              );
              return { state: replaceHeapCell(state, tv.objId, newCell, weak), value: popped };
            }
            const popped = info.joinedElems
              ? D.join(info.joinedElems, D.concrete(undefined, undefined, loc))
              : D.concrete(undefined, undefined, loc);
            if (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep')) {
              state = replaceHeapCell(state, tv.objId, D.cellDeleteMeta(cell, 'splitSource', 'splitSep'), false);
            }
            return { state, value: popped };
          }
          case 'shift': {
            if (info.exactLen !== null) {
              if (info.exactLen === 0) {
                return { state, value: D.concrete(undefined, undefined, loc) };
              }
              const shifted = hasOwn(info.fields, '0')
                ? info.fields['0']
                : D.concrete(undefined, undefined, loc);
              const nf = Object.create(null);
              for (const k in info.fields) {
                if (k === 'length' || k === '0') continue;
                if (/^\d+$/.test(k)) {
                  const idx = parseInt(k, 10);
                  nf[String(idx - 1)] = info.fields[k];
                } else {
                  nf[k] = info.fields[k];
                }
              }
              nf.length = D.concrete(info.exactLen - 1, 'number', loc);
              const newCell = D.cellDeleteMeta(
                Object.freeze(Object.assign({}, cell, {
                  kind: 'Array', fields: Object.freeze(nf), typeName: 'Array', origin: cell.origin,
                })),
                'splitSource', 'splitSep'
              );
              return { state: replaceHeapCell(state, tv.objId, newCell, weak), value: shifted };
            }
            const shifted = info.joinedElems
              ? D.join(info.joinedElems, D.concrete(undefined, undefined, loc))
              : D.concrete(undefined, undefined, loc);
            if (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep')) {
              state = replaceHeapCell(state, tv.objId, D.cellDeleteMeta(cell, 'splitSource', 'splitSep'), false);
            }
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
            if (info.exactLen !== null && !weak) {
              for (const k in info.fields) {
                if (k === 'length') continue;
                if (/^\d+$/.test(k)) {
                  nf[String(parseInt(k, 10) + kShift)] = info.fields[k];
                } else {
                  nf[k] = info.fields[k];
                }
              }
              for (let i = 0; i < kShift; i++) nf[String(i)] = effectiveArgs[i];
              retLen = D.concrete(info.exactLen + kShift, 'number', loc);
            } else {
              for (const k in info.fields) nf[k] = info.fields[k];
              let acc = info.joinedElems || nf['0'] || null;
              for (let i = 0; i < kShift; i++) {
                acc = acc ? D.join(acc, effectiveArgs[i]) : effectiveArgs[i];
              }
              if (acc) nf['0'] = acc;
              retLen = D.interval(0, Infinity, loc, undefined, true);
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
            return { state: replaceHeapCell(state, tv.objId, newCell, weak), value: retLen };
          }
          case 'join':
          case 'toString': {
            let sepVal = m === 'toString'
              ? D.concrete(',', 'string', loc)
              : (effectiveArgs[0] !== undefined ? effectiveArgs[0] : D.concrete(',', 'string', loc));
            if (sepVal.kind === D.V.CONCRETE && sepVal.value === undefined) {
              sepVal = D.concrete(',', 'string', loc);
            }
            if (info.exactLen === 0) {
              return { state, value: D.concrete('', 'string', loc) };
            }
            // `join` stringifies each element: an object element
            // contributes what its `toString` / `Symbol.toPrimitive`
            // returns (user code, run here). Join the converted array.
            if (info.exactLen !== null) {
              let changed = false;
              const items = [];
              for (let i = 0; i < info.exactLen; i++) {
                let ev = hasOwn(info.fields, String(i)) ? info.fields[String(i)] : undefined;
                if (ev && D.disjunctVariants(ev).some(x => x && x.kind === D.V.OBJECT && x.objId)) {
                  const cr = await coerceObjectToPrimitive(ctx, state, instr, ev, 'string', loc);
                  state = cr.state;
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
                sepVal.kind === D.V.CONCRETE && (!sepVal.labels || sepVal.labels.size === 0)) {
              const needle = splitSep.value;
              const replStr = sepVal.value == null ? 'null' : String(sepVal.value);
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
              return { state, value: outVal };
            }
            let labels = sepVal.labels || D.EMPTY_LABELS;
            const chainIds = sepVal.assumptionIds ? sepVal.assumptionIds.slice() : [];
            for (const ev of info.elemVals) {
              if (ev && ev.labels && ev.labels.size > 0) {
                labels = mergeLabelSets(labels, ev.labels);
              }
              if (ev && ev.assumptionIds) {
                for (const id of ev.assumptionIds) chainIds.push(id);
              }
            }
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
                  v && (v.kind === D.V.CONCRETE ||
                    (v.kind === D.V.OPAQUE && v.typeName === 'String')))) {
                let acc0 = isZeroOrOneLen ? D.concrete('', 'string', loc) : null;
                for (let vi = 0; vi < vars0.length; vi++) {
                  const v = vars0[vi];
                  let sv;
                  if (v.kind === D.V.CONCRETE) {
                    sv = D.concrete(v.value == null ? '' : String(v.value), 'string', loc, v.labels);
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
            if (info.exactLen !== null && sepVal.kind === D.V.CONCRETE &&
                info.numKeys.length === info.exactLen) {
              let allConcrete = true;
              const parts = [];
              for (let i = 0; i < info.exactLen; i++) {
                const ev = info.fields[String(i)];
                if (!ev || ev.kind !== D.V.CONCRETE) { allConcrete = false; break; }
                parts.push(ev.value == null ? '' : String(ev.value));
              }
              if (allConcrete) {
                let out = D.concrete(parts.join(String(sepVal.value)), 'string', loc, labels);
                if (chainIds.length > 0) out = D.withAssumptionIds(out, chainIds);
                if (finalSan && labels.size > 0) out = D.withSanitizedFor(out, finalSan);
                return { state, value: out };
              }
            }
            // Symbolic formula concat when length is exact and separator is concrete.
            let formula = null;
            if (info.exactLen !== null && sepVal.kind === D.V.CONCRETE &&
                info.numKeys.length === info.exactLen) {
              const sepStr = String(sepVal.value);
              const sepF = sepStr.length > 0 ? SMT.mkConst(sepStr) : null;
              let curF = null;
              let allFormulas = true;
              for (let i = 0; i < info.exactLen; i++) {
                const ev = info.fields[String(i)];
                let ef = extractValueFormula(ev);
                if (!ef && ev && ev.kind === D.V.CONCRETE) {
                  ef = SMT.mkConst(ev.value == null ? '' : String(ev.value));
                }
                if (!ef || !ef.stringResult) { allFormulas = false; break; }
                if (i > 0 && sepF) curF = SMT.mkConcat(curF, sepF);
                curF = curF ? SMT.mkConcat(curF, ef) : ef;
              }
              if (allFormulas && curF) formula = curF;
            } else if (info.exactLen === null && info.elemVals.length === 1 &&
                sepVal.kind === D.V.CONCRETE && (!sepVal.labels || sepVal.labels.size === 0)) {
              const ef = extractValueFormula(info.elemVals[0]);
              if (ef && ef.stringResult) formula = ef;
            }
            let out = D.opaque(chainIds, 'String', loc, labels);
            if (formula) out = D.withFormula(out, formula);
            // Preserve static prefix/suffix across exact-length `arr.join(sep)`
            // so `["q=" + dyn].join("&")` and `["https://host", dyn].join("/")`
            // retain exact query keys and origins.
            if (info.exactLen !== null && sepVal.kind === D.V.CONCRETE &&
                info.numKeys.length === info.exactLen) {
              const sepStr = String(sepVal.value);
              let pre = '';
              for (let i = 0; i < info.exactLen; i++) {
                const ev = info.fields[String(i)];
                if (ev && ev.kind === D.V.CONCRETE) {
                  pre += (i > 0 ? sepStr : '') + (ev.value == null ? '' : String(ev.value));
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
                if (ev && ev.kind === D.V.CONCRETE) {
                  suf = (ev.value == null ? '' : String(ev.value)) + (i < info.exactLen - 1 ? sepStr : '') + suf;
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
            if (exact) {
              for (let i = 0; i < info.exactLen; i++) {
                outElems.push(hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : D.concrete(undefined, undefined, loc));
              }
            } else if (info.joinedElems) {
              outElems.push(info.joinedElems);
            }
            for (const arg of effectiveArgs) {
              if (arg && arg.kind === D.V.OBJECT && arg.objId) {
                const ac = D.overlayGet(state.heap, arg.objId);
                let spreadSym = null;
                if (ac && ac.kind === 'Proxy') {
                  const getChain = resolveProxyChain(state, arg, 'get');
                  if (getChain.revoked && getChain.traps.length === 0 && getChain.targets.length === 0) {
                    return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  }
                  if (getChain.revoked) state = markMayThrow(state);
                  const symKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: 'isConcatSpreadable' }));
                  for (let gi = 0; gi < getChain.traps.length; gi++) {
                    const tr = getChain.traps[gi];
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, symKey, arg], loc);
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
                  spreadSym = propLookupForVariant(ctx, state, arg, { propName: 'isConcatSpreadable', propKind: 'symbol' }, loc);
                }
                const spreadTruth = (spreadSym && !(spreadSym.kind === D.V.CONCRETE && spreadSym.value === undefined))
                  ? D.truthiness(spreadSym)
                  : null;
                if (spreadTruth === false) {
                  outElems.push(arg);
                  continue;
                }
                if (isArrayCell(arg, ac)) {
                  const ai = inspectArrayCell(ac);
                  if (exact && ai.exactLen !== null) {
                    for (let i = 0; i < ai.exactLen; i++) {
                      outElems.push(hasOwn(ai.fields, String(i))
                        ? ai.fields[String(i)]
                        : D.concrete(undefined, undefined, loc));
                    }
                  } else {
                    exact = false;
                    if (ai.joinedElems) outElems.push(ai.joinedElems);
                  }
                  continue;
                }
                if (ac && ac.kind === 'Proxy') {
                  const mat = await materializeProxyArray(ctx, state, instr, arg, loc);
                  if (mat && mat.revoked) {
                    return { state: mat.state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  }
                  if (mat) {
                    state = mat.state;
                    if (!mat.exact) exact = false;
                    for (let mi = 0; mi < mat.items.length; mi++) outElems.push(mat.items[mi]);
                    continue;
                  }
                }
                if (spreadTruth === true) {
                  if (ac && ac.kind === 'Proxy') {
                    const lr = await readProxyProp(ctx, state, instr, arg, 'length', loc);
                    state = lr.state;
                    if (lr.revoked) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                    if (lr.value && lr.value.kind === D.V.CONCRETE && typeof lr.value.value === 'number' &&
                        Number.isInteger(lr.value.value) && lr.value.value >= 0) {
                      for (let i = 0; i < lr.value.value; i++) {
                        const er = await readProxyProp(ctx, state, instr, arg, String(i), loc);
                        state = er.state;
                        if (er.revoked) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                        outElems.push(er.value);
                      }
                      continue;
                    }
                  } else if (ac && ac.fields) {
                    const lv = ac.fields.length;
                    if (lv && lv.kind === D.V.CONCRETE && typeof lv.value === 'number' &&
                        Number.isInteger(lv.value) && lv.value >= 0) {
                      for (let i = 0; i < lv.value; i++) {
                        const k = String(i);
                        outElems.push(hasOwn(ac.fields, k) ? ac.fields[k] : D.concrete(undefined, undefined, loc));
                      }
                      continue;
                    }
                    exact = false;
                    for (const k in ac.fields) {
                      if (/^\d+$/.test(k)) outElems.push(ac.fields[k]);
                    }
                    continue;
                  }
                }
              }
              outElems.push(arg);
            }
            if (!exact) {
              let joined = null;
              for (const v of outElems) joined = joined ? D.join(joined, v) : v;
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
              let s = (!sArg || sArg.value === undefined) ? 0 : Math.trunc(sArg.value);
              let e = (!eArg || eArg.value === undefined) ? len : Math.trunc(eArg.value);
              if (s < 0) s = Math.max(len + s, 0);
              else if (s > len) s = len;
              if (e < 0) e = Math.max(len + e, 0);
              else if (e > len) e = len;
              const outElems = [];
              for (let i = s; i < e; i++) {
                outElems.push(hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : D.concrete(undefined, undefined, loc));
              }
              const srcBaseM = tv.objId ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
              const sliceTag = srcBaseM ? ('as_' + srcBaseM[1]) : 'as';
              const res = allocArrayFromValues(ctx, state, instr, sliceTag, outElems, outElems.length, loc);
              return { state: res.state, value: res.ref };
            }
            const srcBaseM2 = tv.objId ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
            const sliceTag2 = srcBaseM2 ? ('as_' + srcBaseM2[1]) : 'as';
            const res = allocArrayFromValues(
              ctx, state, instr, sliceTag2, info.joinedElems ? [info.joinedElems] : [], null, loc
            );
            return { state: res.state, value: res.ref };
          }
          case 'at': {
            const idxArg = unwrapPromiseValue(effectiveArgs[0]);
            if (info.exactLen !== null && idxArg && idxArg.kind === D.V.CONCRETE && typeof idxArg.value === 'number') {
              let idx = Math.trunc(idxArg.value);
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
              state = replaceHeapCell(state, tv.objId, newCell, false);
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
              const rawIdx = Number.isNaN(idxArg.value) ? 0 : Math.trunc(idxArg.value);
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
            const joined = info.joinedElems ? D.join(info.joinedElems, valArg) : valArg;
            const res = allocArrayFromValues(ctx, state, instr, 'aw', [joined], null, loc);
            return { state: res.state, value: res.ref };
          }
          case 'toSorted': {
            const cmp = effectiveArgs[0];
            const sorted = tryConcreteDefaultSort(info, cell, cmp, loc);
            if (sorted) {
              const vals = sorted.map(it => it.val);
              const res = allocArrayFromValues(ctx, state, instr, 'ts', vals, vals.length, loc);
              return { state: res.state, value: res.ref };
            }
            if (cmp && cmp.kind !== D.V.BOTTOM && info.joinedElems) {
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
            const res = allocArrayFromValues(
              ctx, state, instr, 'ts', info.joinedElems ? [info.joinedElems] : [], info.exactLen, loc
            );
            return { state: res.state, value: res.ref };
          }
          case 'toSpliced': {
            const sArg = unwrapPromiseValue(effectiveArgs[0]);
            const dArg = unwrapPromiseValue(effectiveArgs[1]);
            const items = effectiveArgs.slice(2);
            const sOk = sArg && sArg.kind === D.V.CONCRETE && typeof sArg.value === 'number';
            const dOk = effectiveArgs.length < 2 || (dArg && dArg.kind === D.V.CONCRETE && typeof dArg.value === 'number');
            if (info.exactLen !== null && sOk && dOk) {
              const len = info.exactLen;
              let s = Math.trunc(sArg.value);
              if (s < 0) s = Math.max(len + s, 0);
              else if (s > len) s = len;
              const del = effectiveArgs.length < 2 ? (len - s) : Math.max(0, Math.min(Math.trunc(dArg.value), len - s));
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
            const sArg = effectiveArgs[0];
            const dArg = effectiveArgs[1];
            const items = effectiveArgs.slice(2);
            const sOk = sArg && sArg.kind === D.V.CONCRETE && typeof sArg.value === 'number';
            const dOk = effectiveArgs.length < 2 || (dArg && dArg.kind === D.V.CONCRETE && typeof dArg.value === 'number');
            if (info.exactLen !== null && sOk && dOk && !weak) {
              const len = info.exactLen;
              let s = Math.trunc(sArg.value);
              if (s < 0) s = Math.max(len + s, 0);
              else if (s > len) s = len;
              let del = effectiveArgs.length < 2 ? (len - s) : Math.max(0, Math.min(Math.trunc(dArg.value), len - s));
              const cur = [];
              for (let i = 0; i < len; i++) {
                cur.push(hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc));
              }
              const removed = cur.splice(s, del, ...items);
              const nf = Object.create(null);
              for (const k in info.fields) {
                if (!/^\d+$/.test(k)) nf[k] = info.fields[k];
              }
              for (let i = 0; i < cur.length; i++) nf[String(i)] = cur[i];
              nf.length = D.concrete(cur.length, 'number', loc);
              const newCell = D.cellDeleteMeta(
                Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) })),
                'splitSource', 'splitSep'
              );
              state = replaceHeapCell(state, tv.objId, newCell, false);
              const res = allocArrayFromValues(ctx, state, instr, 'sp', removed, removed.length, loc);
              return { state: res.state, value: res.ref };
            }
            const nf = Object.create(null);
            for (const k in info.fields) nf[k] = info.fields[k];
            let acc = nf['0'] || null;
            for (const it of items) acc = acc ? D.join(acc, it) : it;
            if (acc) nf['0'] = acc;
            nf.length = D.interval(0, Infinity, loc, undefined, true);
            const newCell = D.cellDeleteMeta(
              Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) })),
              'splitSource', 'splitSep'
            );
            state = replaceHeapCell(state, tv.objId, newCell, weak);
            const res = allocArrayFromValues(
              ctx, state, instr, 'sp', info.joinedElems ? [info.joinedElems] : [], null, loc
            );
            return { state: res.state, value: res.ref };
          }
          case 'flat': {
            const depthArg = effectiveArgs[0];
            const depth = (depthArg && depthArg.kind === D.V.CONCRETE && typeof depthArg.value === 'number')
              ? Math.max(0, Math.trunc(depthArg.value))
              : 1;
            let exact = info.exactLen !== null;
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
                    visited.add(v.objId);
                    const si = inspectArrayCell(subCell);
                    if (si.exactLen !== null) {
                      const subVals = [];
                      for (let i = 0; i < si.exactLen; i++) {
                        subVals.push(hasOwn(si.fields, String(i)) ? si.fields[String(i)] : D.concrete(undefined, undefined, loc));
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
            if (exact) {
              const topVals = [];
              for (let i = 0; i < info.exactLen; i++) {
                topVals.push(hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc));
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
                let s = (sArg && typeof sArg.value === 'number') ? Math.trunc(sArg.value) : 0;
                let e = (eArg && typeof eArg.value === 'number') ? Math.trunc(eArg.value) : len;
                if (s < 0) s = Math.max(len + s, 0); else if (s > len) s = len;
                if (e < 0) e = Math.max(len + e, 0); else if (e > len) e = len;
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
            state = replaceHeapCell(state, tv.objId, newCell, weak);
            return { state, value: tv };
          }
          case 'sort': {
            const cmp = effectiveArgs[0];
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
              state = replaceHeapCell(state, tv.objId, newCell, weak);
              return { state, value: tv };
            }
            if (cmp && cmp.kind !== D.V.BOTTOM && info.joinedElems) {
              const r = await invokeCalleeValue(
                ctx, state, instr, cmp, D.concrete(undefined, undefined, loc),
                [info.joinedElems, info.joinedElems], loc
              );
              state = r.state;
            }
            if (info.joinedElems) {
              const nf = Object.create(null);
              for (const k in info.fields) nf[k] = info.fields[k];
              for (const k of info.numKeys) nf[String(k)] = info.joinedElems;
              const newCell = D.cellDeleteMeta(
                Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) })),
                'splitSource', 'splitSep'
              );
              state = replaceHeapCell(state, tv.objId, newCell, weak);
            }
            return { state, value: tv };
          }
          case 'copyWithin': {
            const nf = Object.create(null);
            for (const k in info.fields) nf[k] = info.fields[k];
            const tArg = effectiveArgs[0];
            const sArg = effectiveArgs[1];
            const eArg = effectiveArgs[2];
            if (info.exactLen !== null &&
                tArg && tArg.kind === D.V.CONCRETE && typeof tArg.value === 'number' &&
                (!sArg || (sArg.kind === D.V.CONCRETE && typeof sArg.value === 'number')) &&
                (!eArg || (eArg.kind === D.V.CONCRETE && (typeof eArg.value === 'number' || eArg.value === undefined)))) {
              const len = info.exactLen;
              let to = Math.trunc(tArg.value);
              let from = sArg ? Math.trunc(sArg.value) : 0;
              let fin = (eArg && typeof eArg.value === 'number') ? Math.trunc(eArg.value) : len;
              to = to < 0 ? Math.max(len + to, 0) : Math.min(to, len);
              from = from < 0 ? Math.max(len + from, 0) : Math.min(from, len);
              fin = fin < 0 ? Math.max(len + fin, 0) : Math.min(fin, len);
              const count = Math.min(fin - from, len - to);
              const snap = [];
              for (let i = 0; i < count; i++) {
                snap.push(hasOwn(info.fields, String(from + i))
                  ? info.fields[String(from + i)]
                  : D.concrete(undefined, undefined, loc));
              }
              for (let i = 0; i < count; i++) {
                const dstKey = String(to + i);
                nf[dstKey] = weak && hasOwn(nf, dstKey) ? D.join(nf[dstKey], snap[i]) : snap[i];
              }
            } else if (info.joinedElems) {
              for (const k of info.numKeys) {
                nf[String(k)] = D.join(nf[String(k)], info.joinedElems);
              }
            }
            const newCell = D.cellDeleteMeta(
              Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) })),
              'splitSource', 'splitSep'
            );
            state = replaceHeapCell(state, tv.objId, newCell, weak);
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
              return { state, value: D.concrete(undefined, undefined, loc) };
            }
            const isReverseFind = m === 'findLast' || m === 'findLastIndex';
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
              const step = isReverseFind ? -1 : 1;
              const iStart = isReverseFind ? info.exactLen - 1 : 0;
              const iEnd = isReverseFind ? -1 : info.exactLen;
              for (let i = iStart; i !== iEnd; i += step) {
                if (!hasOwn(info.fields, String(i))) continue;
                const elem = info.fields[String(i)];
                const r = await invokeCalleeValue(
                  ctx, state, instr, cb, cbThis,
                  [elem, D.concrete(i, 'number', loc), tv], loc
                );
                state = r.state;
                if (m === 'map') {
                  mapped[i] = r.value;
                } else if (m === 'flatMap') {
                  const rv = r.value;
                  if (rv && rv.kind === D.V.OBJECT && rv.objId) {
                    const subCell = D.overlayGet(state.heap, rv.objId);
                    if (subCell && isArrayCell(rv, subCell)) {
                      const subInfo = inspectArrayCell(subCell);
                      if (subInfo.exactLen !== null) {
                        for (let si = 0; si < subInfo.exactLen; si++) {
                          if (hasOwn(subInfo.fields, String(si))) flatMapped.push(subInfo.fields[String(si)]);
                        }
                      } else {
                        flatExact = false;
                        if (subInfo.joinedElems) flatMapped.push(subInfo.joinedElems);
                      }
                    } else if (subCell && subCell.kind === 'Proxy') {
                      const mat = await materializeProxyArray(ctx, state, instr, rv, loc);
                      if (mat && mat.revoked) {
                        return { state: mat.state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                      }
                      if (mat) {
                        state = mat.state;
                        if (!mat.exact) flatExact = false;
                        for (let mi = 0; mi < mat.items.length; mi++) flatMapped.push(mat.items[mi]);
                      } else {
                        flatMapped.push(rv);
                      }
                    } else {
                      flatMapped.push(rv);
                    }
                  } else {
                    flatMapped.push(rv);
                  }
                } else if (m === 'filter') {
                  const t = D.truthiness(r.value);
                  if (t === true) filtered.push(elem);
                  else if (t === null) { filterExact = false; filtered.push(elem); }
                } else if ((m === 'find' || m === 'findLast' || m === 'findIndex' || m === 'findLastIndex') && !foundDefinite) {
                  const candidate = (m === 'findIndex' || m === 'findLastIndex')
                    ? D.concrete(i, 'number', loc)
                    : elem;
                  const t = D.truthiness(r.value);
                  if (t === true) {
                    foundVal = foundVal ? D.join(foundVal, candidate) : candidate;
                    foundDefinite = true;
                  } else if (t === null) {
                    foundVal = foundVal ? D.join(foundVal, candidate) : candidate;
                  }
                } else if (m === 'some' || m === 'every') {
                  const t = D.truthiness(r.value);
                  if (t === true) boolAnyTrue = true;
                  else if (t === false) boolAllTrue = false;
                  else boolUnknown = true;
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
            // Imprecise-length array: invoke callback once on joined elements.
            if (info.joinedElems) {
              const r = await invokeCalleeValue(
                ctx, state, instr, cb, cbThis,
                [info.joinedElems, D.interval(0, Infinity, loc, undefined, true), tv], loc
              );
              state = r.state;
              if (m === 'forEach') return { state, value: D.concrete(undefined, undefined, loc) };
              if (m === 'map') {
                const res = allocArrayFromValues(ctx, state, instr, 'am', [r.value], null, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'flatMap') {
                let flatVal = r.value;
                if (flatVal && flatVal.kind === D.V.OBJECT && flatVal.objId) {
                  const subCell = D.overlayGet(state.heap, flatVal.objId);
                  if (subCell && isArrayCell(flatVal, subCell)) {
                    flatVal = inspectArrayCell(subCell).joinedElems || D.concrete(undefined, undefined, loc);
                  } else if (subCell && subCell.kind === 'Proxy') {
                    const mat = await materializeProxyArray(ctx, state, instr, flatVal, loc);
                    if (mat && mat.revoked) {
                      return { state: mat.state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                    }
                    if (mat) {
                      state = mat.state;
                      let j = null;
                      for (let mi = 0; mi < mat.items.length; mi++) j = j ? D.join(j, mat.items[mi], ctx.typeDB) : mat.items[mi];
                      flatVal = j || D.concrete(undefined, undefined, loc);
                    }
                  }
                }
                const res = allocArrayFromValues(ctx, state, instr, 'afm', [flatVal], null, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'filter') {
                const res = allocArrayFromValues(ctx, state, instr, 'afl', [info.joinedElems], null, loc);
                return { state: res.state, value: res.ref };
              }
              if (m === 'find' || m === 'findLast') {
                return { state, value: D.join(info.joinedElems, D.concrete(undefined, undefined, loc)) };
              }
              if (m === 'findIndex' || m === 'findLastIndex') {
                return { state, value: D.interval(-1, Infinity, loc, undefined, true) };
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
              return { state, value: hasInit ? effectiveArgs[1] : D.concrete(undefined, undefined, loc) };
            }
            if (info.exactLen !== null) {
              const isRight = m === 'reduceRight';
              const step = isRight ? -1 : 1;
              let acc = hasInit ? effectiveArgs[1] : null;
              let startIdx = isRight ? info.exactLen - 1 : 0;
              const endIdx = isRight ? -1 : info.exactLen;
              if (!hasInit) {
                while (startIdx !== endIdx && !hasOwn(info.fields, String(startIdx))) startIdx += step;
                if (startIdx === endIdx) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(String(startIdx))) {
                  state = markMayThrow(state);
                }
                acc = info.fields[String(startIdx)];
                startIdx += step;
              }
              for (let i = startIdx; i !== endIdx; i += step) {
                if (!hasOwn(info.fields, String(i))) continue;
                const r = await invokeCalleeValue(
                  ctx, state, instr, cb, D.concrete(undefined, undefined, loc),
                  [acc, info.fields[String(i)], D.concrete(i, 'number', loc), tv], loc
                );
                state = r.state;
                acc = r.value;
              }
              return { state, value: acc || D.concrete(undefined, undefined, loc) };
            }
            if (info.joinedElems) {
              const acc0 = hasInit ? effectiveArgs[1] : info.joinedElems;
              const idxVal = D.interval(0, Infinity, loc, undefined, true);
              let curAcc = acc0;
              let curState = state;
              let iter = 0;
              while (true) {
                const r = await invokeCalleeValue(
                  ctx, curState, instr, cb, D.concrete(undefined, undefined, loc),
                  [curAcc, info.joinedElems, idxVal, tv], loc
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
              return { state: curState, value: curAcc };
            }
            return { state, value: hasInit ? effectiveArgs[1] : D.concrete(undefined, undefined, loc) };
          }
          case 'includes':
          case 'indexOf':
          case 'lastIndexOf': {
            const searchVal = unwrapPromiseValue(effectiveArgs[0]);
            const fromArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
            const hasValidFrom = !fromArg ||
              (fromArg.kind === D.V.CONCRETE && (fromArg.value === undefined || typeof fromArg.value === 'number'));
            if (info.exactLen !== null && hasValidFrom) {
              const len = info.exactLen;
              const elems = [];
              let allConcretePrim = true;
              if (m === 'lastIndexOf') {
                let start = (fromArg && typeof fromArg.value === 'number') ? Math.trunc(fromArg.value) : (len - 1);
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
                let start = (fromArg && typeof fromArg.value === 'number') ? Math.trunc(fromArg.value) : 0;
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
            return {
              state,
              value: m === 'includes'
                ? D.opaque([], 'Boolean', loc)
                : D.interval(-1, Infinity, loc, undefined, true),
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
        } else if (v.kind === D.V.CONCRETE || v.kind === D.V.CLOSURE || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) {
          res = false;
        } else if (v.kind === D.V.OPAQUE && (v.typeName === 'Uint8Array' || v.typeName === 'DataView')) {
          res = true;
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
        const arg = unwrapPromiseValue(effectiveArgs[0]);
        if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.concrete(false, 'boolean', loc) };
        let threwRevoked = false;
        let sawNonRevoked = false;
        const isArrayVariant = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return D.concrete(false, 'boolean', loc);
          if (v.kind === D.V.KEY_LIST) { sawNonRevoked = true; return D.concrete(true, 'boolean', loc); }
          if (v.kind === D.V.OBJECT && v.objId) {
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
          if (v.kind === D.V.OPAQUE && v.typeName && v.typeName !== 'Array' && v.typeName !== 'Object') {
            if (v.typeName === 'String' || v.typeName === 'Boolean' ||
                v.typeName === 'Number' || v.typeName === 'Function' ||
                (ctx.typeDB && dbType(ctx.typeDB, v.typeName))) {
              return D.concrete(false, 'boolean', loc);
            }
          }
          return D.opaque([], 'Boolean', loc);
        };
        const vars = D.disjunctVariants(arg);
        let acc = null;
        for (let i = 0; i < vars.length; i++) {
          const r = isArrayVariant(vars[i]);
          if (r) acc = acc ? D.join(acc, r) : r;
        }
        if (threwRevoked && !sawNonRevoked) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (threwRevoked) state = markMayThrow(state);
        return { state, value: acc || D.opaque([], 'Boolean', loc) };
      }
      if (m === 'from' || (!isTypedArrayCtor && m === 'fromAsync')) {
        const isAsync = m === 'fromAsync';
        const iter = unwrapPromiseValue(effectiveArgs[0]);
        const mapFn = effectiveArgs[1];
        const mapThis = effectiveArgs[2] || D.concrete(undefined, undefined, loc);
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
          for (const iv of D.disjunctVariants(iter)) {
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
        if (mapFn && mapFn.kind !== D.V.BOTTOM && !(mapFn.kind === D.V.CONCRETE && mapFn.value == null)) {
          const mapped = [];
          for (let i = 0; i < elems.length; i++) {
            const idxVal = exact ? D.concrete(i, 'number', loc) : D.interval(0, Infinity, loc, undefined, true);
            const r = await invokeCalleeValue(ctx, state, instr, mapFn, mapThis, [elems[i], idxVal], loc);
            state = r.state;
            mapped.push(isAsync ? unwrapPromiseValue(r.value) : r.value);
          }
          elems = mapped;
        }
        if (isTypedArrayCtor) {
          return allocTypedArrayFromValues(
            ctx, state, instr, 'taf', tvBuiltin, TYPED_ARRAY_BPE[tvBuiltin], elems, exact, loc
          );
        }
        const res = allocArrayFromValues(ctx, state, instr, isAsync ? 'afa' : 'af', elems, exact ? elems.length : null, loc);
        return { state: res.state, value: isAsync ? wrapPromiseValue(res.ref, loc) : res.ref };
      }
    }
    return null;
  }

  async function handleOpaqueIter(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 10. Opaque / JSON-decoded array iteration methods (`forEach`, `map`, `filter`,
    //     `flatMap`, `find`, `findLast`, `findIndex`, `findLastIndex`, `some`, `every`,
    //     `reduce`, `reduceRight`) ---
    // When an array comes from `JSON.parse(h)`, `ev.data.items`, `response.json()`, or
    // an opaque parameter, walking its synchronous callback preserves:
    //   (a) sinks directly inside the callback (`items.forEach(x => el.innerHTML += x.name)`),
    //   (b) outer closure-boxed mutations (`items.forEach(x => { html += x.name; })`),
    //   (c) JSON-encoded array-element child symbols (`[0].name`) for exact JSON array PoCs,
    //   (d) sanitizer precision (`items.map(x => Number(x.id)).join(",")` yields 0 flows).
    if ((tv.kind === D.V.OPAQUE || tv.kind === D.V.TOP) &&
        (m === 'forEach' || m === 'map' || m === 'flatMap' || m === 'filter' ||
         m === 'find' || m === 'findLast' || m === 'findIndex' || m === 'findLastIndex' ||
         m === 'some' || m === 'every' || m === 'reduce' || m === 'reduceRight')) {
      const dbMethod = (ctx.typeDB && tv.typeName) ? TDB.lookupMethod(ctx.typeDB, tv.typeName, m) : null;
      const hasDedicatedCb = !!(dbMethod && Array.isArray(dbMethod.callbackArgs) && dbMethod.callbackArgs.length > 0);
      const cb = effectiveArgs[0];
      if (!hasDedicatedCb && cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
        let elem;
        if (tv.formula && tv.formula.symName && tv.labels && tv.labels.size > 0) {
          elem = propLookupForVariant(ctx, state, tv, {
            object: instr.thisArg, propName: '0', dest: instr.dest,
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
        const idxVal = D.interval(0, Infinity, loc, undefined, true);
        if (m === 'reduce' || m === 'reduceRight') {
          const hasInit = effectiveArgs.length >= 2;
          const acc0 = hasInit ? effectiveArgs[1] : elem;
          let curAcc = acc0;
          let curState = state;
          let firstRetVal = null;
          let iter = 0;
          while (true) {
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
          if (!curAcc.formula && firstRetVal && firstRetVal.formula &&
              firstRetVal.labels && firstRetVal.labels.size > 0) {
            curAcc = D.withFormula(curAcc, firstRetVal.formula);
          }
          return { state: curState, value: curAcc };
        }
        const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
        const r = await invokeCalleeValue(ctx, state, instr, cb, cbThis, [elem, idxVal, tv], loc);
        state = r.state;
        if (m === 'forEach') return { state, value: D.concrete(undefined, undefined, loc) };
        if (m === 'map') {
          const res = allocArrayFromValues(ctx, state, instr, 'oam', [r.value], null, loc);
          return { state: res.state, value: res.ref };
        }
        if (m === 'flatMap') {
          let flatVal = r.value;
          if (flatVal && flatVal.kind === D.V.OBJECT && flatVal.objId) {
            const subCell = D.overlayGet(state.heap, flatVal.objId);
            if (subCell && isArrayCell(flatVal, subCell)) {
              flatVal = inspectArrayCell(subCell).joinedElems || D.concrete(undefined, undefined, loc);
            } else if (subCell && subCell.kind === 'Proxy') {
              const mat = await materializeProxyArray(ctx, state, instr, flatVal, loc);
              if (mat && mat.revoked) {
                return { state: mat.state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (mat) {
                state = mat.state;
                let j = null;
                for (let mi = 0; mi < mat.items.length; mi++) j = j ? D.join(j, mat.items[mi], ctx.typeDB) : mat.items[mi];
                flatVal = j || D.concrete(undefined, undefined, loc);
              }
            }
          }
          const res = allocArrayFromValues(ctx, state, instr, 'oafm', [flatVal], null, loc);
          return { state: res.state, value: res.ref };
        }
        if (m === 'filter') {
          const res = allocArrayFromValues(ctx, state, instr, 'oafl', [elem], null, loc);
          return { state: res.state, value: res.ref };
        }
        if (m === 'find' || m === 'findLast') {
          return { state, value: D.join(elem, D.concrete(undefined, undefined, loc)) };
        }
        if (m === 'findIndex' || m === 'findLastIndex') {
          return { state, value: D.interval(-1, Infinity, loc, undefined, true) };
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }
    return null;
  }

  return {
    handleInstances,
    handleStatics,
    handleOpaqueIter,
  };
}

module.exports = { createArrayBuiltins };
