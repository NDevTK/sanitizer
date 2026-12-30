// transfer/builtins/array-binary.js — Blob, ArrayBuffer, TypedArray, DataView, WeakRef & Error instance builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');

function createArrayBinaryBuiltins(deps, helpers) {
  const {
    ERROR_CTORS, hasOwn, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, formulaForValue, replaceHeapCell, writeHeapCell, invokeCalleeValue,
    siteObjId, markMayThrow, inspectArrayCell, isCallableValue,
  } = deps;
  const {
    toIntOrZero, normRelIndex, nonCallableKind,
  } = helpers;

  function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    if (tv.kind !== D.V.OBJECT || !tv.objId) return null;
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
      // ECMA-262 §25.1.5.3 / §7.3.23: SpeciesConstructor(O, %ArrayBuffer%).
      if (cell.fields && hasOwn(cell.fields, 'constructor')) {
        const cVal = unwrapPromiseValue(cell.fields.constructor);
        if (cVal && !(cVal.kind === D.V.CONCRETE && cVal.value === undefined) &&
            !(cVal.kind === D.V.OPAQUE && cVal.typeName === 'GlobalArrayBufferCtor')) {
          if (cVal.kind === D.V.CONCRETE || cVal.kind === D.V.INTERVAL || cVal.kind === D.V.STR_PATTERN) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (cVal.kind === D.V.OBJECT && cVal.objId) {
            const cCell = D.overlayGet(state.heap, cVal.objId);
            if (cCell && cCell.symbols && hasOwn(cCell.symbols, 'species')) {
              const sp = unwrapPromiseValue(cCell.symbols.species);
              if (sp && !(sp.kind === D.V.CONCRETE && (sp.value === undefined || sp.value === null))) {
                const isNonCtorSp = (sv) => {
                  if (!sv || sv.kind === D.V.BOTTOM) return true;
                  if (sv.kind === D.V.CONCRETE || sv.kind === D.V.INTERVAL || sv.kind === D.V.STR_PATTERN || sv.kind === D.V.BOUND_METHOD) return true;
                  if (sv.kind === D.V.OBJECT) {
                    if (sv.objId === 'builtin:Function.prototype') return true;
                    const sc = sv.objId ? D.overlayGet(state.heap, sv.objId) : null;
                    if (sc && sc.kind !== 'Proxy' && sc.kind !== 'Class' && !sc.ctorFnId && !D.cellMeta(sc, 'callable')) return true;
                  }
                  if (sv.kind === D.V.CLOSURE && sv.functionId && ctx && ctx.module) {
                    const fn = ctx.module.functions && ctx.module.functions.find(f => f.id === sv.functionId);
                    if (fn && (fn.isArrow || fn.isAsync || fn.isGenerator || fn.isMethod)) return true;
                  }
                  return false;
                };
                const spVars = D.disjunctVariants(sp);
                if (spVars.length > 0 && spVars.every(isNonCtorSp)) {
                  return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
              }
            }
          }
        }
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
        const finishTypedArrayMut = (st) => {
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
                return { state: st, threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
              }
              for (let i = 0; i < curLen; i++) {
                nf[String(i)] = i === idx
                  ? valArg
                  : (hasOwn(cell.fields, String(i)) ? cell.fields[String(i)] : (cellAny || D.concrete(0, 'number', loc)));
              }
            } else {
              st = markMayThrow(st);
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
            st = replaceHeapCell(st, tv.objId, D.cellPatchMaps(cell, updates), weak);
            if (allJoined) st = propagateToBackingBuffer(st, cell, tv.objId, allJoined);
            return { state: st, value: tv };
          }
          const newId = siteObjId(ctx, st, instr, 'tac');
          const abId = siteObjId(ctx, st, instr, 'tacab');
          const abObj = {
            kind: 'ArrayBuffer',
            fields: Object.freeze({ byteLength: nf.byteLength }),
            typeName: 'ArrayBuffer',
            origin: loc,
          };
          if (allJoined) {
            abObj.meta = Object.freeze({ any: allJoined, writer: D.concrete(newId, 'string', loc) });
          }
          st = writeHeapCell(st, abId, Object.freeze(abObj));
          nf.buffer = D.objectRef(abId, 'ArrayBuffer', loc, tv.labels);
          const newObj = {
            kind: 'TypedArray', fields: Object.freeze(nf), typeName: tv.typeName || 'Uint8Array', origin: loc,
          };
          if (outAny) newObj.meta = Object.freeze({ any: outAny });
          st = writeHeapCell(st, newId, Object.freeze(newObj));
          return { state: st, value: D.objectRef(newId, tv.typeName || 'Uint8Array', loc, tv.labels) };
        };
        if (m === 'sort' || m === 'toSorted') {
          const cmp = effectiveArgs[0];
          if (cmp && cmp.kind !== D.V.BOTTOM && !(cmp.kind === D.V.CONCRETE && cmp.value === undefined)) {
            const nck = nonCallableKind(ctx, state, cmp);
            if (nck === 'definite') {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (nck === 'may') state = markMayThrow(state);
            if (allJoined && isCallableValue(ctx, cmp)) {
              const r = invokeCalleeValue(ctx, state, instr, cmp, D.concrete(undefined, undefined, loc), [allJoined, allJoined], loc);
              if (r && typeof r.then === 'function') {
                return r.then((rr) => finishTypedArrayMut(rr.state));
              }
              state = r.state;
            }
          }
        }
        return finishTypedArrayMut(state);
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
    return null;
  }

  return {
    handle,
  };
}

module.exports = { createArrayBinaryBuiltins };
