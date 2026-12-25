// transfer/builtins/core-clone.js — Structured-clone deep copy handler
// Strictly iterative, catch-free structuredClone implementation.

'use strict';

const D = require('../../domain.js');

function createCoreClone(deps, hooks) {
  const {
    hasOwn, writeHeapCell, invokeCalleeValue, siteObjId, markMayThrow,
  } = deps;
  const { isSymbolVal, callableOrNull } = hooks;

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

  return { deepCloneValue };
}

module.exports = { createCoreClone };
