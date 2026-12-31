// transfer/builtins/array-methods.js — Array structural & mutating instance builtins (push/pop/shift/unshift/join/concat/slice/splice/sort/flat/fill/copyWithin)
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const BOUNDS = require('../../bounds.js');
const { noteArrayLengthShrunk } = require('../primitives.js');

function createArrayMethods(deps, helpers) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, collectReachableHeapTaint, extractValueFormula,
    formulaForValue, propLookupForVariant, replaceHeapCell, coerceObjectToPrimitive, invokeCalleeValue,
    getSpreadTail, resolveProxyChain, markMayThrow, isArrayCell, inspectArrayCell,
    allocArrayFromValues,
  } = deps;
  const {
    toIntOrZero, normRelIndex, concreteToString, isSymbolValue, nonCallableKind,
    tryConcreteDefaultSort, readProxyProp, materializeProxyArray,
  } = helpers;

  // Classify whether `val` is definitely `undefined` ('yes'), definitely not
  // `undefined` ('no'), or ambiguous ('maybe') for ECMA-262 §23.1.3.30.1
  // `CompareArrayElements` (which sorts `undefined` to the end without calling
  // `comparefn`).
  function undefStatusOfVal(val) {
    if (!val || val.kind === D.V.BOTTOM) return 'maybe';
    const vs = D.disjunctVariants(val);
    if (!vs || vs.length === 0) return 'maybe';
    let sawYes = false;
    let sawNo = false;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.CONCRETE) {
        if (v.value === undefined) sawYes = true;
        else sawNo = true;
      } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
        for (let j = 0; j < v.values.length; j++) {
          if (v.values[j] === undefined) sawYes = true;
          else sawNo = true;
        }
      } else if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
          v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST) {
        sawNo = true;
      } else if (v.kind === D.V.OPAQUE) {
        if (v.typeName && v.typeName !== 'Undefined' && v.typeName !== 'undefined' &&
            !(v.typeNames && (v.typeNames.has('Undefined') || v.typeNames.has('undefined')))) {
          sawNo = true;
        } else {
          return 'maybe';
        }
      } else {
        return 'maybe';
      }
      if (sawYes && sawNo) return 'maybe';
    }
    if (sawYes) return 'yes';
    if (sawNo) return 'no';
    return 'maybe';
  }

  // ECMA-262 §23.1.3.30 / §23.1.3.34 exact iterative bottom-up stable merge sort
  // for dense exact arrays (`<= BOUNDS.MAX_EXACT_LOOP_ITERATIONS`) with a
  // user-supplied `comparefn`. Succeeds only when every comparator invocation is
  // heap-pure, side-output-free, non-throwing, path-preserving, and returns a
  // concrete coercible number; otherwise aborts cleanly (`return null`) so the
  // caller falls back to the sound joined-element comparator path.
  async function tryExactCompareSort(ctx, state, instr, info, cell, cmp, loc, isToSorted, mutWeak) {
    if (!cmp || cmp.kind === D.V.BOTTOM || (cmp.kind === D.V.CONCRETE && cmp.value === undefined)) {
      return null;
    }
    if (info.exactLen === null || info.exactLen > BOUNDS.MAX_EXACT_LOOP_ITERATIONS) return null;
    if (cell.maybeAbsentFields && cell.maybeAbsentFields.size > 0) return null;
    if (cell.isSummary || cell.getters || cell.setters ||
        D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened')) {
      return null;
    }
    if (!isToSorted && (mutWeak || cell.frozen || cell.sealed ||
        (cell.nonWritable && cell.nonWritable.size > 0))) {
      return null;
    }
    const definedItems = [];
    const undefItems = [];
    const holeItems = [];
    for (let i = 0; i < info.exactLen; i++) {
      const k = String(i);
      if (!hasOwn(info.fields, k)) {
        if (isToSorted) {
          undefItems.push({ hole: false, val: D.concrete(undefined, undefined, loc) });
        } else {
          holeItems.push({ hole: true, val: D.concrete(undefined, undefined, loc) });
        }
        continue;
      }
      const v = info.fields[k];
      const uStat = undefStatusOfVal(v);
      if (uStat === 'maybe') return null;
      if (uStat === 'yes') {
        undefItems.push({ hole: false, val: v });
      } else {
        definedItems.push({ hole: false, val: v });
      }
    }
    const n = definedItems.length;
    if (n <= 1) {
      return { state, items: definedItems.concat(undefItems, holeItems) };
    }
    let curState = state;
    let src = definedItems;
    let dst = new Array(n);
    const undefThis = D.concrete(undefined, undefined, loc);
    for (let width = 1; width < n; width *= 2) {
      for (let left = 0; left < n; left += 2 * width) {
        const mid = Math.min(left + width, n);
        const right = Math.min(left + 2 * width, n);
        let i = left;
        let j = mid;
        let k = left;
        while (i < mid && j < right) {
          if (ctx && ctx.budget && ctx.budget.exceeded) return null;
          const preRawHeap = D.overlayWithoutReadLog(curState.heap);
          const preThrows = curState.throws;
          const prePath = curState.path;
          const preFlows = (ctx && ctx.epochs && ctx.epochs.flowEmit) || 0;
          const preCbs = (ctx && ctx.events && ctx.events.registeredCallbacks) ? ctx.events.registeredCallbacks.length : 0;
          const preDomMut = (ctx && ctx.domMutations) ? ctx.domMutations.length : 0;
          const preEsc = (ctx && ctx.taintEscapes) ? ctx.taintEscapes.length : 0;
          const preIh = (ctx && ctx.innerHtmlAssignments) ? ctx.innerHtmlAssignments.length : 0;
          const preMut = (ctx && ctx.epochs && ctx.epochs.mutCount) || 0;
          const r = await invokeCalleeValue(
            ctx, curState, instr, cmp, undefThis, [src[i].val, src[j].val], loc
          );
          if (!r || r.sliced || (ctx && ctx.step && ctx.step.instrSliced)) {
            return { sliced: true, state: r ? r.state : curState };
          }
          const postState = r.state;
          if (!postState || postState.path !== prePath) return null;
          const postThrows = postState.throws;
          if (postThrows !== preThrows &&
              (!!(postThrows && postThrows.definite) !== !!(preThrows && preThrows.definite) ||
               !!(postThrows && postThrows.may) !== !!(preThrows && preThrows.may) ||
               (postThrows ? postThrows.pending : null) !== (preThrows ? preThrows.pending : null))) {
            return null;
          }
          const postRawHeap = D.overlayWithoutReadLog(postState.heap);
          if (postRawHeap !== preRawHeap) {
            const delta = D.overlaysDelta(preRawHeap, postRawHeap);
            if (delta && delta.keys && delta.keys.size > 0) return null;
          }
          const sideChanged =
            ((ctx && ctx.epochs && ctx.epochs.flowEmit) || 0) !== preFlows ||
            ((ctx && ctx.events && ctx.events.registeredCallbacks) ? ctx.events.registeredCallbacks.length : 0) !== preCbs ||
            ((ctx && ctx.domMutations) ? ctx.domMutations.length : 0) !== preDomMut ||
            ((ctx && ctx.taintEscapes) ? ctx.taintEscapes.length : 0) !== preEsc ||
            ((ctx && ctx.innerHtmlAssignments) ? ctx.innerHtmlAssignments.length : 0) !== preIh ||
            ((ctx && ctx.epochs && ctx.epochs.mutCount) || 0) !== preMut;
          if (sideChanged) return null;
          const rv = unwrapPromiseValue(r.value);
          if (!rv || rv.kind !== D.V.CONCRETE ||
              typeof rv.value === 'symbol' || typeof rv.value === 'bigint') {
            return null;
          }
          const num = Number(rv.value);
          curState = postState;
          // ECMA-262 §23.1.3.30.1: NaN -> +0 (stable: left precedes right).
          if (Number.isNaN(num) || num <= 0) {
            dst[k++] = src[i++];
          } else {
            dst[k++] = src[j++];
          }
        }
        while (i < mid) dst[k++] = src[i++];
        while (j < right) dst[k++] = src[j++];
      }
      const tmp = src;
      src = dst;
      dst = tmp;
    }
    return { state: curState, items: src.concat(undefItems, holeItems) };
  }

  function extractArrayLenBounds(fl) {
    let oldLo = 0;
    let oldHi = Infinity;
    if (!fl || fl.kind === D.V.BOTTOM) return { lo: oldLo, hi: oldHi };
    const lVars = D.disjunctVariants(fl);
    let minL = Infinity;
    let maxL = -1;
    let allBounded = lVars.length > 0;
    for (let vi = 0; vi < lVars.length; vi++) {
      const lv = lVars[vi];
      if (!lv || lv.kind === D.V.BOTTOM) continue;
      if (lv.kind === D.V.CONCRETE && typeof lv.value === 'number' && Number.isFinite(lv.value) && lv.value >= 0) {
        if (lv.value < minL) minL = lv.value;
        if (lv.value > maxL) maxL = lv.value;
      } else if (lv.kind === D.V.INTERVAL && typeof lv.lo === 'number' && Number.isFinite(lv.lo) && lv.lo >= 0) {
        if (lv.lo < minL) minL = lv.lo;
        const vHi = (typeof lv.hi === 'number' && lv.hi >= lv.lo) ? lv.hi : Infinity;
        if (vHi > maxL) maxL = vHi;
      } else if (lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0) {
        for (let oi = 0; oi < lv.values.length; oi++) {
          const ov = lv.values[oi];
          if (typeof ov !== 'number' || !Number.isFinite(ov) || ov < 0) { allBounded = false; break; }
          if (ov < minL) minL = ov;
          if (ov > maxL) maxL = ov;
        }
        if (!allBounded) break;
      } else {
        allBounded = false;
        break;
      }
    }
    if (allBounded && minL !== Infinity && maxL >= minL) {
      oldLo = minL;
      oldHi = maxL;
    }
    return { lo: oldLo, hi: oldHi };
  }

  function handle(ctx, state, instr, tv, cell, info, effectiveArgs, loc, weak, mutWeak, m) {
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
        const stPush = getSpreadTail(effectiveArgs);
        let nextPushMA = null;
        if (info.exactLen !== null && (!stPush || stPush.exactMaxLen != null)) {
          const maxPush = stPush ? stPush.exactMaxLen : effectiveArgs.length;
          const minPush = stPush ? stPush.minLen : effectiveArgs.length;
          for (let i = 0; i < maxPush && i < effectiveArgs.length; i++) {
            nf[String(info.exactLen + i)] = effectiveArgs[i];
          }
          if (minPush < maxPush) {
            nextPushMA = cell.maybeAbsentFields ? new Set(cell.maybeAbsentFields) : new Set();
            for (let i = minPush; i < maxPush; i++) nextPushMA.add(String(info.exactLen + i));
            retLen = D.interval(info.exactLen + minPush, info.exactLen + maxPush, loc, undefined, true);
          } else {
            retLen = D.concrete(info.exactLen + maxPush, 'number', loc);
          }
        } else {
          const k = effectiveArgs.length;
          const minK = stPush ? stPush.minLen : k;
          const maxK = stPush ? (stPush.exactMaxLen != null ? stPush.exactMaxLen : Infinity) : k;
          // ECMA-262 §23.1.3.23: compute sound [oldLo, oldHi] across Concrete,
          // Interval, OneOf, and Disjunct non-negative numeric lengths so
          // `push` only mutates indices in `[oldLo, oldHi + maxK - 1]`.
          const { lo: oldLo, hi: oldHi } = extractArrayLenBounds(info.fields.length);
          // `push(v0, ..., v_{k-1})` writes ONLY to indices `>= oldLo` and never
          // overwrites or copies lower-index elements (`< oldLo`) into `meta.any`.
          let pushedVal = null;
          for (let i = 0; i < k; i++) {
            pushedVal = pushedVal ? D.join(pushedVal, effectiveArgs[i], ctx.typeDB) : effectiveArgs[i];
          }
          if (stPush && stPush.exactMaxLen == null && stPush.tail) {
            pushedVal = pushedVal ? D.join(pushedVal, stPush.tail, ctx.typeDB) : stPush.tail;
          }
          if (pushedVal) {
            const maxWritten = oldHi + maxK - 1;
            for (const fk in nf) {
              if (fk === 'length') continue;
              if (/^(?:0|[1-9]\d*)$/.test(fk)) {
                const idx = Number(fk);
                if (idx >= oldLo && idx <= maxWritten && idx < 0xffffffff) {
                  nf[fk] = D.join(nf[fk], pushedVal, ctx.typeDB);
                }
              }
            }
            if (oldLo === 0 && !hasOwn(nf, '0')) nf['0'] = pushedVal;
          }
          const newLo = (oldHi === Infinity && D.cellMeta(cell, 'widened'))
            ? (oldLo >= 1 ? oldLo : (minK > 0 ? 1 : 0))
            : (oldLo + minK);
          retLen = D.interval(newLo, oldHi + maxK, loc, undefined, true);
          if (!nextMeta) nextMeta = Object.create(null);
          if (pushedVal) {
            nextMeta.any = nextMeta.any ? D.join(nextMeta.any, pushedVal, ctx.typeDB) : pushedVal;
            if (oldHi === Infinity && D.cellMeta(cell, 'widened')) {
              D.noteArrayPushWrite(state.heap, tv.objId, oldLo, pushedVal, D.join, ctx.typeDB);
            }
          }
          nextMeta.widened = D.concrete(true, 'boolean', loc);
        }
        nf.length = retLen;
        const cellBase = Object.assign({}, cell, {
          kind: 'Array',
          fields: Object.freeze(nf),
          typeName: 'Array',
          origin: cell.origin,
        });
        if (nextPushMA) cellBase.maybeAbsentFields = D.freezeSet(nextPushMA);
        if (nextMeta) cellBase.meta = Object.freeze(nextMeta);
        else delete cellBase.meta;
        const newCell = Object.freeze(cellBase);
        const preDynIdx = state.dynIdx;
        let nextSt = replaceHeapCell(state, tv.objId, newCell, mutWeak);
        // ECMA-262 §23.1.3.23: non-spread `push(v0, ..., v_{k-1})` with `k >= 1`
        // on an ordinary extensible Array guarantees `arr[arr.length - 1] === v_{k-1}`.
        const hasSpreadPush = !!stPush ||
          !!(instr && instr.spreadIndices && instr.spreadIndices.length > 0);
        if (!hasSpreadPush && effectiveArgs.length >= 1) {
          const lastPushed = effectiveArgs[effectiveArgs.length - 1];
          const storedCell = nextSt.heap ? D.overlayGetRaw(nextSt.heap, tv.objId) : null;
          if (lastPushed && lastPushed.kind !== D.V.BOTTOM &&
              D.isSafeArrayTailCell(nextSt.heap, storedCell, tv.objId)) {
            if (instr && typeof instr.thisArg === 'string') {
              nextSt = D.setDenseTail(nextSt, 'r:' + instr.thisArg, lastPushed, [tv.objId], [instr.thisArg]);
              if (preDynIdx) {
                let protoMayHaveArrIdx = null;
                const checkProtoArrIdx = () => {
                  if (protoMayHaveArrIdx !== null) return protoMayHaveArrIdx;
                  const protos = ['builtin:Array.prototype', 'builtin:Object.prototype'];
                  for (let pi = 0; pi < protos.length; pi++) {
                    const pc = nextSt.heap ? D.overlayGet(nextSt.heap, protos[pi]) : null;
                    if (!pc) continue;
                    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'opaqueSource')) {
                      protoMayHaveArrIdx = true;
                      return true;
                    }
                    if (D.cellMeta(pc, 'computedWrite')) {
                      const cwk = D.cellMeta(pc, 'computedWriteKey');
                      if (!cwk || D.disjunctVariants(cwk).some(kv => {
                        if (!kv || kv.kind === D.V.BOTTOM) return false;
                        if (kv.kind === D.V.CONCRETE) {
                          const s = String(kv.value);
                          return /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295;
                        }
                        if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
                          return kv.values.some(x => {
                            const s = String(x);
                            return /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295;
                          });
                        }
                        if (kv.kind === D.V.OPAQUE && (kv.typeName === 'Boolean' || kv.typeName === 'Symbol')) return false;
                        return true;
                      })) {
                        protoMayHaveArrIdx = true;
                        return true;
                      }
                    }
                    if (pc.fields) {
                      for (const fk in pc.fields) {
                        if (/^(?:0|[1-9]\d*)$/.test(fk) && Number(fk) < 4294967295) {
                          protoMayHaveArrIdx = true;
                          return true;
                        }
                      }
                    }
                  }
                  protoMayHaveArrIdx = false;
                  return false;
                };
                for (const dk in preDynIdx) {
                  const preDe = preDynIdx[dk];
                  if (!preDe || preDe.partial) continue;
                  if (preDe.aliasReg !== instr.thisArg &&
                      (!Array.isArray(preDe.sameValRegs) || preDe.sameValRegs.indexOf(instr.thisArg) === -1)) {
                    continue;
                  }
                  if (preDe.cells && preDe.cells.indexOf(tv.objId) !== -1) continue;
                  let de = (nextSt.dynIdx && hasOwn(nextSt.dynIdx, dk) && !nextSt.dynIdx[dk].partial)
                    ? nextSt.dynIdx[dk]
                    : null;
                  if (!de) {
                    // ECMA-262 §23.1.3.23 + §10.4.2.4: `tv` is a safe ordinary
                    // Array whose pre-push own indices were strictly `< oldLen`.
                    // `push(v0..v_{k-1})` only writes `[oldLen..oldLen+k-1]` and
                    // `length` (a Number, never equal to `tv`). Even when `tv`
                    // lies on `obj`'s prototype chain, `obj[key]` can only stay
                    // `preDe.val` or (if `Object.prototype`/`Array.prototype`
                    // carries an array-index property holding `tv`) become one
                    // of the pushed arguments.
                    const mayShadow = checkProtoArrIdx();
                    const pushedJoin = effectiveArgs.length === 1
                      ? lastPushed
                      : D.joinMany(effectiveArgs, ctx.typeDB);
                    const restoredVal = mayShadow
                      ? D.join(preDe.val, pushedJoin, ctx.typeDB)
                      : preDe.val;
                    const restoredEntry = {
                      val: restoredVal,
                      objIds: preDe.objIds,
                      coveredObjIds: preDe.coveredObjIds,
                      partial: false,
                      regs: preDe.regs,
                      cells: preDe.cells,
                      aliasReg: mayShadow ? null : preDe.aliasReg,
                      sameValRegs: mayShadow ? null : preDe.sameValRegs,
                    };
                    nextSt = D.setDynIdx(nextSt, dk, restoredEntry);
                    de = nextSt.dynIdx && nextSt.dynIdx[dk];
                  }
                  if (!de || de.partial) continue;
                  let safeWatch = true;
                  const wIds = [tv.objId];
                  if (de.objIds) {
                    for (let oi = 0; oi < de.objIds.length; oi++) {
                      const oid = de.objIds[oi];
                      if (typeof oid !== 'string' || oid.startsWith('@')) { safeWatch = false; break; }
                      wIds.push(oid);
                    }
                  }
                  if (!safeWatch) continue;
                  if (de.cells) {
                    for (let ci = 0; ci < de.cells.length; ci++) wIds.push(de.cells[ci]);
                  }
                  nextSt = D.setDenseTail(nextSt, 'd:' + dk, lastPushed, wIds, de.regs || []);
                }
              }
            }
          }
        }
        return { state: nextSt, value: retLen };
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
        const flShift = info.fields.length;
        let oldShiftLo = 0;
        let nextShiftLo = 0;
        let nextShiftHi = Infinity;
        if (flShift && flShift.kind === D.V.INTERVAL && typeof flShift.lo === 'number') {
          oldShiftLo = Math.max(0, flShift.lo);
          nextShiftLo = Math.max(0, flShift.lo - 1);
          nextShiftHi = (!mutWeak && typeof flShift.hi === 'number' && Number.isFinite(flShift.hi))
            ? Math.max(0, flShift.hi - 1) : flShift.hi;
        }
        let shifted;
        if (hasOwn(info.fields, '0') &&
            !D.cellMeta(cell, 'computedWrite') &&
            !D.cellMeta(cell, 'opaqueSource') &&
            !D.cellMeta(cell, 'widened')) {
          const ma0 = !!(cell.maybeAbsentFields && cell.maybeAbsentFields.has('0'));
          const cellAny = D.cellMeta(cell, 'any');
          if (!ma0) {
            shifted = oldShiftLo >= 1
              ? info.fields['0']
              : D.join(info.fields['0'], D.concrete(undefined, undefined, loc), ctx.typeDB);
          } else if (cellAny && cellAny.kind !== D.V.BOTTOM) {
            shifted = D.joinMany([info.fields['0'], cellAny, D.concrete(undefined, undefined, loc)], ctx.typeDB);
          } else {
            shifted = D.join(info.fields['0'], D.concrete(undefined, undefined, loc), ctx.typeDB);
          }
        } else {
          shifted = info.joinedElems
            ? D.join(info.joinedElems, D.concrete(undefined, undefined, loc), ctx.typeDB)
            : D.concrete(undefined, undefined, loc);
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
        const stUnshift = getSpreadTail(effectiveArgs);
        const kShift = effectiveArgs.length;
        let retLen;
        let nextMeta = cell.meta ? Object.assign(Object.create(null), cell.meta) : null;
        if (nextMeta) {
          delete nextMeta.splitSource;
          delete nextMeta.splitSep;
          if (Object.keys(nextMeta).length === 0) nextMeta = null;
        }
        let handledUnshift = false;
        if (!stUnshift && info.exactLen !== null) {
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
        } else if (!stUnshift && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'opaqueSource')) {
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
          if (kShift === 0 && !stUnshift) {
            return {
              state,
              value: info.fields.length || D.interval(0, Infinity, loc, undefined, true),
            };
          }
          const { lo: oldLo, hi: oldHi } = extractArrayLenBounds(info.fields.length);
          const nextUnshiftMA = new Set();
          if (!mutWeak && !stUnshift) {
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
            if (stUnshift && stUnshift.exactMaxLen == null && stUnshift.tail) {
              acc = acc ? D.join(acc, stUnshift.tail) : stUnshift.tail;
            }
            if (acc) {
              nf['0'] = acc;
              if (oldLo === 0 && (!stUnshift || stUnshift.minLen === 0)) nextUnshiftMA.add('0');
            }
            const minShift = stUnshift ? stUnshift.minLen : 0;
            const maxShift = (!mutWeak && stUnshift && stUnshift.exactMaxLen != null) ? stUnshift.exactMaxLen : Infinity;
            retLen = D.interval(oldLo + minShift, oldHi + maxShift, loc, undefined, true);
          }
          let anyAcc = info.joinedElems || null;
          for (let i = 0; i < kShift; i++) {
            anyAcc = anyAcc ? D.join(anyAcc, effectiveArgs[i]) : effectiveArgs[i];
          }
          if (stUnshift && stUnshift.exactMaxLen == null && stUnshift.tail) {
            anyAcc = anyAcc ? D.join(anyAcc, stUnshift.tail) : stUnshift.tail;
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
        return (async () => {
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
            const convCell = D.overlayGet(conv.state.heap, conv.ref.objId);
            return await handle(ctx, conv.state, instr, conv.ref, convCell, inspectArrayCell(convCell), effectiveArgs, loc, weak, weak, m);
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
        const isExactSingleSplit = info.exactLen === 1 && info.numKeys.length === 1 && hasOwn(info.fields, '0');
        let isAllConcreteExactSplit = false;
        if (info.exactLen !== null && info.numKeys.length === info.exactLen && sepConcInfo) {
          isAllConcreteExactSplit = true;
          for (let ci = 0; ci < info.exactLen; ci++) {
            const ev = info.fields[String(ci)];
            if (!ev || ev.kind !== D.V.CONCRETE) { isAllConcreteExactSplit = false; break; }
          }
        }
        if (splitSrc && splitSep && !isAllConcreteExactSplit && !isExactSingleSplit &&
            splitSep.kind === D.V.CONCRETE &&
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
        const computeFinalSan = () => {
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
          return TF.joinFacts(ctx.typeDB, joinParts, sepVal, exactJoin);
        };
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
            if (labels.size > 0) {
              const finalSan = computeFinalSan();
              if (finalSan) out = D.withSanitizedFor(out, finalSan);
            }
            return { state, value: out };
          }
        }
        // Sanitizer facts of the joined string (src/taint-facts.js): an
        // exact array is a concatenation in program order; otherwise the
        // number of pieces (and separators) is attacker-influenced.
        const finalSan = computeFinalSan();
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
        // HTML Infra §4.5 / ECMA-262 §23.1.3.15: joining elements whose
        // ASCII-whitespace token sets are all bounded using a non-empty pure
        // ASCII-whitespace separator (e.g. `arr.join(" ")`) cannot create new
        // tokens, so the result's token set is bounded by the union of element
        // token sets (`null`/`undefined`/holes stringify to `""`).
        if (sepConcInfo && /^[ \t\n\f\r]+$/.test(sepConcInfo.str)) {
          const widenedNoAny = !!(D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any'));
          const mayHaveHoles = !!(D.cellMeta(cell, 'hasHoles') ||
            (info.exactLen !== null && info.numKeys.length < info.exactLen) ||
            (info.exactLen === null && !D.cellMeta(cell, 'any')));
          const arrayProtoTampered = !!(ctx.tamper && ctx.tamper.protoNames && ctx.tamper.protoNames.has('Array'));
          if (!widenedNoAny && !(mayHaveHoles && arrayProtoTampered)) {
            let joinedDt = D.EMPTY_DOM_TOKENS;
            let allBounded = true;
            if (info.exactLen !== null) {
              for (let i = 0; i < info.exactLen; i++) {
                const ev = info.fields[String(i)];
                if (ev === undefined) continue;
                const dt = D.domTokensFromValue(ev, true);
                if (!dt) { allBounded = false; break; }
                joinedDt = D.mergeDomTokens(joinedDt, dt);
              }
            } else {
              for (let i = 0; i < info.elemVals.length; i++) {
                const dt = D.domTokensFromValue(info.elemVals[i], true);
                if (!dt) { allBounded = false; break; }
                joinedDt = D.mergeDomTokens(joinedDt, dt);
              }
              if (allBounded && widenedCoerced) {
                const dt = D.domTokensFromValue(widenedCoerced, true);
                if (!dt) allBounded = false;
                else joinedDt = D.mergeDomTokens(joinedDt, dt);
              }
            }
            if (allBounded && joinedDt) {
              out = Object.freeze(Object.assign({}, out, { domTokens: joinedDt }));
            }
          }
        }
        if (finalSan) out = D.withSanitizedFor(out, finalSan);
        return { state, value: out };
        })();
      }
      case 'concat': {
        return (async () => {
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
        let thisLo = 0;
        let thisHi = Infinity;
        const prefixElems = [];
        let thisTailAny = null;
        if (thisSpread.defined && thisSpread.truth === false) {
          exact = true;
          thisLo = 1;
          thisHi = 1;
          outElems.push(tv);
          prefixElems.push(tv);
        } else if (thisSpread.defined && thisSpread.truth === null) {
          exact = false;
          thisLo = 0;
          thisHi = Infinity;
          outElems.push(tv);
          if (info.joinedElems) outElems.push(info.joinedElems);
          thisTailAny = info.joinedElems ? D.join(tv, info.joinedElems, ctx.typeDB) : tv;
        } else if (exact && info.exactLen !== null) {
          thisLo = info.exactLen;
          thisHi = info.exactLen;
          let prefixOpen = true;
          for (let i = 0; i < info.exactLen; i++) {
            const k = String(i);
            const hasK = hasOwn(info.fields, k);
            const valK = hasK ? info.fields[k] : undefined;
            outElems.push(valK);
            if (prefixOpen && hasK && !(cell.maybeAbsentFields && cell.maybeAbsentFields.has(k))) {
              prefixElems.push(valK);
            } else {
              prefixOpen = false;
              if (valK !== undefined) {
                thisTailAny = thisTailAny ? D.join(thisTailAny, valK, ctx.typeDB) : valK;
              }
            }
          }
        } else {
          exact = false;
          const tb = extractArrayLenBounds(info.fields.length);
          thisLo = tb.lo;
          thisHi = tb.hi;
          for (let i = 0; i < thisLo; i++) {
            const k = String(i);
            if (!hasOwn(info.fields, k) || (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k))) break;
            prefixElems.push(info.fields[k]);
          }
          const baseAny = D.cellMeta(cell, 'any');
          if (baseAny && baseAny.kind !== D.V.BOTTOM) thisTailAny = baseAny;
          for (const fk in info.fields) {
            if (fk === 'length') continue;
            if (/^(?:0|[1-9]\d*)$/.test(fk)) {
              const idx = Number(fk);
              if (idx >= prefixElems.length && idx < 0xffffffff) {
                const fv = info.fields[fk];
                if (fv && fv.kind !== D.V.BOTTOM) {
                  thisTailAny = thisTailAny ? D.join(thisTailAny, fv, ctx.typeDB) : fv;
                }
              }
            }
          }
          if (info.joinedElems) outElems.push(info.joinedElems);
        }
        const argElems = [];
        let argMinLen = 0;
        let argMaxLen = 0;
        const pushArgElem = (v) => {
          outElems.push(v);
          if (v !== undefined) argElems.push(v);
        };
        const appendConcatVariant = async (arg, isMultiVariant) => {
          if (isMultiVariant) exact = false;
          if (arg && arg.kind === D.V.OBJECT && arg.objId) {
            const ac = D.overlayGet(state.heap, arg.objId);
            const sp = await readIsConcatSpreadable(arg, ac);
            if (sp.revoked) return { revoked: true, minL: 0, maxL: Infinity };
            if (sp.defined && sp.truth === false) {
              pushArgElem(arg);
              return { revoked: false, minL: 1, maxL: 1 };
            }
            const maybeNoSpread = sp.defined && sp.truth === null;
            if (maybeNoSpread) {
              exact = false;
              pushArgElem(arg);
            }
            if (isArrayCell(arg, ac)) {
              const ai = inspectArrayCell(ac);
              if (exact && ai.exactLen !== null) {
                for (let i = 0; i < ai.exactLen; i++) {
                  pushArgElem(hasOwn(ai.fields, String(i)) ? ai.fields[String(i)] : undefined);
                }
                return { revoked: false, minL: maybeNoSpread ? Math.min(1, ai.exactLen) : ai.exactLen, maxL: maybeNoSpread ? Math.max(1, ai.exactLen) : ai.exactLen };
              } else {
                exact = false;
                if (ai.joinedElems) pushArgElem(ai.joinedElems);
                const ab = ai.exactLen !== null ? { lo: ai.exactLen, hi: ai.exactLen } : extractArrayLenBounds(ai.fields.length);
                return { revoked: false, minL: maybeNoSpread ? Math.min(1, ab.lo) : ab.lo, maxL: maybeNoSpread ? Math.max(1, ab.hi) : ab.hi };
              }
            }
            if (ac && ac.kind === 'Proxy') {
              const mat = await materializeProxyArray(ctx, state, instr, arg, loc);
              if (mat && mat.revoked) {
                state = mat.state;
                return { revoked: true, minL: 0, maxL: Infinity };
              }
              if (mat) {
                state = mat.state;
                if (!mat.exact) exact = false;
                for (let mi = 0; mi < mat.items.length; mi++) pushArgElem(mat.items[mi]);
                return { revoked: false, minL: mat.exact ? mat.items.length : 0, maxL: mat.exact ? mat.items.length : Infinity };
              }
            }
            if (sp.defined && (sp.truth === true || sp.truth === null)) {
              if (ac && ac.kind === 'Proxy') {
                const lr = await readProxyProp(ctx, state, instr, arg, 'length', loc);
                state = lr.state;
                if (lr.revoked) return { revoked: true, minL: 0, maxL: Infinity };
                if (lr.value && lr.value.kind === D.V.CONCRETE && typeof lr.value.value === 'number' &&
                    Number.isInteger(lr.value.value) && lr.value.value >= 0) {
                  for (let i = 0; i < lr.value.value; i++) {
                    const er = await readProxyProp(ctx, state, instr, arg, String(i), loc);
                    state = er.state;
                    if (er.revoked) return { revoked: true, minL: 0, maxL: Infinity };
                    pushArgElem(er.value);
                  }
                  return { revoked: false, minL: maybeNoSpread ? Math.min(1, lr.value.value) : lr.value.value, maxL: maybeNoSpread ? Math.max(1, lr.value.value) : lr.value.value };
                }
              } else if (ac && ac.fields) {
                const lv = ac.fields.length;
                if (lv && lv.kind === D.V.CONCRETE && typeof lv.value === 'number' &&
                    Number.isInteger(lv.value) && lv.value >= 0) {
                  for (let i = 0; i < lv.value; i++) {
                    const k = String(i);
                    pushArgElem(hasOwn(ac.fields, k) ? ac.fields[k] : undefined);
                  }
                  return { revoked: false, minL: maybeNoSpread ? Math.min(1, lv.value) : lv.value, maxL: maybeNoSpread ? Math.max(1, lv.value) : lv.value };
                }
                exact = false;
                for (const k in ac.fields) {
                  if (/^\d+$/.test(k)) pushArgElem(ac.fields[k]);
                }
                return { revoked: false, minL: 0, maxL: Infinity };
              }
            }
          }
          pushArgElem(arg);
          return { revoked: false, minL: 1, maxL: 1 };
        };
        for (const rawArg of effectiveArgs) {
          const argVars = D.disjunctVariants(rawArg);
          if (argVars.length === 0) {
            pushArgElem(rawArg);
            argMinLen += 1;
            argMaxLen += 1;
            continue;
          }
          let vMin = Infinity;
          let vMax = 0;
          for (let vi = 0; vi < argVars.length; vi++) {
            const ar = await appendConcatVariant(argVars[vi], argVars.length > 1);
            if (ar.revoked) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (ar.minL < vMin) vMin = ar.minL;
            if (ar.maxL > vMax) vMax = ar.maxL;
          }
          if (vMin !== Infinity) argMinLen += vMin;
          argMaxLen = (argMaxLen === Infinity || vMax === Infinity) ? Infinity : (argMaxLen + vMax);
        }
        if (!exact) {
          if (prefixElems.length > 0) {
            let tailAny = thisTailAny;
            for (let i = 0; i < argElems.length; i++) {
              const v = argElems[i];
              if (v === undefined || v.kind === D.V.BOTTOM) continue;
              tailAny = tailAny ? D.join(tailAny, v, ctx.typeDB) : v;
            }
            const resHi = (thisHi === Infinity || argMaxLen === Infinity) ? Infinity : (thisHi + argMaxLen);
            const resLo = (thisHi === Infinity && D.cellMeta(cell, 'widened'))
              ? (thisLo >= prefixElems.length ? thisLo : prefixElems.length)
              : (thisLo + argMinLen);
            const res = allocArrayFromValues(ctx, state, instr, 'ac', prefixElems, null, loc, {
              lengthVal: D.interval(resLo, resHi, loc, undefined, true),
              anyElem: tailAny || undefined,
              widened: resHi === Infinity,
            });
            return { state: res.state, value: res.ref };
          }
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
        })();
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
          const srcBaseM = (!weak && tv.objId) ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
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
              const srcBaseMb = (!weak && tv.objId) ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
              const sliceTagB = srcBaseMb ? ('as_' + srcBaseMb[1]) : 'as';
              const res = allocArrayFromValues(
                ctx, state, instr, sliceTagB, outElems, null, loc,
                { lengthVal, maybeAbsentFields: outMA.size > 0 ? outMA : null }
              );
              return { state: res.state, value: res.ref };
            }
          }
        }
        const srcBaseM2 = (!weak && tv.objId && !(ctx && ctx.step && ctx.step.inLoopBlock)) ? /^O:[^:]+:(i\d+|u\d+)/.exec(tv.objId) : null;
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
          return (async () => {
            const exact = await tryExactCompareSort(ctx, state, instr, info, cell, cmp, loc, true, mutWeak);
            if (exact) {
              if (exact.sliced) return { state: exact.state, value: D.bottom() };
              const vals = exact.items.map(it => it.val);
              const res = allocArrayFromValues(ctx, exact.state, instr, 'ts', vals, vals.length, loc);
              return { state: res.state, value: res.ref };
            }
            const r = await invokeCalleeValue(
              ctx, state, instr, cmp, D.concrete(undefined, undefined, loc),
              [info.joinedElems, info.joinedElems], loc
            );
            state = r.state;
            return finishToSorted();
          })();
        }
        return finishToSorted();
        function finishToSorted() {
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
      }
      case 'toSpliced': {
        const stTsp = getSpreadTail(effectiveArgs);
        const sArg = unwrapPromiseValue(effectiveArgs[0]);
        const dArg = unwrapPromiseValue(effectiveArgs[1]);
        const items = effectiveArgs.slice(2);
        const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
        const dOk = effectiveArgs.length < 2 || (dArg && dArg.kind === D.V.CONCRETE && (dArg.value === undefined || typeof dArg.value === 'number'));
        if (!stTsp && info.exactLen !== null && sOk && dOk) {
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
        if (stTsp && stTsp.exactMaxLen == null && stTsp.tail) {
          joined = joined ? D.join(joined, stTsp.tail) : stTsp.tail;
        }
        const res = allocArrayFromValues(ctx, state, instr, 'tsp', joined ? [joined] : [], null, loc);
        return { state: res.state, value: res.ref };
      }
      case 'splice': {
        const stSp = getSpreadTail(effectiveArgs);
        const sArg = unwrapPromiseValue(effectiveArgs[0]);
        const dArg = unwrapPromiseValue(effectiveArgs[1]);
        const items = effectiveArgs.slice(2);
        const sOk = !sArg || (sArg.kind === D.V.CONCRETE && (sArg.value === undefined || typeof sArg.value === 'number'));
        const dOk = effectiveArgs.length < 2 || (dArg && dArg.kind === D.V.CONCRETE && (dArg.value === undefined || typeof dArg.value === 'number'));
        if (!stSp && info.exactLen !== null && sOk && dOk) {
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
        if (stSp && stSp.exactMaxLen == null && stSp.tail) {
          acc = acc ? D.join(acc, stSp.tail) : stSp.tail;
        }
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
        const hasSpreadSp = !!stSp;
        let dMaxSp = Infinity;
        if (!hasSpreadSp || stSp.minLen >= 2) {
          if (effectiveArgs.length >= 2 && dArg) {
            if (dArg.kind === D.V.CONCRETE && typeof dArg.value === 'number') {
              dMaxSp = Math.max(0, toIntOrZero(dArg.value));
            } else if (dArg.kind === D.V.CONCRETE && dArg.value === undefined) {
              dMaxSp = 0;
            } else if (dArg.kind === D.V.INTERVAL && typeof dArg.hi === 'number' && Number.isFinite(dArg.hi)) {
              dMaxSp = Math.max(0, Math.floor(dArg.hi));
            }
          }
        }
        const minInsCount = hasSpreadSp ? Math.max(0, stSp.minLen - 2) : items.length;
        const maxInsCount = hasSpreadSp
          ? (stSp.exactMaxLen != null ? Math.max(0, stSp.exactMaxLen - 2) : Infinity)
          : items.length;
        const nextSpLo = (oldSpLo !== null && Number.isFinite(dMaxSp))
          ? (Math.max(0, oldSpLo - dMaxSp) + minInsCount) : 0;
        const nextSpHi = (oldSpHi !== null && Number.isFinite(oldSpHi) && Number.isFinite(maxInsCount))
          ? (oldSpHi + maxInsCount) : Infinity;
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
        return (async () => {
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
        })();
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
          return (async () => {
            const exact = await tryExactCompareSort(ctx, state, instr, info, cell, cmp, loc, false, mutWeak);
            if (exact) {
              if (exact.sliced) return { state: exact.state, value: D.bottom() };
              const nf = Object.create(null);
              for (const k in info.fields) nf[k] = info.fields[k];
              for (let i = 0; i < exact.items.length; i++) {
                if (exact.items[i].hole) delete nf[String(i)];
                else nf[String(i)] = exact.items[i].val;
              }
              const newCell = D.cellDeleteMeta(
                Object.freeze(Object.assign({}, cell, { fields: Object.freeze(nf) })),
                'splitSource', 'splitSep'
              );
              const nextState = replaceHeapCell(exact.state, tv.objId, newCell, false);
              return { state: nextState, value: tv };
            }
            const r = await invokeCalleeValue(
              ctx, state, instr, cmp, D.concrete(undefined, undefined, loc),
              [info.joinedElems, info.joinedElems], loc
            );
            state = r.state;
            return finishSort();
          })();
        }
        return finishSort();
        function finishSort() {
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
      default:
        return null;
    }
  }

  return {
    handle,
  };
}

module.exports = { createArrayMethods };
