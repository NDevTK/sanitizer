// transfer/builtins/array-iter.js — Array functional/search instance methods, opaque array iteration & summary coalescing
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const BOUNDS = require('../../bounds.js');
const { REASONS } = require('../../assumptions.js');
const { checkBudget } = require('../../pipeline/context.js');

function createArrayIterBuiltins(deps, helpers) {
  const {
    hasOwn, dbType, mergeLabelSets, unwrapPromiseValue, collectReachableHeapTaint,
    extractValueFormula, formulaForValue, iteratedElementType, iteratedElementTypeForValue, propLookupForVariant,
    replaceHeapCell, invokeCalleeValue, markMayThrow, isArrayCell, inspectArrayCell,
    allocArrayFromValues, isCallableValue, isLiveEmptyDomCollection, resolveOwnKeyRefToken, valueStaysInJsonClosure,
  } = deps;
  const {
    PROXY_ARRAY_MUTATE_METHODS, TYPED_ARRAY_BPE, toIntOrZero, nonCallableKind, materializeProxyArray,
  } = helpers;

  async function handleArray(ctx, state, instr, tv, cell, info, effectiveArgs, loc, weak, mutWeak, m) {
    switch (m) {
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
        const canWidenIter = ctx.accept == null || ctx.accept.has(REASONS.LOOP_WIDENING);
        const exactIterTooLarge = info.exactLen !== null &&
          info.exactLen > BOUNDS.MAX_EXACT_LOOP_ITERATIONS && canWidenIter;
        if (info.exactLen !== null && !exactIterTooLarge) {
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
          let everyTrueState = m === 'every' ? state : null;
          let everyFalseState = null;
          let someFalseState = m === 'some' ? state : null;
          let someTrueState = null;
          const partitionBoolSplits = (resObj) => {
            let tSt = null;
            let fSt = null;
            let throwPending = null;
            let sawThrow = false;
            if (Array.isArray(resObj.splitOutputs) && resObj.splitOutputs.length > 0) {
              for (let si = 0; si < resObj.splitOutputs.length; si++) {
                const sp = resObj.splitOutputs[si];
                if (!sp) continue;
                const spSt = sp.state || resObj.state;
                if (spSt && D.isDefiniteThrow(spSt)) {
                  sawThrow = true;
                  const pt = D.pendingThrown(spSt);
                  if (pt) throwPending = throwPending ? D.join(throwPending, pt, ctx.typeDB) : pt;
                  continue;
                }
                if (!sp.value || sp.value.kind === D.V.BOTTOM) continue;
                const spt = D.truthiness(sp.value);
                if (spt !== false) tSt = tSt ? D.joinStates(tSt, spSt, ctx.typeDB) : spSt;
                if (spt !== true) fSt = fSt ? D.joinStates(fSt, spSt, ctx.typeDB) : spSt;
              }
              if (sawThrow) {
                const attachThrow = (s) => {
                  if (!s) return s;
                  let ns = markMayThrow(s);
                  if (throwPending) ns = D.addPendingThrown(ns, throwPending, ctx.typeDB);
                  return ns;
                };
                tSt = attachThrow(tSt);
                fSt = attachThrow(fSt);
              }
            }
            if (!tSt && !fSt) {
              tSt = resObj.state;
              fSt = resObj.state;
            }
            return { tSt, fSt };
          };
          const step = isReverseFind ? -1 : 1;
          const iStart = isReverseFind ? info.exactLen - 1 : 0;
          const iEnd = isReverseFind ? -1 : info.exactLen;
          // Track by-value closure captures bound to live caller registers at
          // call entry so narrowings applied to `callerReg` on iteration `k`
          // (e.g. `keys.every(k => validate(obj[k]))`) flow into iteration `k+1`
          // instead of re-supplying a stale pre-loop capture snapshot.
          let liveCapBindings = null;
          if (cb && cb.kind === D.V.CLOSURE && Array.isArray(cb.captures) &&
              cb.captures.length > 0 && instr && instr.liveBindings) {
            for (let ci = 0; ci < cb.captures.length; ci++) {
              const cap = cb.captures[ci];
              if (!cap || !cap.slotKey) continue;
              const callerReg = instr.liveBindings[cap.slotKey];
              if (callerReg == null) continue;
              if (D.getReg(state, callerReg) === cap.value) {
                if (!liveCapBindings) liveCapBindings = [];
                liveCapBindings.push({ ci, callerReg });
              }
            }
          }
          for (let i = iStart; i !== iEnd; i += step) {
            // ECMA-262: find/findLast/findIndex/findLastIndex visit sparse holes as undefined;
            // forEach/map/flatMap/filter/some/every skip sparse holes.
            if (!isFind && !hasOwn(info.fields, String(i))) continue;
            const elem = hasOwn(info.fields, String(i))
              ? info.fields[String(i)]
              : D.concrete(undefined, undefined, loc);
            const preIterState = m === 'every' ? everyTrueState : (m === 'some' ? someFalseState : state);
            let iterCb = cb;
            if (liveCapBindings && preIterState && preIterState !== state) {
              let nextCaps = null;
              for (let li = 0; li < liveCapBindings.length; li++) {
                const { ci, callerReg } = liveCapBindings[li];
                const curVal = D.getReg(preIterState, callerReg);
                if (curVal && curVal !== cb.captures[ci].value) {
                  if (!nextCaps) nextCaps = cb.captures.slice();
                  nextCaps[ci] = Object.freeze(Object.assign({}, cb.captures[ci], { value: curVal }));
                }
              }
              if (nextCaps) {
                iterCb = Object.freeze(Object.assign({}, cb, { captures: Object.freeze(nextCaps) }));
              }
            }
            const prevKey = ctx.frame.activeForInKey;
            if (elem && elem.kind === D.V.CONCRETE && typeof elem.value === 'string') {
              ctx.frame.activeForInKey = elem.value;
            }
            const elemAliasOpts = (tv && tv.kind === D.V.OBJECT && tv.objId &&
                (!isFind || hasOwn(info.fields, String(i))))
              ? (m === 'forEach'
                ? { arrElemAlias: { arrVal: tv, elemArgIdx: 0, idxArgIdx: 1, arrArgIdx: 2 }, discardReturn: true }
                : { arrElemAlias: { arrVal: tv, elemArgIdx: 0, idxArgIdx: 1, arrArgIdx: 2 } })
              : (m === 'forEach' ? { discardReturn: true } : null);
            const r = await invokeCalleeValue(
              ctx, preIterState, instr, iterCb, cbThis,
              [elem, D.concrete(i, 'number', loc), tv], loc, elemAliasOpts
            );
            ctx.frame.activeForInKey = prevKey;
            if (m !== 'every' && m !== 'some') {
              state = mayHaveExited ? D.joinStates(preIterState, r.state, ctx.typeDB) : r.state;
            }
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
              if (t === true) {
                someTrueState = someTrueState ? D.joinStates(someTrueState, r.state, ctx.typeDB) : r.state;
                state = someTrueState;
                boolAnyTrue = true;
                break;
              } else if (t === false) {
                someFalseState = r.state;
                state = someTrueState ? D.joinStates(someTrueState, someFalseState, ctx.typeDB) : someFalseState;
              } else {
                const { tSt, fSt } = partitionBoolSplits(r);
                if (tSt) someTrueState = someTrueState ? D.joinStates(someTrueState, tSt, ctx.typeDB) : tSt;
                if (!fSt) {
                  state = someTrueState || r.state;
                  boolAnyTrue = true;
                  break;
                }
                someFalseState = fSt;
                state = someTrueState ? D.joinStates(someTrueState, someFalseState, ctx.typeDB) : someFalseState;
                boolUnknown = true;
                mayHaveExited = true;
              }
            } else if (m === 'every') {
              const t = D.truthiness(r.value);
              if (t === false) {
                everyFalseState = everyFalseState ? D.joinStates(everyFalseState, r.state, ctx.typeDB) : r.state;
                state = everyFalseState;
                boolAllTrue = false;
                break;
              } else if (t === true) {
                everyTrueState = r.state;
                state = everyFalseState ? D.joinStates(everyTrueState, everyFalseState, ctx.typeDB) : everyTrueState;
              } else {
                const { tSt, fSt } = partitionBoolSplits(r);
                if (fSt) everyFalseState = everyFalseState ? D.joinStates(everyFalseState, fSt, ctx.typeDB) : fSt;
                if (!tSt) {
                  state = everyFalseState || r.state;
                  boolAllTrue = false;
                  break;
                }
                everyTrueState = tSt;
                state = everyFalseState ? D.joinStates(everyTrueState, everyFalseState, ctx.typeDB) : everyTrueState;
                boolUnknown = true;
                mayHaveExited = true;
              }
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
            if (boolAnyTrue) return { state: someTrueState || state, value: D.concrete(true, 'boolean', loc) };
            if (!boolUnknown) return { state: someFalseState || state, value: D.concrete(false, 'boolean', loc) };
            const joinedSome = (someTrueState && someFalseState)
              ? D.joinStates(someTrueState, someFalseState, ctx.typeDB)
              : state;
            if (someTrueState && someFalseState && someTrueState !== someFalseState &&
                (someTrueState.regs !== someFalseState.regs || someTrueState.heap !== someFalseState.heap ||
                 someTrueState.path !== someFalseState.path || someTrueState.dynIdx !== someFalseState.dynIdx)) {
              return {
                state: joinedSome,
                value: D.opaque([], 'Boolean', loc),
                splitOutputs: [
                  { state: someTrueState, value: D.concrete(true, 'boolean', loc) },
                  { state: someFalseState, value: D.concrete(false, 'boolean', loc) },
                ],
              };
            }
            return { state: joinedSome, value: D.opaque([], 'Boolean', loc) };
          }
          if (m === 'every') {
            if (!boolAllTrue) return { state: everyFalseState || state, value: D.concrete(false, 'boolean', loc) };
            if (!boolUnknown) return { state: everyTrueState || state, value: D.concrete(true, 'boolean', loc) };
            const joinedEvery = (everyTrueState && everyFalseState)
              ? D.joinStates(everyTrueState, everyFalseState, ctx.typeDB)
              : state;
            if (everyTrueState && everyFalseState && everyTrueState !== everyFalseState &&
                (everyTrueState.regs !== everyFalseState.regs || everyTrueState.heap !== everyFalseState.heap ||
                 everyTrueState.path !== everyFalseState.path || everyTrueState.dynIdx !== everyFalseState.dynIdx)) {
              return {
                state: joinedEvery,
                value: D.opaque([], 'Boolean', loc),
                splitOutputs: [
                  { state: everyTrueState, value: D.concrete(true, 'boolean', loc) },
                  { state: everyFalseState, value: D.concrete(false, 'boolean', loc) },
                ],
              };
            }
            return { state: joinedEvery, value: D.opaque([], 'Boolean', loc) };
          }
        }
        // Imprecise-length or > MAX_EXACT_LOOP_ITERATIONS array: run fixpoint
        // loop starting from pre-call state so 0-element state is preserved
        // and multi-iteration state mutations converge soundly.
        let iterElem = info.joinedElems;
        if (exactIterTooLarge) {
          if (ctx.assumptions) {
            ctx.assumptions.raise(
              REASONS.LOOP_WIDENING,
              'Array.prototype.' + m + ' over ' + info.exactLen +
                ' elements widened (exceeded MAX_EXACT_LOOP_ITERATIONS=' +
                BOUNDS.MAX_EXACT_LOOP_ITERATIONS + ')',
              loc
            );
          }
          if (isFind && info.numKeys.length < info.exactLen) {
            const undefV = D.concrete(undefined, undefined, loc);
            iterElem = iterElem ? D.join(iterElem, undefV, ctx.typeDB) : undefV;
          }
        }
        if (iterElem) {
          const idxVal = exactIterTooLarge
            ? D.interval(0, info.exactLen - 1, loc, undefined, true)
            : D.interval(0, Infinity, loc, undefined, true);
          const preIterCell = ((m === 'filter' || m === 'some' || m === 'every') && tv && tv.objId)
            ? D.overlayGet(state.heap, tv.objId) : null;
          let curState = state;
          let rvAcc = null;
          let iter = 0;
          let filterKeptAcc = null;
          let filterCanNarrow = (m === 'filter' || m === 'find' || m === 'findLast');
          let predElemAcc = null;
          if ((m === 'some' || m === 'every') && preIterCell && tv && tv.objId) {
            D.noteAuxMetaRead(state.heap, tv.objId, D.AUX_META_IS_SUMMARY);
          }
          let predCanNarrow = (m === 'some' || m === 'every') && !!(preIterCell && !preIterCell.isSummary);
          const wantPredTruth = m === 'every';
          const elemAliasOpts = (tv && tv.kind === D.V.OBJECT && tv.objId)
            ? (m === 'forEach'
              ? { arrElemAlias: { arrVal: tv, elemArgIdx: 0, idxArgIdx: 1, arrArgIdx: 2 }, discardReturn: true }
              : { arrElemAlias: { arrVal: tv, elemArgIdx: 0, idxArgIdx: 1, arrArgIdx: 2 } })
            : (m === 'forEach' ? { discardReturn: true } : null);
          const prevInLoopArr = ctx.step.inLoopBlock;
          ctx.step.inLoopBlock = true;
          try {
            while (true) {
              if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
                if (!rvAcc) rvAcc = D.top(loc);
                break;
              }
              const r = await invokeCalleeValue(
                ctx, curState, instr, cb, cbThis,
                [iterElem, idxVal, tv], loc, elemAliasOpts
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
            ctx.step.inLoopBlock = prevInLoopArr;
          }
          state = curState;
          if (m === 'forEach') return { state, value: D.concrete(undefined, undefined, loc) };
          if (m === 'map') {
            const res = exactIterTooLarge
              ? allocArrayFromValues(ctx, state, instr, 'am', [], null, loc, {
                  lengthVal: D.concrete(info.exactLen, 'number', loc),
                  anyElem: rvAcc,
                })
              : allocArrayFromValues(ctx, state, instr, 'am', [rvAcc], null, loc);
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
            const keptElem = (filterCanNarrow && filterKeptAcc) ? filterKeptAcc : iterElem;
            const res = allocArrayFromValues(ctx, state, instr, 'afl', [keptElem], null, loc);
            if (filterCanNarrow && filterKeptAcc && filterKeptAcc !== iterElem && preIterCell && tv && tv.objId) {
              D.noteAuxMetaRead(res.state.heap, tv.objId, D.AUX_META_IS_SUMMARY);
            }
            if (filterCanNarrow && filterKeptAcc && filterKeptAcc !== iterElem &&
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
            const foundElem = (filterCanNarrow && filterKeptAcc) ? filterKeptAcc : iterElem;
            return { state, value: D.join(foundElem, D.concrete(undefined, undefined, loc)) };
          }
          if (m === 'findIndex' || m === 'findLastIndex') {
            return {
              state,
              value: D.interval(-1, exactIterTooLarge ? (info.exactLen - 1) : Infinity, loc, undefined, true),
            };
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
        const canWidenRed = ctx.accept == null || ctx.accept.has(REASONS.LOOP_WIDENING);
        const exactRedTooLarge = effLen !== null &&
          effLen > BOUNDS.MAX_EXACT_LOOP_ITERATIONS && canWidenRed;
        if (effLen !== null && !exactRedTooLarge) {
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
        if (exactRedTooLarge && ctx.assumptions) {
          ctx.assumptions.raise(
            REASONS.LOOP_WIDENING,
            'Array.prototype.' + m + ' over ' + effLen +
              ' elements widened (exceeded MAX_EXACT_LOOP_ITERATIONS=' +
              BOUNDS.MAX_EXACT_LOOP_ITERATIONS + ')',
            loc
          );
        }
        if (info.joinedElems) {
          if (!hasInit) state = markMayThrow(state);
          const acc0 = hasInit ? effectiveArgs[1] : info.joinedElems;
          const idxVal = exactRedTooLarge
            ? D.interval(0, effLen - 1, loc, undefined, true)
            : D.interval(0, Infinity, loc, undefined, true);
          let curAcc = acc0;
          let curState = state;
          let iter = 0;
          const elemAliasOpts = (tv && tv.kind === D.V.OBJECT && tv.objId)
            ? { arrElemAlias: { arrVal: tv, elemArgIdx: 1, idxArgIdx: 2, arrArgIdx: 3 } }
            : null;
          const prevInLoopRed = ctx.step.inLoopBlock;
          ctx.step.inLoopBlock = true;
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
            ctx.step.inLoopBlock = prevInLoopRed;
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
    return null;
  }

  async function handleOpaque(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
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
          let speciesMayThrow = false;
          const isStdOrNonCtor = (v) => {
            if (!v || v.kind === D.V.BOTTOM) return true;
            const vs = D.disjunctVariants(v);
            for (let vi = 0; vi < vs.length; vi++) {
              const x = vs[vi];
              if (!x || x.kind === D.V.BOTTOM) continue;
              if (x.kind === D.V.OPAQUE && !(x.typeNames && x.typeNames.size > 1) &&
                  (x.typeName === 'GlobalArrayCtor' || x.typeName === 'GlobalObjectCtor')) {
                continue;
              }
              if (nonCallableKind(ctx, state, x) === 'definite') {
                if (!(x.kind === D.V.CONCRETE && x.value === undefined)) speciesMayThrow = true;
                continue;
              }
              return false;
            }
            return true;
          };
          const speciesClean = (() => {
            if (ctx && ctx.opaque.metaMutated) return false;
            const ap = state && state.heap ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
            if (ap) {
              if (ap.getters && hasOwn(ap.getters, 'constructor')) return false;
              const apAny = D.cellMeta(ap, 'any');
              if (apAny && apAny.kind !== D.V.BOTTOM && !isStdOrNonCtor(apAny)) return false;
              const apOs = D.cellMeta(ap, 'opaqueSource');
              if (apOs && apOs.kind !== D.V.BOTTOM && !isStdOrNonCtor(apOs)) return false;
              if (ap.fields && hasOwn(ap.fields, 'constructor')) {
                if (!isStdOrNonCtor(ap.fields.constructor)) return false;
              }
              const apCw = D.cellMeta(ap, 'computedWrite');
              if (apCw && apCw.kind !== D.V.BOTTOM) {
                if (!isStdOrNonCtor(apCw)) return false;
              }
              if (ap.protoUnknown || D.cellMeta(ap, 'hasDeletedProp')) {
                const seen = new Set(['builtin:Array.prototype']);
                const q = D.cellProtos(ap).slice();
                if (ap.protoUnknown) {
                  const po = D.cellMeta(ap, 'protoOpaque');
                  if (!po || po.kind === D.V.BOTTOM || !isStdOrNonCtor(po)) return false;
                  const pvs = D.disjunctVariants(po);
                  for (let pi = 0; pi < pvs.length; pi++) {
                    const pv = pvs[pi];
                    if (pv && pv.kind === D.V.OBJECT && pv.objId) q.push(pv.objId);
                  }
                  q.push('builtin:Object.prototype');
                }
                for (let qi = 0; qi < q.length; qi++) {
                  const pid = q[qi];
                  if (!pid || seen.has(pid)) continue;
                  seen.add(pid);
                  const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
                  if (!pc) continue;
                  if (pc.kind === 'Proxy' || (pc.getters && hasOwn(pc.getters, 'constructor'))) return false;
                  const pcAny = D.cellMeta(pc, 'any');
                  if (pcAny && pcAny.kind !== D.V.BOTTOM && !isStdOrNonCtor(pcAny)) return false;
                  const pcOs = D.cellMeta(pc, 'opaqueSource');
                  if (pcOs && pcOs.kind !== D.V.BOTTOM && !isStdOrNonCtor(pcOs)) return false;
                  if (pc.fields && hasOwn(pc.fields, 'constructor') && !isStdOrNonCtor(pc.fields.constructor)) return false;
                  const pcw = D.cellMeta(pc, 'computedWrite');
                  if (pcw && pcw.kind !== D.V.BOTTOM && !isStdOrNonCtor(pcw)) return false;
                  if (pc.protoUnknown) {
                    const ppo = D.cellMeta(pc, 'protoOpaque');
                    if (!ppo || ppo.kind === D.V.BOTTOM || !isStdOrNonCtor(ppo)) return false;
                    const ppvs = D.disjunctVariants(ppo);
                    for (let pi = 0; pi < ppvs.length; pi++) {
                      const ppv = ppvs[pi];
                      if (ppv && ppv.kind === D.V.OBJECT && ppv.objId) q.push(ppv.objId);
                    }
                    q.push('builtin:Object.prototype');
                  }
                  const nps = D.cellProtos(pc);
                  for (let ni = 0; ni < nps.length; ni++) q.push(nps[ni]);
                }
              }
            }
            const ga = state && state.heap ? D.overlayGet(state.heap, 'dom:global:Array') : null;
            if (ga) {
              if (D.cellMeta(ga, 'anySymbol') || D.cellMeta(ga, 'opaqueSource') ||
                  D.cellMeta(ga, 'hasDeletedProp')) return false;
              if ((ga.symbols && hasOwn(ga.symbols, 'species')) ||
                  (ga.symbolGetters && hasOwn(ga.symbolGetters, 'species'))) return false;
            }
            const go = state && state.heap ? D.overlayGet(state.heap, 'dom:global:Object') : null;
            if (go) {
              if (D.cellMeta(go, 'anySymbol') || D.cellMeta(go, 'opaqueSource') ||
                  (go.symbols && hasOwn(go.symbols, 'species')) ||
                  (go.symbolGetters && hasOwn(go.symbolGetters, 'species'))) return false;
            }
            return true;
          })();
          if (speciesClean) {
            if (isLiveEmptyDomCollection(state, tv)) {
              const emptyRes = allocArrayFromValues(
                ctx, state, instr, weak ? 'as' : 'as_opq', [], 0, loc
              );
              return { state: speciesMayThrow ? markMayThrow(emptyRes.state) : emptyRes.state, value: emptyRes.ref };
            }
            let elemVal;
            if (tv.formula && tv.formula.symName && tv.labels && tv.labels.size > 0) {
              elemVal = propLookupForVariant(ctx, state, tv, {
                object: instr.thisArg, propName: '0', dest: instr.dest, isOwnKey: !!tv.jsonDecoded,
              }, loc);
            } else {
              elemVal = D.opaque(tv.assumptionIds || [], elemType, loc, tv.labels);
              if (tv.labels && tv.labels.size > 0) {
                elemVal = D.withSanitizedFor(elemVal, TF.propagate('substring', TF.factsOfValue(tv)));
              }
              if ((tv.typeName === 'NodeList' || tv.typeName === 'HTMLCollection') &&
                  typeof tv.domCell === 'string' && tv.domCell.startsWith('celchild:')) {
                elemVal = D.withDomCell(elemVal, tv.domCell.replace(/\.(?:childNodes|children)$/, ''));
                if (tv.domHtml) {
                  elemVal = Object.freeze(Object.assign({}, elemVal, { domHtml: tv.domHtml }));
                }
              } else if ((tv.typeName === 'NodeList' || tv.typeName === 'HTMLCollection') && tv.domMainDoc === true) {
                elemVal = Object.freeze(Object.assign({}, elemVal, { domMainDoc: true }));
              }
              if (tv.jsonDecoded && !(ctx && (ctx.opaque.jsonPropMutated || ctx.opaque.arraySparseMutated))) {
                elemVal = Object.freeze(Object.assign({}, elemVal, { jsonDecoded: true }));
              } else if ((tv.jsonDecoded || tv.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
                elemVal = Object.freeze(Object.assign({}, elemVal, { jsonOrProto: true }));
              }
            }
            const res = allocArrayFromValues(
              ctx, state, instr, weak ? 'as' : 'as_opq', [], null, loc, { anyElem: elemVal }
            );
            return { state: speciesMayThrow ? markMayThrow(res.state) : res.state, value: res.ref };
          }
          let out = D.opaque(tv.assumptionIds || [], 'Array', loc, tv.labels);
          if (elemType) out = Object.freeze(Object.assign({}, out, { innerType: elemType }));
          if (tv.labels && tv.labels.size > 0) {
            out = D.withSanitizedFor(out, TF.propagate('substring', TF.factsOfValue(tv)));
          }
          if (tv.jsonDecoded && !(ctx && (ctx.opaque.jsonPropMutated || ctx.opaque.arraySparseMutated))) {
            out = Object.freeze(Object.assign({}, out, { jsonDecoded: true }));
          } else if ((tv.jsonDecoded || tv.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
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
          if (tv.jsonDecoded && !(ctx && (ctx.opaque.jsonPropMutated || ctx.opaque.arraySparseMutated)) &&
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
          if (tv.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.arraySparseMutated))) {
            elem = Object.freeze(Object.assign({}, elem, { jsonDecoded: true }));
          } else if ((tv.jsonDecoded || tv.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
            elem = Object.freeze(Object.assign({}, elem, { jsonOrProto: true }));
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
          const prevInLoopORed = ctx.step.inLoopBlock;
          ctx.step.inLoopBlock = true;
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
            ctx.step.inLoopBlock = prevInLoopORed;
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
        const prevInLoopOArr = ctx.step.inLoopBlock;
        ctx.step.inLoopBlock = true;
        try {
          while (true) {
            if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
              if (!rvAcc) rvAcc = D.top(loc);
              break;
            }
            const r = await invokeCalleeValue(
              ctx, curState, instr, cb, cbThis, [elem, idxVal, tv], loc,
              m === 'forEach' ? { discardReturn: true } : null
            );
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
          ctx.step.inLoopBlock = prevInLoopOArr;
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
    const hasNonConcreteArrElem = (info) => {
      if (!info || !info.elemVals) return false;
      for (let ei = 0; ei < info.elemVals.length; ei++) {
        const ev = info.elemVals[ei];
        if (ev && ev.kind !== D.V.CONCRETE && ev.kind !== D.V.BOTTOM) return true;
      }
      return false;
    };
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
            !D.cellMeta(cell, 'opaqueSource')) {
          const info = inspectArrayCell(cell);
          const cwVal = D.cellMeta(cell, 'computedWrite');
          if (m === 'forEach' && info.exactLen > 0 && info.exactLen <= 32 && !cwVal) {
            D.noteAuxMetaRead(state.heap, tv.objId, D.AUX_META_IS_SUMMARY);
          }
          const canCoalesceArr =
            (info.exactLen === null || info.exactLen > 32) ||
            (m === 'forEach' && info.exactLen > 0 && (!!cwVal || !!cell.isSummary || hasNonConcreteArrElem(info)));
          if (canCoalesceArr) {
            const elem = info.joinedElems
              ? (cwVal ? D.join(info.joinedElems, cwVal, ctx.typeDB) : info.joinedElems)
              : cwVal;
            if (elem && elem.kind !== D.V.BOTTOM) {
              coalescedRecvs.push(tv);
              coalescedElems.push(elem);
              continue;
            }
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
            if (tv.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.arraySparseMutated))) {
              elem = Object.freeze(Object.assign({}, elem, { jsonDecoded: true }));
            } else if ((tv.jsonDecoded || tv.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
              elem = Object.freeze(Object.assign({}, elem, { jsonOrProto: true }));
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
      const prevInLoop = ctx.step.inLoopBlock;
      ctx.step.inLoopBlock = true;
      try {
        while (true) {
          if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
          const r = await invokeCalleeValue(
            ctx, curState, instr, cb, D.concrete(undefined, undefined, loc),
            [curAcc, mergedElem, idxVal, mergedRecv], loc
          );
          if ((r && r.sliced) || ctx.step.instrSliced) {
            ctx.step.instrSliced = true;
            return { result: { state: curState, value: D.bottom(), sliced: true }, remaining };
          }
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
        ctx.step.inLoopBlock = prevInLoop;
      }
      return { result: { state: curState, value: curAcc }, remaining };
    }
    const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
    let curState = state;
    let rvAcc = null;
    let iter = 0;
    const prevInLoop = ctx.step.inLoopBlock;
    ctx.step.inLoopBlock = true;
    try {
      while (true) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          if (!rvAcc) rvAcc = D.top(loc);
          break;
        }
        const r = await invokeCalleeValue(
          ctx, curState, instr, cb, cbThis, [mergedElem, idxVal, mergedRecv], loc,
          m === 'forEach' ? { discardReturn: true } : null
        );
        if ((r && r.sliced) || ctx.step.instrSliced) {
          ctx.step.instrSliced = true;
          return { result: { state: curState, value: D.bottom(), sliced: true }, remaining };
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
      ctx.step.inLoopBlock = prevInLoop;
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
    handleArray,
    handleOpaque,
    coalesceSummaryIterVariants,
  };
}

module.exports = { createArrayIterBuiltins };
