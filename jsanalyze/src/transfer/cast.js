// transfer/cast.js — JS cast/conversion instructions (`await`, iterator,
// spread/destructuring coercion, `forInKeys`, primitive casts).
//
// Wired via a scoped `TransferRegistry` view (`deps`). Strictly iterative; zero catch.

"use strict";

const D = require("../domain.js");
const { REASONS } = require("../assumptions.js");

function createCast(deps) {
  const {
    hasOwn, dbType, mergeLabelSets, unwrapPromiseValue, iteratedElementType,
    raiseGeneratorThrow, markMayThrow, markDefiniteThrow,
    receiverNullishThrowKind, siteObjId, recordSourceDelivery, instrLoc,
    sourceLabelToReason, forInKeys, materializeCustomIterable,
    propLookupForVariant, resolveCallableTargets, resolveProxyChain, promiseBoxFor,
    promiseResolverValues, noteAwaitRead, replaceHeapCell, invokeCalleeValue,
    collectSetElements, collectMapEntries, allocArrayFromValues,
    resolveOwnKeyRefToken,
  } = deps;

  function applyCast(ctx, state, instr) {
    const ck = instr.castKind;
    if (ck === 'await' || ck === 'iterItems' || ck === 'forOfItems' || ck === 'closeIterator') {
      return applyCastAsync(ctx, state, instr);
    }
    const rawSrc = D.getReg(state, instr.source);
    if (ck === 'requireObjectCoercible') {
      const loc = instrLoc(ctx, instr);
      const s = unwrapPromiseValue(rawSrc);
      if (!s || s.kind === D.V.BOTTOM) return D.setReg(state, instr.dest, D.bottom());
      const nullThrow = receiverNullishThrowKind(s);
      if (nullThrow === 'definite') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (nullThrow === 'may') state = markMayThrow(state);
      return D.setReg(state, instr.dest, s);
    }
    if (ck === 'withScope') {
      const loc = instrLoc(ctx, instr);
      const s = unwrapPromiseValue(rawSrc);
      if (!s || s.kind === D.V.BOTTOM) return D.setReg(state, instr.dest, D.bottom());
      const nullThrow = receiverNullishThrowKind(s);
      if (nullThrow === 'definite') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (nullThrow === 'may') state = markMayThrow(state);
      if (s.kind === D.V.OPAQUE || s.kind === D.V.TOP) {
        ctx.assumptions.raise(
          REASONS.UNIMPLEMENTED,
          'with statement — dynamic scope object is opaque; identifier lookups explore both with-object properties and enclosing scope',
          loc
        );
      }
      return D.setReg(state, instr.dest, s);
    }
    const src = unwrapPromiseValue(rawSrc);
    if (ck === 'forInKeys') {
      const loc = instrLoc(ctx, instr);
      if (src && src.kind === D.V.OBJECT && src.objId) {
        const pc = D.overlayGet(state.heap, src.objId);
        if (pc && pc.kind === 'Proxy') {
          return applyCastAsync(ctx, state, instr);
        }
      }
      return applyForInKeysSync(ctx, state, instr, src, loc);
    }
    return D.setReg(state, instr.dest, src);
  }

  async function applyCastAsync(ctx, state, instr) {
    const rawSrc = D.getReg(state, instr.source);
    if (instr.castKind === 'await') {
      const loc = instrLoc(ctx, instr);
      if (!rawSrc || rawSrc.kind === D.V.BOTTOM) {
        return D.setReg(state, instr.dest, D.bottom());
      }
      const variants = D.disjunctVariants(rawSrc);
      let resolvedJoined = null;
      let rejectedJoined = null;
      let allDefinitelyRejected = variants.length > 0;
      let anyOpaquePromise = false;
      for (const v of variants) {
        if (!v || v.kind === D.V.BOTTOM) continue;
        let rej = v.rejectionValue || null;
        let res = v.resolutionValue || null;
        let pendingBox = v._promiseBox || null;
        // Thenable: `await obj` calls `obj.then(resolve, reject)`.
        if (!pendingBox && v.kind === D.V.OBJECT && v.objId) {
          const thenFn = propLookupForVariant(ctx, state, v, { propName: 'then' }, loc);
          if (thenFn && resolveCallableTargets(ctx, state, thenFn, loc, null).targets.length > 0) {
            const tbox = promiseBoxFor(ctx, siteObjId(ctx, state, instr, 'thenable'));
            const fns = promiseResolverValues(tbox, loc);
            const tr = await invokeCalleeValue(ctx, state, instr, thenFn, v, [fns.resolveFn, fns.rejectFn], loc);
            if ((tr && tr.sliced) || ctx.step.instrSliced) {
              ctx.step.instrSliced = true;
              return state;
            }
            state = tr.state;
            pendingBox = tbox;
          }
        }
        if (pendingBox) {
          if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
          // Whatever the promise's resolver functions have delivered so
          // far; the driver re-walks this code if more arrives later.
          if (pendingBox.rejected) rej = rej ? D.join(rej, pendingBox.rejected) : pendingBox.rejected;
          if (pendingBox.value) res = res ? D.join(res, pendingBox.value) : pendingBox.value;
          noteAwaitRead(ctx, pendingBox);
          allDefinitelyRejected = false;
          if (pendingBox !== v._promiseBox) {
            // Thenable object: the await yields only what it resolved with.
            if (rej && rej.kind !== D.V.BOTTOM) rejectedJoined = rejectedJoined ? D.join(rejectedJoined, rej) : rej;
            if (res && res.kind !== D.V.BOTTOM) resolvedJoined = resolvedJoined ? D.join(resolvedJoined, res) : res;
            else anyOpaquePromise = true;
            continue;
          }
        }
        if (rej && rej.kind !== D.V.BOTTOM) {
          rejectedJoined = rejectedJoined ? D.join(rejectedJoined, rej) : rej;
        }
        if (res && res.kind !== D.V.BOTTOM) {
          resolvedJoined = resolvedJoined ? D.join(resolvedJoined, res) : res;
          allDefinitelyRejected = false;
        } else if (rej && rej.kind !== D.V.BOTTOM && !pendingBox) {
          // Definitely-rejected Promise variant: does not fulfill.
        } else if (v.kind === D.V.OPAQUE && v.typeName === 'Promise') {
          anyOpaquePromise = true;
          allDefinitelyRejected = false;
          const unwrapped = unwrapPromiseValue(v);
          resolvedJoined = resolvedJoined ? D.join(resolvedJoined, unwrapped) : unwrapped;
        } else {
          allDefinitelyRejected = false;
          resolvedJoined = resolvedJoined ? D.join(resolvedJoined, v) : v;
        }
      }
      if (allDefinitelyRejected && rejectedJoined) {
        state = markDefiniteThrow(ctx, state, rejectedJoined, loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (rejectedJoined) {
        state = D.addPendingThrown(state, rejectedJoined);
      } else if (anyOpaquePromise) {
        state = markMayThrow(state);
      }
      return D.setReg(state, instr.dest, resolvedJoined || D.concrete(undefined, undefined, loc));
    }
    const src = unwrapPromiseValue(rawSrc);
    if (instr.castKind === 'iterItems') {
      const loc = instrLoc(ctx, instr);
      if (!src || src.kind === D.V.BOTTOM) {
        return D.setReg(state, instr.dest, src || D.bottom());
      }
      const nullThrow = receiverNullishThrowKind(src);
      if (nullThrow === 'definite') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (nullThrow === 'may') state = markMayThrow(state);
      const allocIterArray = (st, tag, items, exact, anyElem) => {
        const res = allocArrayFromValues(ctx, st, instr, tag, items, exact ? items.length : null, loc);
        if (!exact && anyElem) {
          const fc = D.overlayGet(res.state.heap, res.ref.objId);
          if (fc) {
            const patched = D.cellPatchMaps(fc, {
              meta: {
                any: anyElem,
                widened: D.concrete(true, 'boolean', loc),
              },
            });
            return { state: replaceHeapCell(res.state, res.ref.objId, patched, false), ref: res.ref };
          }
        }
        return res;
      };
      const collectWebPairsForIter = (st, v, tagBase) => {
        let kind = null;
        let cell = null;
        if (v.kind === D.V.OBJECT && v.objId) {
          cell = D.overlayGet(st.heap, v.objId);
          if (cell && (cell.kind === 'URLSearchParams' || cell.kind === 'FormData' || cell.kind === 'Headers')) {
            kind = cell.kind;
          }
        } else if (v.kind === D.V.OPAQUE &&
            (v.typeName === 'URLSearchParams' || v.typeName === 'FormData' || v.typeName === 'Headers')) {
          kind = v.typeName;
        }
        if (!kind) return null;
        const fallbackLabel = kind === 'URLSearchParams' ? 'url'
          : (kind === 'FormData' ? 'postMessage' : 'network');
        const pairs = [];
        let curState = st;
        let pairIdx = 0;
        let anyPair = null;
        if (cell && cell.entries) {
          for (const k in cell.entries) {
            const pairRes = allocArrayFromValues(
              ctx, curState, instr, tagBase + (pairIdx++),
              [D.concrete(k, 'string', loc), cell.entries[k]], 2, loc
            );
            curState = pairRes.state;
            pairs.push(pairRes.ref);
            anyPair = anyPair ? D.join(anyPair, pairRes.ref) : pairRes.ref;
          }
        }
        const cellAny = cell ? D.cellMeta(cell, 'any') : null;
        if (cellAny) {
          const pairRes = allocArrayFromValues(
            ctx, curState, instr, tagBase + 'a',
            [D.opaque([], 'String', loc), cellAny], 2, loc
          );
          curState = pairRes.state;
          pairs.push(pairRes.ref);
          anyPair = anyPair ? D.join(anyPair, pairRes.ref) : pairRes.ref;
        }
        const hasTainted = !cell || !!D.cellMeta(cell, 'tainted');
        if (hasTainted) {
          const chainIds = v.assumptionIds ? v.assumptionIds.slice() : [];
          if (kind === 'URLSearchParams') {
            const a = ctx.assumptions.raise(
              sourceLabelToReason('url'),
              'iterating URLSearchParams yields attacker-controlled query entries',
              loc,
              { chain: chainIds.length > 0 ? chainIds : undefined }
            );
            chainIds.push(a.id);
            recordSourceDelivery(ctx, 'url', 'location-search', a.id);
          }
          const tv = D.opaque(chainIds, 'String', loc, mergeLabelSets(v.labels, D.freezeSet([fallbackLabel])));
          const pairRes = allocArrayFromValues(ctx, curState, instr, tagBase + 't', [tv, tv], 2, loc);
          curState = pairRes.state;
          pairs.push(pairRes.ref);
          anyPair = anyPair ? D.join(anyPair, pairRes.ref) : pairRes.ref;
        }
        const exactWeb = !!(cell && !cellAny && !hasTainted && !D.cellMeta(cell, 'widened') &&
          !(cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0));
        return { state: curState, pairs, exact: exactWeb, anyPair };
      };
      if (src.kind === D.V.DISJUNCT && Array.isArray(src.variants)) {
        // ECMA-262 iterator destructuring over a Disjunct of dense fixed/bounded
        // arrays or concrete strings (e.g. `const [k, v] = pair` where `pair` is
        // `[k1, v1] | [k2, v2]`): join element-by-element at each index instead of
        // flattening all positions together and cross-contaminating index 0 with index 1.
        const rawVars = D.disjunctVariants(src);
        let allPositional = rawVars.length > 0;
        const posSeqs = [];
        for (let vi = 0; vi < rawVars.length; vi++) {
          const sv = rawVars[vi];
          if (!sv || sv.kind === D.V.BOTTOM) continue;
          if (sv.kind === D.V.CONCRETE && typeof sv.value === 'string') {
            const chars = Array.from(sv.value);
            const elems = new Array(chars.length);
            for (let ci = 0; ci < chars.length; ci++) {
              elems[ci] = D.concrete(chars[ci], 'string', loc, sv.labels);
            }
            posSeqs.push({ elems, minLen: elems.length, maxLen: elems.length, ma: null });
            continue;
          }
          if (sv.kind === D.V.OBJECT && sv.objId) {
            const sc = D.overlayGet(state.heap, sv.objId);
            if (sc && sc.kind !== 'Proxy' &&
                (sc.kind === 'Array' || sc.kind === 'Arguments' || sv.typeName === 'Array') &&
                !D.cellMeta(sc, 'any') && !D.cellMeta(sc, 'widened') &&
                !(sc.getters && Object.keys(sc.getters).length > 0)) {
              const lf = sc.fields && sc.fields.length;
              let minL = null;
              let maxL = null;
              if (lf && lf.kind === D.V.CONCRETE && typeof lf.value === 'number' &&
                  Number.isInteger(lf.value) && lf.value >= 0) {
                minL = lf.value;
                maxL = lf.value;
              } else if (sc.denseBounded && lf && lf.kind === D.V.INTERVAL &&
                  Number.isInteger(lf.lo) && lf.lo >= 0 && Number.isInteger(lf.hi) && Number.isFinite(lf.hi)) {
                minL = lf.lo;
                maxL = lf.hi;
              }
              if (minL !== null && maxL !== null) {
                // Structural density check (zero arbitrary cap): every position 0..maxL-1
                // must already be materialized in `sc.fields` so iteration is O(|sc.fields|).
                let allDense = true;
                const elems = new Array(maxL);
                for (let pi = 0; pi < maxL; pi++) {
                  const pk = String(pi);
                  if (!hasOwn(sc.fields, pk)) { allDense = false; break; }
                  elems[pi] = sc.fields[pk];
                }
                if (allDense) {
                  posSeqs.push({ elems, minLen: minL, maxLen: maxL, ma: sc.maybeAbsentFields || null });
                  continue;
                }
              }
            }
          }
          allPositional = false;
          break;
        }
        if (allPositional && posSeqs.length > 0) {
          let minLen = posSeqs[0].minLen;
          let maxLen = posSeqs[0].maxLen;
          for (let si = 1; si < posSeqs.length; si++) {
            if (posSeqs[si].minLen < minLen) minLen = posSeqs[si].minLen;
            if (posSeqs[si].maxLen > maxLen) maxLen = posSeqs[si].maxLen;
          }
          const slotVals = new Array(maxLen);
          const maFields = new Set();
          for (let pi = 0; pi < maxLen; pi++) {
            const pk = String(pi);
            const col = [];
            let anyAbsent = false;
            for (let si = 0; si < posSeqs.length; si++) {
              const seq = posSeqs[si];
              if (pi < seq.maxLen) {
                col.push(seq.elems[pi]);
                if (pi >= seq.minLen || (seq.ma && seq.ma.has(pk))) anyAbsent = true;
              } else {
                anyAbsent = true;
              }
            }
            slotVals[pi] = col.length === 1 ? col[0] : D.joinMany(col, ctx.typeDB);
            if (anyAbsent) maFields.add(pk);
          }
          const isExact = (minLen === maxLen && maFields.size === 0);
          const arrOpts = isExact
            ? { denseBounded: true }
            : {
                lengthVal: minLen === maxLen
                  ? D.concrete(minLen, 'number', loc)
                  : D.interval(minLen, maxLen, loc, undefined, true),
                maybeAbsentFields: maFields,
                denseBounded: true,
              };
          const res = allocArrayFromValues(ctx, state, instr, 'itid', slotVals, isExact ? minLen : null, loc, arrOpts);
          return D.setReg(res.state, instr.dest, res.ref);
        }
        let curState = state;
        let joinedAny = null;
        let vIdx = 0;
        for (const sv of rawVars) {
          if (!sv || sv.kind === D.V.BOTTOM) continue;
          const web = collectWebPairsForIter(curState, sv, 'itid' + (vIdx++) + '_');
          if (web) {
            curState = web.state;
            if (web.anyPair) joinedAny = joinedAny ? D.join(joinedAny, web.anyPair) : web.anyPair;
            continue;
          }
          if (sv.kind === D.V.CONCRETE && typeof sv.value === 'string') {
            for (const ch of Array.from(sv.value)) {
              const cv = D.concrete(ch, 'string', loc, sv.labels);
              joinedAny = joinedAny ? D.join(joinedAny, cv) : cv;
            }
          } else if (sv.kind === D.V.OBJECT && sv.objId) {
            const sc = D.overlayGet(curState.heap, sv.objId);
            if (sc && (sc.kind === 'Set' || sc.kind === 'Generator' || sc.kind === 'Iterator')) {
              if (sc.kind === 'Generator') curState = raiseGeneratorThrow(curState, sc);
              const elems = collectSetElements(sc);
              if (elems.joined) joinedAny = joinedAny ? D.join(joinedAny, elems.joined) : elems.joined;
            } else if (sc && sc.kind === 'Map') {
              const info = collectMapEntries(sc, loc);
              if (info.joinedVals) {
                const pairRes = allocArrayFromValues(
                  ctx, curState, instr, 'itidm' + (vIdx++),
                  [info.joinedKeys || D.opaque([], null, loc), info.joinedVals], 2, loc
                );
                curState = pairRes.state;
                joinedAny = joinedAny ? D.join(joinedAny, pairRes.ref) : pairRes.ref;
              }
            } else if (sc && sc.kind !== 'Proxy' &&
                (sc.kind === 'Array' || sc.kind === 'Arguments' || sv.typeName === 'Array')) {
              if (sc.fields) {
                for (const k in sc.fields) {
                  if (!/^(?:0|[1-9]\d*)$/.test(k)) continue;
                  const fv = sc.fields[k];
                  if (fv) joinedAny = joinedAny ? D.join(joinedAny, fv) : fv;
                }
              }
              if (sc.getters) {
                for (const gk in sc.getters) {
                  if (!/^\d+$/.test(gk)) continue;
                  const gv = sc.getters[gk];
                  if (gv && (gv.kind === D.V.CLOSURE || gv.boundCall || gv.kind === D.V.DISJUNCT)) {
                    const gr = await invokeCalleeValue(ctx, curState, instr, gv, sv, [], loc);
                    curState = gr.state;
                    if (gr.value) joinedAny = joinedAny ? D.join(joinedAny, gr.value) : gr.value;
                  }
                }
              }
              const sAny = D.cellMeta(sc, 'any');
              if (sAny) joinedAny = joinedAny ? D.join(joinedAny, sAny) : sAny;
            } else if (sc) {
              const customIt = await materializeCustomIterable(ctx, curState, instr, sv, false, loc);
              if (customIt) {
                curState = customIt.state;
                for (let ci = 0; ci < customIt.items.length; ci++) {
                  joinedAny = joinedAny ? D.join(joinedAny, customIt.items[ci]) : customIt.items[ci];
                }
              }
            }
          } else if (sv.kind === D.V.OPAQUE || sv.kind === D.V.TOP) {
            const elemType = (sv.kind === D.V.OPAQUE && sv.innerType && dbType(ctx.typeDB, sv.innerType))
              ? sv.innerType
              : (sv.kind === D.V.OPAQUE ? iteratedElementType(ctx, sv.typeName) : null);
            const ev = D.opaque(sv.assumptionIds || [], elemType, loc, sv.labels);
            joinedAny = joinedAny ? D.join(joinedAny, ev) : ev;
          }
        }
        const elemVal = joinedAny || D.opaque(src.assumptionIds || [], null, loc, src.labels);
        const res = allocIterArray(curState, 'itid', [elemVal], false, elemVal);
        return D.setReg(res.state, instr.dest, res.ref);
      }
      if (src.kind === D.V.CONCRETE && typeof src.value === 'string') {
        const chars = Array.from(src.value).map(ch =>
          D.concrete(ch, 'string', loc, src.labels)
        );
        const res = allocArrayFromValues(ctx, state, instr, 'iti', chars, chars.length, loc);
        return D.setReg(res.state, instr.dest, res.ref);
      }
      const webSingle = collectWebPairsForIter(state, src, 'itip');
      if (webSingle) {
        const res = allocIterArray(webSingle.state, 'iti', webSingle.pairs, webSingle.exact, webSingle.anyPair);
        return D.setReg(res.state, instr.dest, res.ref);
      }
      if (src.kind === D.V.OBJECT && src.objId) {
        const cell = D.overlayGet(state.heap, src.objId);
        if (cell) {
          if (cell.kind !== 'Proxy' &&
              (cell.kind === 'Array' || cell.kind === 'Arguments' || src.typeName === 'Array')) {
            return D.setReg(state, instr.dest, src);
          }
          if (cell.kind === 'Generator') state = raiseGeneratorThrow(state, cell);
          if (cell.kind === 'Set' || cell.kind === 'Generator' || cell.kind === 'Iterator') {
            const elems = collectSetElements(cell);
            const res = allocIterArray(state, 'iti', elems.items, elems.exact, elems.joined);
            return D.setReg(res.state, instr.dest, res.ref);
          }
          if (cell.kind === 'Map') {
            const info = collectMapEntries(cell, loc);
            const pairs = [];
            let curState = state;
            let anyPair = null;
            for (let pi = 0; pi < info.entries.length; pi++) {
              const ent = info.entries[pi];
              const pairRes = allocArrayFromValues(
                ctx, curState, instr, 'itip' + pi, [ent.key, ent.val], 2, loc
              );
              curState = pairRes.state;
              pairs.push(pairRes.ref);
              anyPair = anyPair ? D.join(anyPair, pairRes.ref) : pairRes.ref;
            }
            const exactMap = !info.hasDynamic && !(cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0);
            const res = allocIterArray(curState, 'iti', pairs, exactMap, anyPair);
            return D.setReg(res.state, instr.dest, res.ref);
          }
          const customIt = await materializeCustomIterable(ctx, state, instr, src, false, loc);
          if (customIt) {
            state = customIt.state;
            let anyCustom = null;
            for (let ci = 0; ci < customIt.items.length; ci++) {
              anyCustom = anyCustom ? D.join(anyCustom, customIt.items[ci]) : customIt.items[ci];
            }
            const res = allocIterArray(state, 'itic', customIt.items, customIt.exact, anyCustom);
            return D.setReg(res.state, instr.dest, res.ref);
          }
        }
      }
      return D.setReg(state, instr.dest, src);
    }
    if (instr.castKind === 'forOfItems') {
      const loc = instrLoc(ctx, instr);
      const isForAwait = !!instr.forAwait;
      const unwrapForAwaitItems = (st, arrItems) => {
        if (!isForAwait) return { state: st, items: arrItems };
        const out = [];
        let curSt = st;
        for (let i = 0; i < arrItems.length; i++) {
          const it = arrItems[i];
          if (it && it.rejectionValue && it.rejectionValue.kind !== D.V.BOTTOM) {
            curSt = D.addPendingThrown(curSt, it.rejectionValue);
          }
          out.push(unwrapPromiseValue(it));
        }
        return { state: curSt, items: out };
      };
      const collectJoinedItemForVariant = async (curSt, v, tagBase) => {
        if (!v || v.kind === D.V.BOTTOM) return { state: curSt, item: null };
        if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
          let j = null;
          for (const ch of Array.from(v.value)) {
            const cv = D.concrete(ch, 'string', loc, v.labels);
            j = j ? D.join(j, cv) : cv;
          }
          return { state: curSt, item: j };
        }
        if (v.kind === D.V.OBJECT && v.objId) {
          const c = D.overlayGet(curSt.heap, v.objId);
          if (!c) return { state: curSt, item: null };
          if (c.kind === 'Set' || c.kind === 'Generator' || c.kind === 'Iterator') {
            if (c.kind === 'Generator') curSt = raiseGeneratorThrow(curSt, c);
            const elems = collectSetElements(c);
            return { state: curSt, item: elems.joined || D.opaque(v.assumptionIds || [], null, loc, v.labels) };
          }
          if (c.kind === 'Map' || c.kind === 'WeakMap') {
            const info = collectMapEntries(c, loc);
            if (info.joinedVals) {
              const pair = allocArrayFromValues(
                ctx, curSt, instr, tagBase + 'm',
                [info.joinedKeys || D.opaque([], null, loc), info.joinedVals], 2, loc
              );
              return { state: pair.state, item: pair.ref };
            }
            return { state: curSt, item: null };
          }
          if (c.kind === 'URLSearchParams' || c.kind === 'FormData' || c.kind === 'Headers') {
            const fallbackLabel = c.kind === 'URLSearchParams' ? 'url'
              : (c.kind === 'FormData' ? 'postMessage' : 'network');
            let jK = null, jV = null;
            if (c.entries) {
              for (const k in c.entries) {
                const kv = D.concrete(k, 'string', loc);
                jK = jK ? D.join(jK, kv) : kv;
                jV = jV ? D.join(jV, c.entries[k]) : c.entries[k];
              }
            }
            const anyVal = D.cellMeta(c, 'any');
            const keysVal = D.cellMeta(c, 'keys');
            if (keysVal) {
              jK = jK ? D.join(jK, keysVal) : keysVal;
            }
            if (anyVal) {
              if (!keysVal) jK = jK ? D.join(jK, D.opaque([], 'String', loc)) : D.opaque([], 'String', loc);
              jV = jV ? D.join(jV, anyVal) : anyVal;
            }
            if (D.cellMeta(c, 'tainted')) {
              const tv = D.opaque(v.assumptionIds || [], 'String', loc,
                mergeLabelSets(v.labels, D.freezeSet([fallbackLabel])));
              jK = jK ? D.join(jK, tv) : tv;
              jV = jV ? D.join(jV, tv) : tv;
            }
            if (jV || jK) {
              const pair = allocArrayFromValues(
                ctx, curSt, instr, tagBase + 'w',
                [jK || D.opaque([], 'String', loc), jV || D.opaque([], 'String', loc)], 2, loc
              );
              return { state: pair.state, item: pair.ref };
            }
            return { state: curSt, item: null };
          }
          const customIt = (c.kind === 'Proxy' ||
              (c.kind !== 'Array' && c.kind !== 'Arguments' && v.typeName !== 'Array'))
            ? await materializeCustomIterable(ctx, curSt, instr, v, isForAwait, loc)
            : null;
          if (customIt) {
            curSt = customIt.state;
            let jc = null;
            for (let ci = 0; ci < customIt.items.length; ci++) {
              jc = jc ? D.join(jc, customIt.items[ci]) : customIt.items[ci];
            }
            return { state: curSt, item: jc };
          }
          const isArrLike = c.kind === 'Array' || c.kind === 'Arguments' || v.typeName === 'Array';
          let j = null;
          if (c.fields) {
            for (const k in c.fields) {
              if (k === 'length') continue;
              if (isArrLike && !/^(?:0|[1-9]\d*)$/.test(k)) continue;
              const fv = c.fields[k];
              if (fv) j = j ? D.join(j, fv) : fv;
            }
          }
          if (c.getters) {
            for (const gk in c.getters) {
              if (!/^\d+$/.test(gk)) continue;
              const gv = c.getters[gk];
              if (gv && (gv.kind === D.V.CLOSURE || gv.boundCall || gv.kind === D.V.DISJUNCT)) {
                const gr = await invokeCalleeValue(ctx, curSt, instr, gv, v, [], loc);
                curSt = gr.state;
                if (gr.value) j = j ? D.join(j, gr.value) : gr.value;
              }
            }
          }
          const anyVal = D.cellMeta(c, 'any');
          if (anyVal) j = j ? D.join(j, anyVal) : anyVal;
          const opqVal = D.cellMeta(c, 'opaqueSource');
          if (opqVal) j = j ? D.join(j, opqVal) : opqVal;
          return { state: curSt, item: j };
        }
        if (v.kind === D.V.OPAQUE &&
            (v.typeName === 'URLSearchParams' || v.typeName === 'FormData' || v.typeName === 'Headers')) {
          const srcLabel = v.typeName === 'URLSearchParams' ? 'url'
            : (v.typeName === 'FormData' ? 'postMessage' : 'network');
          const pairLabels = mergeLabelSets(v.labels, D.freezeSet([srcLabel]));
          const elem = D.opaque(v.assumptionIds || [], 'String', loc, pairLabels);
          const pair = allocArrayFromValues(ctx, curSt, instr, tagBase + 'o', [elem, elem], 2, loc);
          return { state: pair.state, item: pair.ref };
        }
        if (v.kind === D.V.OPAQUE || v.kind === D.V.TOP) {
          const elemType = (v.kind === D.V.OPAQUE && v.innerType && dbType(ctx.typeDB, v.innerType))
            ? v.innerType
            : (v.kind === D.V.OPAQUE ? iteratedElementType(ctx, v.typeName) : null);
          return { state: curSt, item: D.opaque(v.assumptionIds || [], elemType, loc, v.labels) };
        }
        return { state: curSt, item: null };
      };
      if (!src || src.kind === D.V.BOTTOM) {
        return D.setReg(state, instr.dest, D.bottom());
      }
      const nullThrow = receiverNullishThrowKind(src);
      if (nullThrow === 'definite') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (nullThrow === 'may') state = markMayThrow(state);
      if (src.kind === D.V.DISJUNCT && Array.isArray(src.variants)) {
        let curState = state;
        let joinedItem = null;
        const vars = D.disjunctVariants(src);
        for (let vi = 0; vi < vars.length; vi++) {
          const r = await collectJoinedItemForVariant(curState, vars[vi], 'fofj' + vi + '_');
          curState = r.state;
          if (r.item) joinedItem = joinedItem ? D.join(joinedItem, r.item) : r.item;
        }
        if (isForAwait && joinedItem) {
          const uw = unwrapForAwaitItems(curState, [joinedItem]);
          curState = uw.state;
          joinedItem = uw.items[0];
        }
        const a = ctx.assumptions.raise(
          REASONS.UNIMPLEMENTED,
          'for-of iterates a multi-variant iterable — over-approximated trip count and element',
          loc
        );
        const dynId = siteObjId(ctx, curState, instr, 'fofd');
        const itemVal = joinedItem
          ? D.withAssumptionIds(joinedItem, [a.id])
          : D.opaque([a.id, ...(src.assumptionIds || [])], null, loc, src.labels);
        const dynCell = Object.freeze({
          kind: 'Array',
          fields: Object.freeze({
            '0': itemVal,
            length: D.opaque([a.id], 'Number', loc),
          }),
          meta: Object.freeze({
            any: itemVal,
            widened: D.concrete(true, 'boolean', loc),
          }),
          typeName: 'Array',
          origin: loc,
        });
        curState = replaceHeapCell(curState, dynId, dynCell, false);
        return D.setReg(curState, instr.dest, D.objectRef(dynId, 'Array', loc, src.labels));
      }
      if (src.kind === D.V.CONCRETE && typeof src.value === 'string') {
        const chars = Array.from(src.value).map(ch =>
          D.concrete(ch, 'string', loc, src.labels)
        );
        const res = allocArrayFromValues(ctx, state, instr, 'fof', chars, chars.length, loc);
        return D.setReg(res.state, instr.dest, res.ref);
      }
      if (src.kind === D.V.OBJECT && src.objId) {
        const cell = D.overlayGet(state.heap, src.objId);
        if (cell) {
          if (cell.kind !== 'Proxy' &&
              (cell.kind === 'Array' || cell.kind === 'Arguments' || src.typeName === 'Array') &&
              !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any') && cell.fields) {
            const lenV = cell.fields.length;
            if (lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
                Number.isInteger(lenV.value) && lenV.value >= 0) {
              let allMat = true;
              const arrItems = [];
              let curSt = state;
              for (let ki = 0; ki < lenV.value; ki++) {
                const k = String(ki);
                if (hasOwn(cell.fields, k)) {
                  arrItems.push(cell.fields[k]);
                } else if (cell.getters && hasOwn(cell.getters, k)) {
                  if (!isForAwait) continue;
                  const gv = cell.getters[k];
                  if (gv && (gv.kind === D.V.CLOSURE || gv.boundCall || gv.kind === D.V.DISJUNCT)) {
                    const gr = await invokeCalleeValue(ctx, curSt, instr, gv, src, [], loc);
                    curSt = gr.state;
                    arrItems.push(gr.value);
                  } else {
                    arrItems.push(D.concrete(undefined, undefined, loc));
                  }
                } else {
                  allMat = false;
                  break;
                }
              }
              if (allMat) {
                if (!isForAwait) return D.setReg(state, instr.dest, src);
                const uw = unwrapForAwaitItems(curSt, arrItems);
                const res = allocArrayFromValues(ctx, uw.state, instr, 'fofa', uw.items, uw.items.length, loc);
                return D.setReg(res.state, instr.dest, res.ref);
              }
            }
          }
          if (cell.kind === 'Generator') state = raiseGeneratorThrow(state, cell);
          if (cell.kind === 'Set' || cell.kind === 'Generator' || cell.kind === 'Iterator') {
            const elems = collectSetElements(cell);
            if (elems.exact) {
              const uw = unwrapForAwaitItems(state, elems.items);
              const res = allocArrayFromValues(ctx, uw.state, instr, 'fof', uw.items, uw.items.length, loc);
              return D.setReg(res.state, instr.dest, res.ref);
            }
          }
          if (cell.kind === 'Map' && !D.cellMeta(cell, 'widened')) {
            const info = collectMapEntries(cell, loc);
            if (!info.hasDynamic) {
              const pairs = [];
              let curState = state;
              for (let pi = 0; pi < info.entries.length; pi++) {
                const ent = info.entries[pi];
                const pairRes = allocArrayFromValues(
                  ctx, curState, instr, 'fofp' + pi, [ent.key, ent.val], 2, loc
                );
                curState = pairRes.state;
                pairs.push(pairRes.ref);
              }
              const res = allocArrayFromValues(ctx, curState, instr, 'fof', pairs, pairs.length, loc);
              return D.setReg(res.state, instr.dest, res.ref);
            }
          }
          if ((cell.kind === 'URLSearchParams' || cell.kind === 'FormData' || cell.kind === 'Headers') &&
              !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'keys') &&
              !D.cellMeta(cell, 'tainted') && !D.cellMeta(cell, 'widened')) {
            const pairs = [];
            let curState = state;
            let pairIdx = 0;
            if (cell.entries) {
              for (const k in cell.entries) {
                const kv = D.concrete(k, 'string', loc);
                const vv = cell.entries[k];
                const pairRes = allocArrayFromValues(
                  ctx, curState, instr, 'fofp' + (pairIdx++), [kv, vv], 2, loc
                );
                curState = pairRes.state;
                pairs.push(pairRes.ref);
              }
            }
            const res = allocArrayFromValues(ctx, curState, instr, 'fof', pairs, pairs.length, loc);
            return D.setReg(res.state, instr.dest, res.ref);
          }
          // User-defined custom iterable (`[Symbol.iterator]` / `[Symbol.asyncIterator]`):
          const customIt = await materializeCustomIterable(ctx, state, instr, src, isForAwait, loc);
          if (customIt) {
            state = customIt.state;
            if (customIt.exact) {
              const uw = unwrapForAwaitItems(state, customIt.items);
              const res = allocArrayFromValues(ctx, uw.state, instr, 'fofc', uw.items, uw.items.length, loc);
              let outState = res.state;
              if (customIt.iterObj) {
                const fc = D.overlayGet(outState.heap, res.ref.objId);
                if (fc) {
                  outState = replaceHeapCell(outState, res.ref.objId, D.cellPatchMaps(fc, {
                    meta: { iteratorObj: customIt.iterObj },
                  }), false);
                }
              }
              return D.setReg(outState, instr.dest, res.ref);
            }
            let jCustom = null;
            for (let ci = 0; ci < customIt.items.length; ci++) {
              jCustom = jCustom ? D.join(jCustom, customIt.items[ci]) : customIt.items[ci];
            }
            if (isForAwait && jCustom) {
              const uw = unwrapForAwaitItems(state, [jCustom]);
              state = uw.state;
              jCustom = uw.items[0];
            }
            const a = ctx.assumptions.raise(
              REASONS.UNIMPLEMENTED,
              'for-of iterates a dynamic or unbounded custom iterable — over-approximated trip count',
              loc
            );
            const dynId = siteObjId(ctx, state, instr, 'fofd');
            const itemVal = jCustom
              ? D.withAssumptionIds(jCustom, [a.id])
              : D.opaque([a.id, ...(src.assumptionIds || [])], null, loc, src.labels);
            const dynMeta = {
              any: itemVal,
              widened: D.concrete(true, 'boolean', loc),
            };
            if (customIt.iterObj) dynMeta.iteratorObj = customIt.iterObj;
            const dynCell = Object.freeze({
              kind: 'Array',
              fields: Object.freeze({
                '0': itemVal,
                length: D.opaque([a.id], 'Number', loc),
              }),
              meta: Object.freeze(dynMeta),
              typeName: 'Array',
              origin: loc,
            });
            state = replaceHeapCell(state, dynId, dynCell, false);
            return D.setReg(state, instr.dest, D.objectRef(dynId, 'Array', loc, src.labels));
          }
        }
        // Non-materialized / dynamic collection (`Set`/`Map`/`URLSearchParams`/
        // `FormData`/`Headers`/`Generator`/widened `Array`): synthesize a widened
        // Array cell whose `.length` is `Opaque('Number')` and whose element is
        // the conservative joined item / `[key, val]` pair so the loop runs
        // soundly without losing taint or element shape.
        const jr = await collectJoinedItemForVariant(state, src, 'fof');
        let curState = jr.state;
        let joinedItem = jr.item;
        if (isForAwait && joinedItem) {
          const uw = unwrapForAwaitItems(curState, [joinedItem]);
          curState = uw.state;
          joinedItem = uw.items[0];
        }
        const a = ctx.assumptions.raise(
          REASONS.UNIMPLEMENTED,
          'for-of iterates a dynamic or widened collection — over-approximated trip count and element',
          loc
        );
        const dynId = siteObjId(ctx, curState, instr, 'fofd');
        const itemVal = joinedItem
          ? D.withAssumptionIds(joinedItem, [a.id])
          : D.opaque([a.id, ...(src.assumptionIds || [])], null, loc, src.labels);
        const dynCell = Object.freeze({
          kind: 'Array',
          fields: Object.freeze({
            '0': itemVal,
            length: D.opaque([a.id], 'Number', loc),
          }),
          meta: Object.freeze({
            any: itemVal,
            widened: D.concrete(true, 'boolean', loc),
          }),
          typeName: 'Array',
          origin: loc,
        });
        curState = replaceHeapCell(curState, dynId, dynCell, false);
        return D.setReg(curState, instr.dest, D.objectRef(dynId, 'Array', loc, src.labels));
      }
      // Opaque pair-iterables (`URLSearchParams`, `FormData`, `Headers`) and
      // typed iterables (`NodeList`, `HTMLCollection`, `Opaque('Array', innerType)`):
      if (src.kind === D.V.OPAQUE &&
          (src.typeName === 'URLSearchParams' || src.typeName === 'FormData' || src.typeName === 'Headers')) {
        const srcLabel = src.typeName === 'URLSearchParams' ? 'url'
          : (src.typeName === 'FormData' ? 'postMessage' : 'network');
        const pairLabels = mergeLabelSets(src.labels, D.freezeSet([srcLabel]));
        const chainIds = src.assumptionIds ? src.assumptionIds.slice() : [];
        if (src.typeName === 'URLSearchParams') {
          const a = ctx.assumptions.raise(
            sourceLabelToReason('url'),
            'iterating URLSearchParams yields attacker-controlled query entries',
            loc
          );
          chainIds.push(a.id);
          recordSourceDelivery(ctx, 'url', 'location-search', a.id);
        }
        const elem = D.opaque(chainIds, 'String', loc, pairLabels);
        const pair = allocArrayFromValues(ctx, state, instr, 'fofo', [elem, elem], 2, loc);
        const dynId = siteObjId(ctx, pair.state, instr, 'fofd');
        const dynCell = Object.freeze({
          kind: 'Array',
          fields: Object.freeze({
            '0': pair.ref,
            length: D.opaque(chainIds, 'Number', loc),
          }),
          meta: Object.freeze({
            any: pair.ref,
            widened: D.concrete(true, 'boolean', loc),
          }),
          typeName: 'Array',
          origin: loc,
        });
        const nextState = replaceHeapCell(pair.state, dynId, dynCell, false);
        return D.setReg(nextState, instr.dest, D.objectRef(dynId, 'Array', loc, pairLabels));
      }
      const a = ctx.assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'for-of iterates an opaque or non-array iterable — over-approximated trip count and element',
        loc
      );
      const elemType = (src.kind === D.V.OPAQUE && src.innerType && dbType(ctx.typeDB, src.innerType))
        ? src.innerType
        : (src.kind === D.V.OPAQUE ? iteratedElementType(ctx, src.typeName) : null);
      let out = D.opaque([a.id, ...(src.assumptionIds || [])], 'Array', loc, src.labels);
      if (elemType) out = Object.freeze(Object.assign({}, out, { innerType: elemType }));
      return D.setReg(state, instr.dest, out);
    }
    if (instr.castKind === 'forInKeys') {
      const loc = instrLoc(ctx, instr);
      if (src && src.kind === D.V.OBJECT && src.objId) {
        const pc = D.overlayGet(state.heap, src.objId);
        if (pc && pc.kind === 'Proxy') {
          const chain = resolveProxyChain(state, src, 'ownKeys');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          }
          if (chain.revoked) state = markMayThrow(state);
          if (chain.traps.length > 0 && chain.targets.length === 0) {
            let trapVal = null;
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
              state = r.state;
              trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
            }
            if (trapVal) return D.setReg(state, instr.dest, trapVal);
          }
          if (chain.targets.length > 0) {
            const unwrapped = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
            const tInfo = forInKeys(state, unwrapped);
            if (tInfo) return D.setReg(state, instr.dest, wrapForInInfo(tInfo, loc));
          }
        }
      }
      return applyForInKeysSync(ctx, state, instr, src, loc);
    }
    if (instr.castKind === 'closeIterator') {
      const loc = instrLoc(ctx, instr);
      if (src && src.kind !== D.V.BOTTOM) {
        const variants = D.disjunctVariants(src);
        for (let vi = 0; vi < variants.length; vi++) {
          const v = variants[vi];
          if (!v || v.kind !== D.V.OBJECT || !v.objId) continue;
          const cell = D.overlayGet(state.heap, v.objId);
          const iterObj = cell ? D.cellMeta(cell, 'iteratorObj') : null;
          if (!iterObj || iterObj.kind === D.V.BOTTOM) continue;
          const iterVars = D.disjunctVariants(iterObj);
          for (let ii = 0; ii < iterVars.length; ii++) {
            const iv = iterVars[ii];
            if (!iv || iv.kind !== D.V.OBJECT || !iv.objId) continue;
            let retFn = null;
            const ic = D.overlayGet(state.heap, iv.objId);
            if (ic && ic.kind === 'Proxy') {
              const chain = resolveProxyChain(state, iv, 'get');
              if (chain.revoked) state = markMayThrow(state);
              for (let ti = 0; ti < chain.traps.length; ti++) {
                const tr = chain.traps[ti];
                const trRes = await invokeCalleeValue(
                  ctx, state, instr, tr.trap, tr.handler,
                  [tr.target, D.concrete('return', 'string', loc), iv], loc
                );
                state = trRes.state;
                if (trRes.value && trRes.value.kind !== D.V.BOTTOM) {
                  retFn = retFn ? D.join(retFn, trRes.value, ctx.typeDB) : trRes.value;
                }
              }
              for (let ti = 0; ti < chain.targets.length; ti++) {
                const tv = propLookupForVariant(ctx, state, chain.targets[ti], { propName: 'return' }, loc);
                if (tv && tv.kind !== D.V.BOTTOM) {
                  retFn = retFn ? D.join(retFn, tv, ctx.typeDB) : tv;
                }
              }
            } else {
              retFn = propLookupForVariant(ctx, state, iv, { propName: 'return' }, loc);
            }
            if (!retFn || retFn.kind === D.V.BOTTOM ||
                (retFn.kind === D.V.CONCRETE && retFn.value == null)) {
              continue;
            }
            if (resolveCallableTargets(ctx, state, retFn, loc, null).targets.length > 0) {
              const r = await invokeCalleeValue(ctx, state, instr, retFn, iv, [], loc);
              state = r.state;
              if (instr.forAwait && r.value && r.value.rejectionValue) {
                state = D.addPendingThrown(state, r.value.rejectionValue, ctx.typeDB);
              }
            }
          }
        }
      }
      return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
    }
    return D.setReg(state, instr.dest, src);
  }

  function wrapForInInfo(fi, loc) {
    if (!fi) return null;
    if (fi.keyLists && fi.keyLists.length > 1) {
      return D.disjunct(fi.keyLists.map(kl => D.keyList(kl.keys, kl.isArray, loc, kl.dynTailKeys || null)), loc);
    }
    return D.keyList(fi.keys, fi.isArray, loc, fi.dynTailKeys || null);
  }

  function applyForInKeysSync(ctx, state, instr, src, loc) {
    const info = forInKeys(state, src, ctx);
    if (info) {
      return D.setReg(state, instr.dest, wrapForInInfo(info, loc));
    }
      const a = ctx.assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'for-in enumerates property names of an opaque or dynamic object',
        loc
      );
      let keyLabels = (src && src.labels && src.labels.size > 0) ? src.labels : null;
      // ECMA-262 §14.7.5.6 (EnumerateObjectProperties): `for..in` enumerates
      // ONLY enumerable own and inherited string keys; built-in Object.prototype /
      // Array.prototype / Function.prototype properties (`__proto__`, `constructor`,
      // `prototype`) are non-enumerable. A `for..in` key can equal one of these
      // special names only if `src` has a non-Object/Proxy/unknown-proto/opaqueSource
      // variant, an own enumerable field of that name, a widened `any` slot, or a
      // `computedWrite` whose `computedWriteKey` does not exclude it.
      const writtenKeyMayEqual = (kv, propName, guardFact) => {
        if (!kv || kv.kind === D.V.BOTTOM) return false;
        if (kv.kind === D.V.DISJUNCT && Array.isArray(kv.variants)) {
          return kv.variants.some((v) => writtenKeyMayEqual(v, propName, guardFact));
        }
        if (kv.kind === D.V.CONCRETE) return String(kv.value) === propName;
        if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
          return kv.values.some((x) => String(x) === propName);
        }
        if (kv.kind === D.V.INTERVAL) return false;
        if (kv.kind === D.V.OPAQUE && kv.typeName &&
            kv.typeName !== 'String' && kv.typeName !== 'Object') {
          return false;
        }
        if (kv.sanitizedFor && (kv.sanitizedFor.has(guardFact) || kv.sanitizedFor.has('num'))) return false;
        return true;
      };
      const cellCanEnumSpecial = (c, propName, guardFact) => {
        if (!c || c.kind === 'Proxy' || c.protoUnknown ||
            D.cellMeta(c, 'opaqueSource') ||
            (c.kind !== 'Array' && c.kind !== 'array' && D.cellMeta(c, 'any'))) {
          return true;
        }
        if (((c.fields && hasOwn(c.fields, propName)) ||
             (c.getters && hasOwn(c.getters, propName))) &&
            !(c.nonEnum && c.nonEnum.has(propName))) {
          return true;
        }
        if (D.cellMeta(c, 'computedWrite')) {
          const cwk = D.cellMeta(c, 'computedWriteKey');
          if (!cwk || writtenKeyMayEqual(cwk, propName, guardFact)) return true;
        }
        return false;
      };
      const BUILTIN_CTOR_GLOBAL_NAMES = {
        GlobalObjectCtor: 'Object',
        GlobalArrayCtor: 'Array',
        GlobalFunctionCtor: 'Function',
        GlobalStringCtor: 'String',
        GlobalNumber: 'Number',
        GlobalBoolean: 'Boolean',
        GlobalRegExpCtor: 'RegExp',
        GlobalDateCtor: 'Date',
        GlobalErrorCtor: 'Error',
        GlobalPromiseCtor: 'Promise',
        GlobalMapCtor: 'Map',
        GlobalSetCtor: 'Set',
        GlobalWeakMapCtor: 'WeakMap',
        GlobalWeakSetCtor: 'WeakSet',
        GlobalSymbolCtor: 'Symbol',
        GlobalBigIntCtor: 'BigInt',
      };
      let canEnumProto = !(src && state && state.heap);
      let canEnumCtor = canEnumProto;
      let canEnumPrototype = canEnumProto;
      if (src && state && state.heap) {
        const seenCellIds = new Set();
        const cellWork = [];
        const srcVars = D.disjunctVariants(src);
        let sawAnyObj = false;
        let sawJsonArray = false;
        let sawAnyNonNullish = false;
        let allShadowPrototype = true;
        for (let vi = 0; vi < srcVars.length; vi++) {
          const vv = srcVars[vi];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.labels && vv.labels.size > 0) keyLabels = mergeLabelSets(keyLabels, vv.labels);
          if (vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined)) continue;
          sawAnyNonNullish = true;
          if (vv.kind === D.V.OBJECT && vv.objId) {
            sawAnyObj = true;
            allShadowPrototype = false;
            if (!seenCellIds.has(vv.objId)) {
              seenCellIds.add(vv.objId);
              cellWork.push(vv.objId);
            }
          } else if (vv.kind === D.V.OPAQUE && vv.jsonDecoded && vv.typeName === 'Array' &&
              !(ctx && ctx.opaque.arrayNonIdxMutated)) {
            sawAnyObj = true;
            sawJsonArray = true;
            allShadowPrototype = false;
          } else if (vv.kind === D.V.OPAQUE && !vv.typeNames &&
              vv.typeName && hasOwn(BUILTIN_CTOR_GLOBAL_NAMES, vv.typeName)) {
            // ECMA-262 §17 / §14.7.5.6: standard built-in constructors inherit
            // from Function.prototype -> Object.prototype and have own
            // non-configurable, non-enumerable `prototype`, permanently
            // shadowing any inherited `prototype` key.
            sawAnyObj = true;
            const gcId = 'dom:global:' + BUILTIN_CTOR_GLOBAL_NAMES[vv.typeName];
            if (D.overlayGet(state.heap, gcId) && !seenCellIds.has(gcId)) {
              seenCellIds.add(gcId);
              cellWork.push(gcId);
            }
            for (const bp of ['builtin:Function.prototype', 'builtin:Object.prototype']) {
              if (!seenCellIds.has(bp)) {
                seenCellIds.add(bp);
                cellWork.push(bp);
              }
            }
          } else {
            allShadowPrototype = false;
            canEnumProto = true;
            canEnumCtor = true;
            canEnumPrototype = true;
          }
        }
        if (!sawAnyObj) {
          canEnumProto = true;
          canEnumCtor = true;
          canEnumPrototype = true;
        }
        const builtinProtos = ['builtin:Object.prototype', 'builtin:Array.prototype', 'builtin:Function.prototype'];
        let sawNullProtoOnly = cellWork.length > 0 && !sawJsonArray;
        while (cellWork.length > 0) {
          const cid = cellWork.pop();
          const c = D.overlayGet(state.heap, cid);
          if (!c) {
            if (cid === 'builtin:Object.prototype' || cid === 'builtin:Array.prototype' ||
                cid === 'builtin:Function.prototype') {
              if (cid !== 'builtin:Object.prototype') sawNullProtoOnly = false;
              continue;
            }
            sawNullProtoOnly = false;
            canEnumProto = true;
            canEnumCtor = true;
            canEnumPrototype = true;
            continue;
          }
          if (!canEnumProto && cellCanEnumSpecial(c, '__proto__', '!__proto__')) canEnumProto = true;
          if (!canEnumCtor && cellCanEnumSpecial(c, 'constructor', '!constructor')) canEnumCtor = true;
          if (!canEnumPrototype && cellCanEnumSpecial(c, 'prototype', '!prototype')) canEnumPrototype = true;
          const cwk = D.cellMeta(c, 'computedWriteKey');
          if (cwk && cwk.labels && cwk.labels.size > 0) keyLabels = mergeLabelSets(keyLabels, cwk.labels);
          const os = D.cellMeta(c, 'opaqueSource');
          if (os && os.labels && os.labels.size > 0) keyLabels = mergeLabelSets(keyLabels, os.labels);
          const anyV = D.cellMeta(c, 'any');
          if (anyV && anyV.labels && anyV.labels.size > 0) keyLabels = mergeLabelSets(keyLabels, anyV.labels);
          const ml = D.cellMeta(c, 'labels');
          if (ml && ml.size > 0) keyLabels = mergeLabelSets(keyLabels, ml);
          if (c.nullProto && !c.protoUnknown) continue;
          const ps = D.cellProtos(c);
          if (ps.length > 0 && !c.protoUnknown) {
            for (let pi = 0; pi < ps.length; pi++) {
              const p = ps[pi];
              if (typeof p === 'string') {
                if (!seenCellIds.has(p)) { seenCellIds.add(p); cellWork.push(p); }
              } else if (p !== null) {
                sawNullProtoOnly = false;
              }
            }
          } else {
            sawNullProtoOnly = false;
          }
        }
        if (!sawNullProtoOnly) {
          for (let bi = 0; bi < builtinProtos.length; bi++) {
            const bc = D.overlayGet(state.heap, builtinProtos[bi]);
            if (!bc) continue;
            if (!canEnumProto && cellCanEnumSpecial(bc, '__proto__', '!__proto__')) canEnumProto = true;
            if (!canEnumCtor && cellCanEnumSpecial(bc, 'constructor', '!constructor')) canEnumCtor = true;
            if (!canEnumPrototype && cellCanEnumSpecial(bc, 'prototype', '!prototype')) canEnumPrototype = true;
            const cwk = D.cellMeta(bc, 'computedWriteKey');
            if (cwk && cwk.labels && cwk.labels.size > 0) keyLabels = mergeLabelSets(keyLabels, cwk.labels);
            const os = D.cellMeta(bc, 'opaqueSource');
            if (os && os.labels && os.labels.size > 0) keyLabels = mergeLabelSets(keyLabels, os.labels);
          }
        }
        if (sawAnyNonNullish && allShadowPrototype) {
          canEnumPrototype = false;
        }
      }
      const forInExcl = [];
      if (!canEnumProto) forInExcl.push('!__proto__');
      if (!canEnumCtor) forInExcl.push('!constructor');
      if (!canEnumPrototype) forInExcl.push('!prototype');
      let forInOwners = null;
      if (src && src.kind !== D.V.BOTTOM) {
        const nonNullVars = D.disjunctVariants(src).filter(v =>
          v && v.kind !== D.V.BOTTOM &&
          !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
        );
        if (nonNullVars.length >= 1) {
          const allNonProxyForIn = nonNullVars.every((sv) => {
            if (sv.kind === D.V.OBJECT && sv.objId) {
              const sc = (state && state.heap) ? D.overlayGet(state.heap, sv.objId) : null;
              return !sc || sc.kind !== 'Proxy';
            }
            if (sv.kind === D.V.CONCRETE || sv.kind === D.V.ONE_OF ||
                sv.kind === D.V.INTERVAL || sv.kind === D.V.STR_PATTERN) return true;
            if (sv.kind === D.V.OPAQUE) {
              if (sv.typeName === 'String' || sv.typeName === 'Number' ||
                  sv.typeName === 'Boolean' || sv.typeName === 'Symbol' ||
                  sv.typeName === 'BigInt') return true;
              if (!sv.typeNames && sv.typeName && hasOwn(BUILTIN_CTOR_GLOBAL_NAMES, sv.typeName)) return true;
              return !!((sv.jsonDecoded || (sv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) &&
                !(ctx && ctx.opaque.metaMutated));
            }
            return false;
          });
          if (allNonProxyForIn) {
            const ids = [];
            if (nonNullVars.length === 1) {
              const sv = nonNullVars[0];
              const sc = (sv.kind === D.V.OBJECT && sv.objId && state && state.heap)
                ? D.overlayGet(state.heap, sv.objId) : null;
              if (sv.kind === D.V.OBJECT && sv.objId) {
                if (sc) D.noteAuxMetaRead(state.heap, sv.objId, D.AUX_META_IS_SUMMARY);
                if (!sc || !sc.isSummary) {
                  ids.push(sv.objId);
                }
              }
            }
            if (resolveOwnKeyRefToken && instr && instr.source != null) {
              const refTok = resolveOwnKeyRefToken(ctx, state, instr.source, true);
              if (refTok && ids.indexOf(refTok) === -1) ids.push(refTok);
            }
            if (ids.length > 0) forInOwners = D.freezeSet(ids);
          }
        }
      }
      let keySourceSym = null;
      if (src && src.kind !== D.V.BOTTOM) {
        const unwrapSym = (symName) => {
          if (!symName || !ctx || !ctx.symbols) return symName || null;
          let cur = symName;
          const seen = new Set();
          while (cur && !seen.has(cur)) {
            seen.add(cur);
            const m = ctx.symbols.table[cur];
            if (m && m.parent && m.prop === '0' && !m.splitRoot &&
                !(ctx.symbols.table[m.parent] && ctx.symbols.table[m.parent].splitRoot)) {
              cur = m.parent;
              continue;
            }
            break;
          }
          return cur;
        };
        const nonNullVars = D.disjunctVariants(src).filter(v =>
          v && v.kind !== D.V.BOTTOM &&
          !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
        );
        for (let vi = 0; vi < nonNullVars.length; vi++) {
          const sv = nonNullVars[vi];
          let cand = sv._keySourceSym || (sv.formula && sv.formula.symName) || null;
          if (!cand && sv.kind === D.V.OBJECT && sv.objId && state && state.heap) {
            const sc = D.overlayGet(state.heap, sv.objId);
            const os = sc ? D.cellMeta(sc, 'opaqueSource') : null;
            if (os) cand = os._keySourceSym || (os.formula && os.formula.symName) || null;
          }
          cand = unwrapSym(cand);
          if (!cand) continue;
          if (keySourceSym === null) keySourceSym = cand;
          else if (keySourceSym !== cand) { keySourceSym = null; break; }
        }
      }
      const dynKeysExtra = { innerType: 'String' };
      if (forInExcl.length > 0) dynKeysExtra.sanitizedFor = D.freezeSet(forInExcl);
      if (forInOwners) {
        dynKeysExtra.forInOf = forInOwners;
        dynKeysExtra.keyFresh = true;
      }
      if (keySourceSym) dynKeysExtra._keySourceSym = keySourceSym;
      const dynKeys = Object.freeze(Object.assign(
        {}, D.opaque([a.id], 'Array', loc, keyLabels), dynKeysExtra
      ));
      return D.setReg(state, instr.dest, dynKeys);
  }

  return {
    applyCast,
  };
}

module.exports = { createCast };
