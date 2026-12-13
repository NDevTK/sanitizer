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
  } = deps;

  async function applyCast(ctx, state, instr) {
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
            state = tr.state;
            pendingBox = tbox;
          }
        }
        if (pendingBox) {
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
    if (instr.castKind === 'withScope') {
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
    if (instr.castKind === 'iterItems') {
      const loc = instrLoc(ctx, instr);
      if (!src || src.kind === D.V.BOTTOM) {
        return D.setReg(state, instr.dest, src || D.bottom());
      }
      if (src.kind === D.V.CONCRETE && typeof src.value === 'string') {
        const chars = Array.from(src.value).map(ch =>
          D.concrete(ch, 'string', loc, src.labels)
        );
        const res = allocArrayFromValues(ctx, state, instr, 'iti', chars, chars.length, loc);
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
            const res = allocArrayFromValues(ctx, state, instr, 'iti', elems.items, elems.exact ? elems.items.length : null, loc);
            return D.setReg(res.state, instr.dest, res.ref);
          }
          if (cell.kind === 'Map') {
            const info = collectMapEntries(cell, loc);
            const pairs = [];
            let curState = state;
            for (let pi = 0; pi < info.entries.length; pi++) {
              const ent = info.entries[pi];
              const pairRes = allocArrayFromValues(
                ctx, curState, instr, 'itip' + pi, [ent.key, ent.val], 2, loc
              );
              curState = pairRes.state;
              pairs.push(pairRes.ref);
            }
            const res = allocArrayFromValues(ctx, curState, instr, 'iti', pairs, info.hasDynamic ? null : pairs.length, loc);
            return D.setReg(res.state, instr.dest, res.ref);
          }
          if (cell.kind === 'URLSearchParams' || cell.kind === 'FormData' || cell.kind === 'Headers') {
            const pairs = [];
            let curState = state;
            let pairIdx = 0;
            if (cell.entries) {
              for (const k in cell.entries) {
                const pairRes = allocArrayFromValues(
                  ctx, curState, instr, 'itip' + (pairIdx++),
                  [D.concrete(k, 'string', loc), cell.entries[k]], 2, loc
                );
                curState = pairRes.state;
                pairs.push(pairRes.ref);
              }
            }
            const exactWeb = !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'tainted') && !D.cellMeta(cell, 'widened');
            const res = allocArrayFromValues(ctx, curState, instr, 'iti', pairs, exactWeb ? pairs.length : null, loc);
            return D.setReg(res.state, instr.dest, res.ref);
          }
          const customIt = await materializeCustomIterable(ctx, state, instr, src, false, loc);
          if (customIt) {
            state = customIt.state;
            const res = allocArrayFromValues(ctx, state, instr, 'itic', customIt.items, customIt.exact ? customIt.items.length : null, loc);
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
      if (!src || src.kind === D.V.BOTTOM) {
        return D.setReg(state, instr.dest, D.bottom());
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
              !D.cellMeta(cell, 'widened') && cell.fields) {
            const lenV = cell.fields.length;
            if (lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
                Number.isInteger(lenV.value) && lenV.value >= 0) {
              let allMat = true;
              const arrItems = [];
              for (let ki = 0; ki < lenV.value; ki++) {
                if (!hasOwn(cell.fields, String(ki))) { allMat = false; break; }
                arrItems.push(cell.fields[String(ki)]);
              }
              if (allMat) {
                if (!isForAwait) return D.setReg(state, instr.dest, src);
                const uw = unwrapForAwaitItems(state, arrItems);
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
              !D.cellMeta(cell, 'any') && !D.cellMeta(cell, 'tainted') && !D.cellMeta(cell, 'widened')) {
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
        let joinedItem = null;
        let curState = state;
        if (cell) {
          if (cell.kind === 'Set' || cell.kind === 'Generator' || cell.kind === 'Iterator') {
            const elems = collectSetElements(cell);
            joinedItem = elems.joined || D.opaque(src.assumptionIds || [], null, loc, src.labels);
          } else if (cell.kind === 'Map' || cell.kind === 'WeakMap') {
            const info = collectMapEntries(cell, loc);
            if (info.joinedVals) {
              const pair = allocArrayFromValues(
                ctx, curState, instr, 'fofm',
                [info.joinedKeys || D.opaque([], null, loc), info.joinedVals], 2, loc
              );
              curState = pair.state;
              joinedItem = pair.ref;
            }
          } else if (cell.kind === 'URLSearchParams' || cell.kind === 'FormData' || cell.kind === 'Headers') {
            const fallbackLabel = cell.kind === 'URLSearchParams' ? 'url'
              : (cell.kind === 'FormData' ? 'postMessage' : 'network');
            let jK = null, jV = null;
            if (cell.entries) {
              for (const k in cell.entries) {
                const kv = D.concrete(k, 'string', loc);
                jK = jK ? D.join(jK, kv) : kv;
                jV = jV ? D.join(jV, cell.entries[k]) : cell.entries[k];
              }
            }
            const anyVal = D.cellMeta(cell, 'any');
            if (anyVal) {
              jK = jK ? D.join(jK, D.opaque([], 'String', loc)) : D.opaque([], 'String', loc);
              jV = jV ? D.join(jV, anyVal) : anyVal;
            }
            if (D.cellMeta(cell, 'tainted')) {
              const tv = D.opaque(src.assumptionIds || [], 'String', loc,
                mergeLabelSets(src.labels, D.freezeSet([fallbackLabel])));
              jK = jK ? D.join(jK, tv) : tv;
              jV = jV ? D.join(jV, tv) : tv;
            }
            if (jV) {
              const pair = allocArrayFromValues(
                ctx, curState, instr, 'fofw',
                [jK || D.opaque([], 'String', loc), jV], 2, loc
              );
              curState = pair.state;
              joinedItem = pair.ref;
            }
          } else {
            if (cell.fields) {
              for (const k in cell.fields) {
                if (k === 'length') continue;
                const fv = cell.fields[k];
                if (fv) joinedItem = joinedItem ? D.join(joinedItem, fv) : fv;
              }
            }
            const anyVal = D.cellMeta(cell, 'any');
            if (anyVal) joinedItem = joinedItem ? D.join(joinedItem, anyVal) : anyVal;
            const opqVal = D.cellMeta(cell, 'opaqueSource');
            if (opqVal) joinedItem = joinedItem ? D.join(joinedItem, opqVal) : opqVal;
          }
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
            if (tInfo) return D.setReg(state, instr.dest, D.keyList(tInfo.keys, tInfo.isArray, loc));
          }
        }
      }
      const info = forInKeys(state, src);
      if (info) {
        return D.setReg(state, instr.dest, D.keyList(info.keys, info.isArray, loc));
      }
      const a = ctx.assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'for-in enumerates property names of an opaque or dynamic object',
        loc
      );
      return D.setReg(state, instr.dest, D.opaque([a.id], null, loc, src && src.labels));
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

  return {
    applyCast,
  };
}

module.exports = { createCast };
