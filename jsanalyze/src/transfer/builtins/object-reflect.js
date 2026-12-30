// transfer/builtins/object-reflect.js — Proxy.revocable, Reflect.*, and Object.prototype.* builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const GEN = require('../../generations.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const { accessorClosures, materializeProtoTargetCell } = require('../primitives.js');
const { buildComputedWriteMetaPatch } = require('../props/helpers.js');
const { valueMayBeCallable } = require('../props/json-closure.js');
const { noteAccessorClosures } = require('../effects.js');
const { profilerRecordPrecisionEvent, profilerRecordComputedWrite } = require('../../pipeline/context.js');
function createObjectReflectProto(deps, descHelpers, protoMeta) {
  const {
    hasOwn, unwrapPromiseValue, collectReachableHeapTaint, extractStringCandidates,
    evalObjectHasKey, deletePropFromObjectCell, propLookupForVariant, writePropCore,
    recordDynamicOpaqueWrite, replaceHeapCell, writeHeapCell, invokeCalleeValue,
    expandSpreadArgs, applyConstructValue, siteObjId, resolveProxyChain,
    markMayThrow, markDefiniteThrow, maybeEmitDynamicDomWriteSink, allocArrayFromValues,
    isCallableValue, resolveDynRef, coerceObjectToPrimitive,
  } = deps;
  const {
    isConcreteRegex, closureBuiltinProtoId, builtinProtoParent, isDefPrimitive,
    isDefInvalidProto, classifyNonObjectThrow, classifyInvalidProtoThrow, definePropertyOnTarget,
    defineDynamicPropOnTargets,
  } = descHelpers;

  function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin) {
    if (tvBuiltin === 'Proxy' && m === 'revocable') {
      const pTarget = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
      const pHandler = unwrapPromiseValue(effectiveArgs[1]) || D.concrete(undefined, undefined, loc);
      const hBaseM = (pHandler && pHandler.kind === D.V.OBJECT && typeof pHandler.objId === 'string')
        ? /^O:[^:]+:(i\d+|u\d+)/.exec(pHandler.objId)
        : null;
      const hSuf = hBaseM ? ('_' + hBaseM[1]) : '';
      const proxyId = siteObjId(ctx, state, instr, 'prxp' + hSuf);
      const pMeta = Object.create(null);
      pMeta.proxyTarget = pTarget;
      pMeta.proxyHandler = pHandler;
      pMeta.revoked = D.concrete(false, 'boolean', loc);
      state = writeHeapCell(state, proxyId, Object.freeze({
        kind: 'Proxy',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze(pMeta),
        typeName: pTarget.typeName || null,
        origin: loc,
      }));
      if (ctx) {
        ctx.tamper.accessorSlotKeysWildcard = true;
        ctx.tamper.hasProxy = true;
      }
      let proxyRef = D.objectRef(proxyId, pTarget.typeName || null, loc);
      if (pTarget.labels && pTarget.labels.size > 0) proxyRef = D.withLabels(proxyRef, pTarget.labels);
      if (pTarget.assumptionIds && pTarget.assumptionIds.length > 0) proxyRef = D.withAssumptionIds(proxyRef, pTarget.assumptionIds);
      const wrapId = siteObjId(ctx, state, instr, 'prxr' + hSuf);
      const wFields = Object.create(null);
      wFields.proxy = proxyRef;
      wFields.revoke = Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), {
        _proxyRevokeTarget: proxyId,
        entityId: 'prxrev:' + proxyId,
      }));
      state = writeHeapCell(state, wrapId, Object.freeze({
        kind: 'Object', fields: Object.freeze(wFields), typeName: null, origin: loc,
      }));
      return { state, value: D.objectRef(wrapId, null, loc) };
    }

    // --- 4b. Reflect static methods ---
    if (tvBuiltin === 'Reflect') {
      if (m === 'get' || m === 'set' || m === 'has' || m === 'ownKeys' ||
          m === 'defineProperty' || m === 'deleteProperty' ||
          m === 'getOwnPropertyDescriptor' || m === 'getPrototypeOf' ||
          m === 'setPrototypeOf' || m === 'isExtensible' || m === 'preventExtensions') {
        const rawTgt = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        const tgtNonObj = classifyNonObjectThrow(rawTgt);
        if (tgtNonObj === 'definite') {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (tgtNonObj === 'may') state = markMayThrow(state);
      }
      if (m === 'getPrototypeOf') {
        return protoMeta.handle(ctx, state, instr, effectiveArgs, loc, weak, 'getPrototypeOf');
      }
      if (m === 'isExtensible') {
        return protoMeta.handle(ctx, state, instr, effectiveArgs, loc, weak, 'isExtensible');
      }
      if (m === 'getOwnPropertyDescriptor') {
        return protoMeta.handle(ctx, state, instr, effectiveArgs, loc, weak, 'getOwnPropertyDescriptor');
      }
      if (m === 'get' || m === 'set' || m === 'has' || m === 'ownKeys' ||
          m === 'defineProperty' || m === 'setPrototypeOf' || m === 'preventExtensions' ||
          m === 'apply' || m === 'construct' || m === 'deleteProperty') {
      return (async () => {
      if (m === 'get') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        const hasReceiver = effectiveArgs.length >= 3;
        const receiverVal = hasReceiver ? unwrapPromiseValue(effectiveArgs[2]) : target;
        if (!target || target.kind === D.V.BOTTOM) {
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        if (keyCands.length > 0) {
          let joined = null;
          const accNs = isSymKey ? 'symbol' : 'field';
          for (const ks of keyCands) {
            const lookupInstr = isSymKey ? { propName: ks, propKind: 'symbol' } : { propName: ks };
            const readOne = async (tgtObj, rcv) => {
              const getters = accessorClosures(state, tgtObj, 'get', ks, accNs);
              if (getters.length > 0) {
                let gOut = null;
                for (let gi = 0; gi < getters.length; gi++) {
                  const r = await invokeCalleeValue(ctx, state, instr, getters[gi], rcv, [], loc);
                  state = r.state;
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    gOut = gOut ? D.join(gOut, r.value, ctx.typeDB) : r.value;
                  }
                }
                return gOut || D.concrete(undefined, undefined, loc);
              }
              return propLookupForVariant(ctx, state, tgtObj, lookupInstr, loc);
            };
            const tVars = D.disjunctVariants(target);
            let anyRevokedDefThrow = false;
            let anyVariantSucceeded = false;
            for (const tgt of tVars) {
              if (isDefPrimitive(tgt)) continue;
              const effRcv = hasReceiver ? receiverVal : tgt;
              if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                const tc = D.overlayGet(state.heap, tgt.objId);
                if (tc && tc.kind === 'Proxy') {
                  const chain = resolveProxyChain(state, tgt, 'get');
                  if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                    if (tVars.length === 1) {
                      return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                    }
                    anyRevokedDefThrow = true;
                    state = markMayThrow(state);
                    continue;
                  }
                  anyVariantSucceeded = true;
                  if (chain.revoked) state = markMayThrow(state);
                  for (const tr of chain.traps) {
                    const trapRcv = hasReceiver ? receiverVal : tr.proxy;
                    const trapKey = isSymKey ? keyVal : D.concrete(ks, 'string', loc);
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler,
                      [tr.target, trapKey, trapRcv], loc);
                    state = r.state;
                    joined = joined ? D.join(joined, r.value, ctx.typeDB) : r.value;
                  }
                  for (const pt of chain.targets) {
                    const pv = await readOne(pt, effRcv);
                    joined = joined ? D.join(joined, pv, ctx.typeDB) : pv;
                  }
                  continue;
                }
              }
              anyVariantSucceeded = true;
              const v = await readOne(tgt, effRcv);
              joined = joined ? D.join(joined, v, ctx.typeDB) : v;
            }
            if (!anyVariantSucceeded && anyRevokedDefThrow) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
          }
          return { state, value: joined || D.concrete(undefined, undefined, loc) };
        }
        const reached = collectReachableHeapTaint(state, [target]);
        return { state, value: D.opaque(reached.chainIds, null, loc, reached.labels) };
      }
      if (m === 'set') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        const val = effectiveArgs[2] || D.concrete(undefined, undefined, loc);
        const receiver = effectiveArgs.length >= 4 ? unwrapPromiseValue(effectiveArgs[3]) : undefined;
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        if (target && target.kind !== D.V.BOTTOM && keyCands.length > 0) {
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
          const w = targetVariants.length > 1 || keyCands.length > 1;
          for (const ks of keyCands) {
            for (const tgt of targetVariants) {
              state = await writePropCore(ctx, state, tgt, ks, val, loc, w, isSymKey ? 'symbol' : undefined, receiver);
            }
          }
        } else if (target && target.kind !== D.V.BOTTOM) {
          const writeTgt = receiver || target;
          const targetVariants = D.disjunctVariants(writeTgt).filter(v => !isDefPrimitive(v));
          const isSingleDomTarget = targetVariants.length === 1;
          for (const tgt of targetVariants) {
            if (tgt && tgt.kind === D.V.OPAQUE) {
              if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                maybeEmitDynamicDomWriteSink(ctx, tgt, val, loc, 'Reflect.set(<dynamic>)');
              }
              state = recordDynamicOpaqueWrite(ctx, state, tgt, keyVal, val, loc, isSingleDomTarget);
            } else if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
              if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
              const tc = D.overlayGet(state.heap, tgt.objId);
              if (tc && !tc.frozen) {
                const keyMetaVal = D.coercePropertyKeyForMeta(keyVal, loc, ctx ? ctx.typeDB : null);
                const metaPatch = buildComputedWriteMetaPatch(tc, val, keyMetaVal, loc, ctx ? ctx.typeDB : null, ctx, valueMayBeCallable(state, val));
                if (ctx && ctx.profiler) {
                  profilerRecordComputedWrite(ctx.profiler, 'computedWrite', tgt.objId, metaPatch.computedWriteKey, metaPatch.computedWrite, loc);
                }
                if (receiver && !(keyVal && keyVal.sanitizedFor && keyVal.sanitizedFor.has('!__proto__'))) {
                  metaPatch.definedOwnProto = D.concrete(true, 'boolean', loc);
                }
                const updated = D.cellPatchMaps(tc, { meta: metaPatch });
                state = replaceHeapCell(state, tgt.objId, updated, true);
              }
            }
          }
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'has') {
        let target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        if (target && target.kind === D.V.OBJECT && target.objId) {
          const tc = D.overlayGet(state.heap, target.objId);
          if (tc && tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'has');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            let trapOut = null;
            for (const trEntry of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, trEntry.trap, trEntry.handler, [trEntry.target, keyVal], loc);
              state = r.state;
              const tr = D.truthiness(r.value);
              const outB = tr !== null ? D.withFormula(D.concrete(tr, 'boolean', loc), SMT.mkConst(tr)) : D.opaque([], 'Boolean', loc);
              trapOut = trapOut ? D.join(trapOut, outB, ctx.typeDB) : outB;
            }
            if (chain.targets.length === 0) {
              return { state, value: trapOut || D.opaque([], 'Boolean', loc) };
            }
            target = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
            const hr = evalObjectHasKey(state, target, keyVal, true, loc, ctx.typeDB);
            const finalVal = trapOut && hr ? D.join(trapOut, hr, ctx.typeDB) : (hr || trapOut || D.opaque([], 'Boolean', loc));
            return { state, value: finalVal };
          }
        }
        const hr = evalObjectHasKey(state, target, keyVal, true, loc, ctx.typeDB);
        return { state, value: hr || D.opaque([], 'Boolean', loc) };
      }
      if (m === 'ownKeys') {
        let target = unwrapPromiseValue(effectiveArgs[0]);
        if (target && target.kind === D.V.OBJECT && target.objId) {
          let tc = D.overlayGet(state.heap, target.objId);
          if (tc && tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'ownKeys');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            if (chain.traps.length > 0 && chain.targets.length === 0) {
              let trapVal = null;
              for (const tr of chain.traps) {
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                state = r.state;
                trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
              }
              return { state, value: trapVal || D.opaque([], 'Array', loc) };
            }
            const nextTgt = chain.targets[0];
            tc = (nextTgt && nextTgt.kind === D.V.OBJECT && nextTgt.objId)
              ? D.overlayGet(state.heap, nextTgt.objId)
              : null;
          }
          if (tc) {
            const items = [];
            const seenStr = new Set();
            const collectStr = (mp) => {
              if (!mp) return;
              for (const k in mp) {
                if (seenStr.has(k)) continue;
                seenStr.add(k);
                items.push(D.concrete(k, 'string', loc));
              }
            };
            collectStr(tc.fields);
            collectStr(tc.getters);
            collectStr(tc.setters);
            const seenSym = new Set();
            const collectSym = (mp) => {
              if (!mp) return;
              for (const k in mp) {
                if (seenSym.has(k)) continue;
                seenSym.add(k);
                items.push(Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: k })));
              }
            };
            collectSym(tc.symbols);
            collectSym(tc.symbolGetters);
            collectSym(tc.symbolSetters);
            const res = allocArrayFromValues(ctx, state, instr, 'rok', items, items.length, loc);
            return { state: res.state, value: res.ref };
          }
        }
        const res = allocArrayFromValues(ctx, state, instr, 'rok', [], null, loc);
        return { state: res.state, value: res.ref };
      }
      if (m === 'defineProperty') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
        const descVal = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : D.concrete(undefined, undefined, loc);
        const descNonObj = classifyNonObjectThrow(descVal);
        if (descNonObj === 'definite') {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (descNonObj === 'may') state = markMayThrow(state);
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        const hasDynamicKey = !isSymKey && (keyCands.length === 0 ||
          D.disjunctVariants(keyVal).some(v => v && v.kind !== D.V.BOTTOM && extractStringCandidates(v).length === 0));
        const tVars = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
        if (tVars.length > 0 && keyCands.length > 0) {
          const statusBox = { ok: undefined };
          const w = hasDynamicKey || tVars.length > 1 || keyCands.length > 1;
          for (const ks of keyCands) {
            for (const tgt of tVars) {
              state = await definePropertyOnTarget(ctx, state, instr, tgt, ks, descVal, loc, w, isSymKey, statusBox);
              if (D.isDefiniteThrow(state)) {
                return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
              }
            }
          }
          if (!hasDynamicKey && (statusBox.ok === true || statusBox.ok === false)) {
            return { state, value: D.withFormula(D.concrete(statusBox.ok, 'boolean', loc), SMT.mkConst(statusBox.ok)) };
          }
        }
        if (tVars.length > 0 && hasDynamicKey) {
          state = await defineDynamicPropOnTargets(ctx, state, instr, tVars, keyVal, descVal, loc);
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'setPrototypeOf') {
        const origTarget = unwrapPromiseValue(effectiveArgs[0]);
        const proto = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
        const badProto = classifyInvalidProtoThrow(proto);
        if (badProto === 'definite') {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (badProto === 'may') state = markMayThrow(state);
        const protoSet = new Set();
        let protoUnknown = false;
        let protoUnbounded = false;
        let protoOpaque = null;
        for (const pv of D.disjunctVariants(proto)) {
          if (pv && pv.kind === D.V.CONCRETE && pv.value === null) protoSet.add(null);
          else if (pv && pv.kind === D.V.OBJECT && pv.objId) protoSet.add(pv.objId);
          else if (pv && pv.kind !== D.V.BOTTOM && !isDefInvalidProto(pv)) {
            protoUnknown = true;
            if (pv.kind === D.V.TOP) protoUnbounded = true;
            else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
          }
        }
        const setProtoOpaqueMeta = (cellObj) => {
          if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
            const nm = Object.assign(Object.create(null), cellObj.meta || null);
            nm.protoOpaque = protoOpaque;
            cellObj.meta = Object.freeze(nm);
          } else if (cellObj.meta && hasOwn(cellObj.meta, 'protoOpaque')) {
            const nm = Object.assign(Object.create(null), cellObj.meta);
            delete nm.protoOpaque;
            if (Object.keys(nm).length > 0) cellObj.meta = Object.freeze(nm);
            else delete cellObj.meta;
          }
        };
        let ok = undefined;
        const noteOk = (b) => { if (ok === undefined) ok = b; else if (ok !== b) ok = null; };
        const tVars = D.disjunctVariants(origTarget).filter(v => !isDefPrimitive(v));
        const isMultiTarget = weak || tVars.length > 1;
        for (let ti = 0; ti < tVars.length; ti++) {
          const target = tVars[ti];
          if (target && target.kind === D.V.OPAQUE) {
            if (!ctx.opaque.metaMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, target, null, 'Reflect.setPrototypeOf');
            }
            ctx.opaque.metaMutated = true;
            if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, target, null, 'Reflect.setPrototypeOf');
            }
            ctx.opaque.toStringTagMutated = true;
            if (!ctx.opaque.jsonOrProtoMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, target, null, 'Reflect.setPrototypeOf');
            }
            ctx.opaque.jsonOrProtoMutated = true;
          }
          const isFnTgt = !!(target && (target.kind === D.V.CLOSURE || target.boundCall) && target.fnCell);
          const tgtObjId = (target && target.kind === D.V.OBJECT && target.objId)
            ? target.objId
            : (isFnTgt ? target.fnCell : null);
          if (!tgtObjId) { noteOk(null); continue; }
          if (tgtObjId === 'builtin:Object.prototype') {
            if (protoSet.size === 1 && protoSet.has(null) && !protoUnknown) noteOk(true);
            else if (!protoSet.has(null) && !protoUnknown) noteOk(false);
            else noteOk(null);
            continue;
          }
          let tc = D.overlayGet(state.heap, tgtObjId);
          if (!tc && isFnTgt) {
            const defFnProto = target.kind === D.V.CLOSURE ? closureBuiltinProtoId(ctx, target) : 'builtin:Function.prototype';
            tc = Object.freeze({
              kind: 'object',
              fields: Object.freeze(Object.create(null)),
              typeName: 'Function',
              origin: loc,
              proto: defFnProto,
            });
            if (isMultiTarget) state = replaceHeapCell(state, tgtObjId, tc, false);
          } else if (!tc && typeof tgtObjId === 'string' &&
              (tgtObjId.startsWith('builtin:') || tgtObjId.endsWith(':proto'))) {
            tc = materializeProtoTargetCell(ctx, state, tgtObjId, loc);
            if (isMultiTarget) state = replaceHeapCell(state, tgtObjId, tc, false);
            if (tgtObjId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
          }
          if (!tc) { noteOk(null); continue; }
          if (tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'setPrototypeOf');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              if (!isMultiTarget) {
                return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              state = markMayThrow(state);
              continue;
            }
            if (chain.revoked) state = markMayThrow(state);
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, proto], loc);
              state = r.state;
              noteOk(D.truthiness(r.value));
            }
            const subWeak = isMultiTarget || chain.targets.length > 1 || chain.traps.length > 0;
            for (let ci = 0; ci < chain.targets.length; ci++) {
              const nextTgt = chain.targets[ci];
              if (!nextTgt || nextTgt.kind !== D.V.OBJECT || !nextTgt.objId) { noteOk(null); continue; }
              const ntc = D.overlayGet(state.heap, nextTgt.objId);
              if (!ntc) { noteOk(null); continue; }
              if (ntc.nonExtensible) { noteOk(null); continue; }
              const nextCellObj = Object.assign({}, ntc);
              D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
              setProtoOpaqueMeta(nextCellObj);
              if (typeof nextTgt.objId === 'string' && nextTgt.objId.startsWith('builtin:')) {
                ctx.tamper.builtinProtoTouched = true;
                ctx.opaque.metaMutated = true;
              }
              state = replaceHeapCell(state, nextTgt.objId, Object.freeze(nextCellObj), subWeak);
              noteOk(true);
            }
            continue;
          }
          if (tc.nonExtensible) {
            if (!protoUnknown && protoSet.size === 1 && !tc.protoUnknown) {
              const wantProto = Array.from(protoSet)[0];
              const curProtos = D.cellProtos(tc);
              const curSingle = curProtos.length === 1 ? curProtos[0]
                : (curProtos.length === 0 ? (tc.nullProto ? null : 'builtin:Object.prototype') : undefined);
              if (curSingle !== undefined) {
                noteOk(curSingle === wantProto);
                continue;
              }
            }
            noteOk(null);
            continue;
          }
          if (typeof tgtObjId === 'string' && tgtObjId.startsWith('builtin:')) {
            ctx.tamper.builtinProtoTouched = true;
            ctx.opaque.metaMutated = true;
          }
          const nextCellObj = Object.assign({}, tc);
          D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
          setProtoOpaqueMeta(nextCellObj);
          state = replaceHeapCell(state, tgtObjId, Object.freeze(nextCellObj), isMultiTarget);
          noteOk(true);
        }
        if (ok === true || ok === false) {
          return { state, value: D.withFormula(D.concrete(ok, 'boolean', loc), SMT.mkConst(ok)) };
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'preventExtensions') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        let ok = undefined;
        const noteOk = (b) => { if (ok === undefined) ok = b; else if (ok !== b) ok = null; };
        const tVars = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
        const multiTop = weak || tVars.length > 1;
        for (let ti = 0; ti < tVars.length; ti++) {
          const tgt = tVars[ti];
          // ECMA-262 §10.1.4: preventExtensions only changes [[Extensible]], never
          // [[Prototype]], own values, accessors, or Symbol properties.
          if (tgt && tgt.kind === D.V.OPAQUE) ctx.opaque.integrityMutated = true;
          if (!tgt || tgt.kind !== D.V.OBJECT || !tgt.objId) { noteOk(null); continue; }
          const isBuiltinOrProto = typeof tgt.objId === 'string' &&
            (tgt.objId.startsWith('builtin:') || tgt.objId.endsWith(':proto'));
          let tc = D.overlayGet(state.heap, tgt.objId);
          if (!tc) {
            if (!isBuiltinOrProto) { noteOk(null); continue; }
            tc = Object.freeze({
              kind: 'object',
              fields: Object.freeze(Object.create(null)),
              typeName: null,
              origin: loc,
            });
          }
          if (tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, tgt, 'preventExtensions');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              if (!multiTop) {
                return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              state = markMayThrow(state);
              continue;
            }
            if (chain.revoked) state = markMayThrow(state);
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
              state = r.state;
              noteOk(D.truthiness(r.value));
            }
            const multi = multiTop || chain.traps.length + chain.targets.length > 1;
            for (const pt of chain.targets) {
              if (pt && pt.kind === D.V.OBJECT && pt.objId) {
                const ptc = D.overlayGet(state.heap, pt.objId);
                if (ptc) {
                  state = replaceHeapCell(state, pt.objId, Object.freeze(Object.assign({}, ptc, { nonExtensible: true })), multi);
                  noteOk(true);
                } else {
                  noteOk(null);
                }
              } else {
                noteOk(null);
              }
            }
            continue;
          }
          state = replaceHeapCell(state, tgt.objId, Object.freeze(Object.assign({}, tc, { nonExtensible: true })), multiTop);
          noteOk(true);
        }
        if (ok === true || ok === false) {
          return { state, value: D.withFormula(D.concrete(ok, 'boolean', loc), SMT.mkConst(ok)) };
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'apply') {
        const fnVal = effectiveArgs[0];
        const thisArg = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
        const arrArg = effectiveArgs[2];
        const fnVars = fnVal ? D.disjunctVariants(fnVal) : [];
        const canCall = fnVars.some(v => v && (isCallableValue(ctx, v) ||
          (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown' || v.typeName === 'Function')) ||
          (v.kind === D.V.OBJECT && v.objId && (() => { const c = D.overlayGet(state.heap, v.objId); return !!(c && c.kind === 'Proxy'); })())));
        if (!canCall || !arrArg) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom(), threw: true };
        }
        const exp = await expandSpreadArgs(ctx, state, instr, [arrArg], [0], loc, { arrayLike: true });
        state = exp.state;
        if (exp.threw) return { state, value: D.bottom(), threw: true };
        return await invokeCalleeValue(ctx, state, instr, fnVal, thisArg, exp.args, loc);
      }
      if (m === 'construct') {
        const ctorVal = unwrapPromiseValue(effectiveArgs[0]);
        const arrArg = effectiveArgs[1];
        const hasNewTarget = effectiveArgs.length >= 3;
        const newTargetVal = hasNewTarget ? unwrapPromiseValue(effectiveArgs[2]) : null;
        const mayBeCtorVariant = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return false;
          if (v.kind === D.V.BOUND_METHOD) return false;
          if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
              v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST) return false;
          if (v.kind === D.V.OPAQUE && typeof v.typeName === 'string' && v.typeName.startsWith('Global') &&
              !(v.typeNames && v.typeNames.size > 1) && ctx.typeDB && ctx.typeDB.types) {
            const td = ctx.typeDB.types[v.typeName];
            if (td && !td.construct && !td.prototypeName && v.typeName !== 'GlobalAbortSignalCtor') return false;
          }
          if (v.kind === D.V.OBJECT && v.objId === 'builtin:Function.prototype') return false;
          return !!(isCallableValue(ctx, v) ||
            (v.typeName && v.typeName.startsWith('class:')) ||
            (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown' || v.typeName === 'Function')) ||
            (v.kind === D.V.OBJECT && v.objId && (() => { const c = D.overlayGet(state.heap, v.objId); return !!(c && (c.kind === 'Proxy' || c.kind === 'Class' || c.ctorFnId)); })()));
        };
        const ctorVars = ctorVal ? D.disjunctVariants(ctorVal) : [];
        const canCtor = ctorVars.some(mayBeCtorVariant);
        const ntVars = hasNewTarget ? (newTargetVal ? D.disjunctVariants(newTargetVal) : []) : null;
        const canNewTarget = !hasNewTarget || ntVars.some(mayBeCtorVariant);
        if (!canCtor || !canNewTarget || !arrArg) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom(), threw: true };
        }
        if (hasNewTarget && ntVars.some(v => v && v.kind !== D.V.BOTTOM && !mayBeCtorVariant(v))) {
          state = markMayThrow(state);
        }
        const exp = await expandSpreadArgs(ctx, state, instr, [arrArg], [0], loc, { arrayLike: true });
        state = exp.state;
        if (exp.threw) return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
        const cr = await applyConstructValue(ctx, state, instr, ctorVal, exp.args, loc, newTargetVal);
        return D.isDefiniteThrow(cr.state)
          ? { state: cr.state, value: cr.value, threw: true }
          : cr;
      }
      if (m === 'deleteProperty') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        if (target && target.kind === D.V.OBJECT && target.objId) {
          const tc = D.overlayGet(state.heap, target.objId);
          if (tc && tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'deleteProperty');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            let trapOut = null;
            const trapKey = isSymKey
              ? keyVal
              : (keyCands.length === 1
                ? D.concrete(keyCands[0], 'string', loc)
                : (keyVal || D.concrete('undefined', 'string', loc)));
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
              state = r.state;
              const tb = D.truthiness(r.value);
              const bv = tb !== null ? D.withFormula(D.concrete(tb, 'boolean', loc), SMT.mkConst(tb)) : D.opaque([], 'Boolean', loc);
              trapOut = trapOut ? D.join(trapOut, bv, ctx.typeDB) : bv;
            }
            const multi = chain.traps.length + chain.targets.length > 1 || keyCands.length !== 1;
            for (const pt of chain.targets) {
              if (pt && pt.kind === D.V.OBJECT) {
                for (let ki = 0; ki < keyCands.length; ki++) {
                  state = deletePropFromObjectCell(state, pt, keyCands[ki], multi, loc, isSymKey ? 'symbol' : undefined);
                }
              }
            }
            return { state, value: trapOut || D.opaque([], 'Boolean', loc) };
          }
          if (keyCands.length === 1) {
            const ks = keyCands[0];
            state = deletePropFromObjectCell(state, target, ks, false, loc, isSymKey ? 'symbol' : undefined);
            const afterCell = D.overlayGet(state.heap, target.objId);
            const stillPresent = !!(afterCell && (isSymKey
              ? ((afterCell.symbols && hasOwn(afterCell.symbols, ks)) ||
                 (afterCell.symbolGetters && hasOwn(afterCell.symbolGetters, ks)) ||
                 (afterCell.symbolSetters && hasOwn(afterCell.symbolSetters, ks)))
              : ((afterCell.fields && hasOwn(afterCell.fields, ks)) ||
                 (afterCell.getters && hasOwn(afterCell.getters, ks)) ||
                 (afterCell.setters && hasOwn(afterCell.setters, ks)))));
            const isNonConfig = !isSymKey && !!(afterCell && ((afterCell.nonConfig && afterCell.nonConfig.has(ks)) || (afterCell.kind === 'Array' && ks === 'length')));
            const ok = !(afterCell && (afterCell.frozen || afterCell.sealed || isNonConfig) && stillPresent);
            return { state, value: D.withFormula(D.concrete(ok, 'boolean', loc), SMT.mkConst(ok)) };
          }
          if (keyCands.length > 1) {
            for (let ki = 0; ki < keyCands.length; ki++) {
              state = deletePropFromObjectCell(state, target, keyCands[ki], true, loc, isSymKey ? 'symbol' : undefined);
            }
          } else if (tc && !tc.frozen && !tc.sealed && !D.cellMeta(tc, 'hasDeletedProp')) {
            state = replaceHeapCell(state, target.objId, D.cellWithMeta(tc, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
          }
        } else if (ctx && !isSymKey && target) {
          for (const tv of D.disjunctVariants(target)) {
            if (!tv || tv.kind === D.V.BOTTOM || tv.kind === D.V.OBJECT) continue;
            if (tv.kind === D.V.TOP || tv.kind === D.V.BOUND_METHOD || (tv.kind === D.V.OPAQUE && !tv.domCell &&
                (tv.jsonDecoded || tv.jsonOrProto || !tv.typeName || tv.typeName === 'Object' || tv.typeName === 'Array' ||
                 tv.typeName === 'Function' || (typeof tv.typeName === 'string' && tv.typeName.startsWith('Global'))))) {
              ctx.opaque.jsonPropDeleted = true;
              ctx.opaque.jsonPropDeletedEpoch = (ctx.opaque.jsonPropDeletedEpoch || 0) + 1;
              state = D.stripKeyFreshFromState(state, true);
              if ((tv.kind === D.V.TOP || (!tv.notArray && (!tv.typeName || tv.typeName === 'Object' || tv.typeName === 'Array'))) &&
                  (keyCands.length === 0 || keyCands.some(pn => /^(?:0|[1-9]\d*)$/.test(pn) && Number(pn) < 4294967295))) {
                ctx.opaque.arraySparseMutated = true;
              }
            }
          }
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      })();
      }
    }

    // --- 4b0. ECMA-262 §B.2.2.1 Object.prototype.__proto__ getter/setter ---
    if (m === '__getProto__') {
      return protoMeta.handle(ctx, state, instr, [tv], loc, weak, 'getPrototypeOf');
    }
    if (m === '__setProto__') {
      const protoArg = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
      return protoMeta.handle(ctx, state, instr, [tv, protoArg], loc, weak, 'setPrototypeOf');
    }

    // Helper for correlating branch-confirmed `hasOwnProperty` / `Object.hasOwn`
    // facts stored in `state.dynIdx` under `'own:<ref>\0lit:<ks>'`.
    const hasConfirmedOwnKey = (ks) => {
      if (!state.dynIdx || !resolveDynRef || !instr || instr.thisArg == null) return false;
      const oRef = resolveDynRef(ctx, state, instr.thisArg);
      if (!oRef || !oRef.key) return false;
      const dk = 'own:' + oRef.key + '\0lit:' + ks;
      const entry = state.dynIdx[dk];
      if (entry && ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(dk)) {
        if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
        ctx.walk.entryDynIdxHitKeys.add(dk);
      }
      return !!(entry && entry.val && entry.val.kind === D.V.CONCRETE && entry.val.value === true &&
        (!entry.refMarker || GEN.refinementLive(ctx, entry.refMarker)));
    };
    // ECMA-262 §20.1.3.4 + §25.5.1: true iff every variant of `recv` guarantees
    // that if `ks` is an own property of `recv`, it has `[[Enumerable]]: true`.
    const ownKeyAlwaysEnumerable = (recv, ks) => {
      if (!recv || recv.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(recv);
      if (vs.length === 0) return false;
      const db = ctx && ctx.typeDB;
      const isBuiltinNonEnum = (ks === 'length' || ks === 'name' || ks === 'prototype' ||
        ks === 'arguments' || ks === 'caller' || ks === 'constructor' || ks === '__proto__' ||
        ks === '__defineGetter__' || ks === '__defineSetter__' ||
        ks === '__lookupGetter__' || ks === '__lookupSetter__' ||
        ks === 'toString' || ks === 'toLocaleString' || ks === 'valueOf' ||
        ks === 'hasOwnProperty' || ks === 'isPrototypeOf' || ks === 'propertyIsEnumerable' ||
        !!(db && db.types && (TDB.lookupMethod(db, 'Object', ks) ||
          TDB.lookupMethod(db, 'Array', ks) || TDB.lookupMethod(db, 'Function', ks))));
      for (let i = 0; i < vs.length; i++) {
        const v = vs[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE) {
          if (typeof v.value === 'string' && ks === 'length') return false;
          continue;
        }
        if (v.kind === D.V.ONE_OF) {
          if (ks === 'length' && Array.isArray(v.values) && v.values.some(x => typeof x === 'string')) return false;
          continue;
        }
        if (v.kind === D.V.INTERVAL) continue;
        if (v.kind === D.V.STR_PATTERN) { if (ks === 'length') return false; continue; }
        if (v.kind === D.V.OBJECT && v.objId) {
          if (typeof v.objId === 'string' && v.objId.startsWith('builtin:')) {
            if ((v.objId !== 'builtin:Object.prototype' && v.objId !== 'builtin:Array.prototype' &&
                 v.objId !== 'builtin:Function.prototype') || isBuiltinNonEnum) return false;
            const bc = D.overlayGet(state.heap, v.objId);
            if (bc && ((bc.nonEnum && bc.nonEnum.has(ks)) || D.cellMeta(bc, 'hasNonEnumWrite'))) return false;
            continue;
          }
          const c = D.overlayGet(state.heap, v.objId);
          if (!c || c.kind === 'Proxy' || c.kind === 'Arguments') return false;
          if (c.nonEnum && c.nonEnum.has(ks)) return false;
          if (D.cellMeta(c, 'hasNonEnumWrite')) return false;
          if ((c.kind === 'Array' || c.kind === 'String' || v.typeName === 'Array' || v.typeName === 'String') && ks === 'length') return false;
          if ((c.kind === 'Function' || (v.typeName && v.typeName.startsWith('class:'))) && isBuiltinNonEnum) return false;
          continue;
        }
        if (v.kind === D.V.OPAQUE) {
          if (ctx && ctx.opaque.nonEnumMutated) return false;
          if (v.typeName === 'String' && ks === 'length') return false;
          if (v.typeName === 'Array' && ks === 'length') return false;
          if (v.jsonDecoded) {
            if (v.typeName === 'Object' && v.notArray) continue;
            if (ks !== 'length') continue;
            return false;
          }
          if (v.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
            if (v.typeName === 'Object' && v.notArray) continue;
            if (!isBuiltinNonEnum) continue;
          }
          return false;
        }
        return false;
      }
      return true;
    };

    // --- 4b1. Object.prototype.hasOwnProperty (`obj.hasOwnProperty(k)`) ---
    if (m === 'hasOwnProperty' && effectiveArgs.length >= 1) {
      const keyArg0 = unwrapPromiseValue(effectiveArgs[0]);
      const finishHasOwn = (st, keyArg) => {
        if (tv && tv.kind === D.V.OBJECT && tv.objId) {
          const pc = D.overlayGet(st.heap, tv.objId);
          if (pc && pc.kind === 'Proxy') {
            return protoMeta.handle(ctx, st, instr, [tv, keyArg], loc, weak, 'hasOwn');
          }
        }
        const resVal = evalObjectHasKey(st, tv, keyArg, false, loc, ctx.typeDB, ctx);
        if (resVal) return { state: st, value: resVal };
        if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null &&
            typeof keyArg.value !== 'object' && typeof keyArg.value !== 'function' &&
            hasConfirmedOwnKey(String(keyArg.value))) {
          return { state: st, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
        }
        return null;
      };
      if (coerceObjectToPrimitive && keyArg0 &&
          D.disjunctVariants(keyArg0).some(kv => kv && kv.kind === D.V.OBJECT)) {
        return (async () => {
          const kr = await coerceObjectToPrimitive(ctx, state, instr, keyArg0, 'string', loc);
          state = kr.state;
          if (kr.threw) {
            return { state, value: D.bottom(), threw: true, thrownValue: kr.thrownValue };
          }
          return await finishHasOwn(state, kr.value);
        })();
      }
      const syncHo = finishHasOwn(state, keyArg0);
      if (syncHo) return syncHo;
    }
    // --- 4b1b. Object.prototype.propertyIsEnumerable (`obj.propertyIsEnumerable(k)`) ---
    if (m === 'propertyIsEnumerable') {
      const keyArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      if (tv && tv.kind === D.V.OBJECT && tv.objId) {
        const pc = D.overlayGet(state.heap, tv.objId);
        if (pc && pc.kind === 'Proxy') {
          return (async () => {
            const chain = resolveProxyChain(state, tv, 'getOwnPropertyDescriptor');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            const isSym = !!(keyArg && keyArg.kind === D.V.OPAQUE && keyArg.typeName === 'Symbol');
            const trapKey = (!isSym && keyArg && keyArg.kind === D.V.CONCRETE && typeof keyArg.value !== 'string')
              ? D.concrete(String(keyArg.value), 'string', loc, keyArg.labels)
              : (keyArg || D.concrete('undefined', 'string', loc));
            let acc = null;
            for (let ti = 0; ti < chain.traps.length; ti++) {
              const tr = chain.traps[ti];
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
              state = r.state;
              let ev = D.opaque([], 'Boolean', loc);
              const dv = unwrapPromiseValue(r.value);
              if (dv && dv.kind === D.V.CONCRETE && dv.value === undefined) {
                ev = D.concrete(false, 'boolean', loc);
              } else if (dv && dv.kind === D.V.OBJECT && dv.objId) {
                const dc = D.overlayGet(state.heap, dv.objId);
                if (dc && dc.fields && hasOwn(dc.fields, 'enumerable')) {
                  const trb = D.truthiness(dc.fields.enumerable);
                  if (trb !== null) ev = D.concrete(trb, 'boolean', loc);
                }
              }
              acc = acc ? D.join(acc, ev) : ev;
            }
            for (let ti = 0; ti < chain.targets.length; ti++) {
              const pt = chain.targets[ti];
              const res = await handle(ctx, state, instr, pt, [keyArg], loc, true, 'propertyIsEnumerable');
              if (res) {
                state = res.state;
                acc = acc ? D.join(acc, res.value) : res.value;
              }
            }
            return { state, value: acc || D.opaque([], 'Boolean', loc) };
          })();
        }
        if (pc && keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value !== undefined) {
          const ks = String(keyArg.value);
          if ((pc.nonEnum && pc.nonEnum.has(ks)) ||
              ((pc.kind === 'Array' || pc.kind === 'String' || tv.typeName === 'Array' || tv.typeName === 'String') && ks === 'length')) {
            return { state, value: D.concrete(false, 'boolean', loc) };
          }
        } else if (pc && keyArg && keyArg.kind === D.V.OPAQUE && keyArg.typeName === 'Symbol' && keyArg.symbolName) {
          if (pc.nonEnumSymbols && pc.nonEnumSymbols.has(keyArg.symbolName)) {
            return { state, value: D.concrete(false, 'boolean', loc) };
          }
        }
        // ECMA-262 §17: all standard built-in own properties (methods, `constructor`,
        // `@@toStringTag`, `@@iterator`, `@@unscopables`, `@@hasInstance`, ...) on
        // built-in prototypes have `[[Enumerable]]: false` unless explicitly
        // redefined as enumerable on the prototype's heap cell.
        if (typeof tv.objId === 'string' && tv.objId.startsWith('builtin:') && tv.objId.endsWith('.prototype')) {
          const isSymK = !!(keyArg && keyArg.kind === D.V.OPAQUE && keyArg.typeName === 'Symbol');
          const ks = isSymK
            ? (keyArg.symbolName || null)
            : ((keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null &&
                typeof keyArg.value !== 'object' && typeof keyArg.value !== 'function')
                ? String(keyArg.value) : null);
          if (ks && ks !== 'any') {
            const hasUserEnum = !!(pc && (isSymK
              ? (((pc.symbols && hasOwn(pc.symbols, ks)) || (pc.symbolGetters && hasOwn(pc.symbolGetters, ks)) || (pc.symbolSetters && hasOwn(pc.symbolSetters, ks))) &&
                 !(pc.nonEnumSymbols && pc.nonEnumSymbols.has(ks)))
              : (((pc.fields && hasOwn(pc.fields, ks)) || (pc.getters && hasOwn(pc.getters, ks)) || (pc.setters && hasOwn(pc.setters, ks))) &&
                 !(pc.nonEnum && pc.nonEnum.has(ks)))));
            const pcWild = !!(pc && (isSymK
              ? (D.cellMeta(pc, 'anySymbol') || D.cellMeta(pc, 'opaqueSource'))
              : (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'computedWrite'))));
            if (!hasUserEnum && !pcWild) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
          }
        }
      }
      // ECMA-262 §17 / §10.2.9 / §10.2.10: standard own properties on `Global*`
      // namespaces/constructors and `BOUND_METHOD` / `CLOSURE` (`length`, `name`,
      // `prototype`) have `[[Enumerable]]: false` unless explicitly redefined.
      if (tv && ((tv.kind === D.V.OPAQUE && typeof tv.typeName === 'string' && tv.typeName.startsWith('Global')) ||
                 tv.kind === D.V.BOUND_METHOD || tv.kind === D.V.CLOSURE)) {
        const isSymK = !!(keyArg && keyArg.kind === D.V.OPAQUE && keyArg.typeName === 'Symbol');
        const ks = isSymK
          ? (keyArg.symbolName || null)
          : ((keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null &&
              typeof keyArg.value !== 'object' && typeof keyArg.value !== 'function')
              ? String(keyArg.value) : null);
        if (ks && ks !== 'any') {
          let cellId = null;
          let isStdNonEnum = false;
          if (tv.kind === D.V.OPAQUE) {
            const bName = ctx.typeDB ? TDB.builtinNameOf(ctx.typeDB, tv) : null;
            cellId = bName ? ('dom:global:' + bName) : null;
            isStdNonEnum = true;
          } else if (tv.kind === D.V.BOUND_METHOD) {
            cellId = 'dom:bound:' + (tv.ownerType || '') + ':' + (tv.namespaceName || '') + ':' + (tv.methodName || '');
            isStdNonEnum = !isSymK && (ks === 'length' || ks === 'name');
          } else if (tv.kind === D.V.CLOSURE) {
            cellId = tv.fnCell || null;
            isStdNonEnum = !isSymK && (ks === 'length' || ks === 'name' || ks === 'prototype');
          }
          if (isStdNonEnum) {
            const tc = (cellId && state && state.heap) ? D.overlayGet(state.heap, cellId) : null;
            const hasUserEnum = !!(tc && (isSymK
              ? (((tc.symbols && hasOwn(tc.symbols, ks)) || (tc.symbolGetters && hasOwn(tc.symbolGetters, ks)) || (tc.symbolSetters && hasOwn(tc.symbolSetters, ks))) &&
                 !(tc.nonEnumSymbols && tc.nonEnumSymbols.has(ks)))
              : (((tc.fields && hasOwn(tc.fields, ks)) || (tc.getters && hasOwn(tc.getters, ks)) || (tc.setters && hasOwn(tc.setters, ks))) &&
                 !(tc.nonEnum && tc.nonEnum.has(ks)))));
            const tcWild = !!(tc && (isSymK
              ? (D.cellMeta(tc, 'anySymbol') || D.cellMeta(tc, 'opaqueSource'))
              : (D.cellMeta(tc, 'any') || D.cellMeta(tc, 'widened') || tc.opaqueSource || D.cellMeta(tc, 'opaqueSource') || D.cellMeta(tc, 'computedWrite'))));
            if (!hasUserEnum && !tcWild) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
          }
        }
      }
      if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null &&
          typeof keyArg.value !== 'object' && typeof keyArg.value !== 'function') {
        const ks = String(keyArg.value);
        if (ks === 'length' && tv &&
            ((tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
             tv.kind === D.V.STR_PATTERN ||
             (tv.kind === D.V.OPAQUE && (tv.typeName === 'String' || tv.typeName === 'Array')))) {
          return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
        }
        if (hasConfirmedOwnKey(ks) && ownKeyAlwaysEnumerable(tv, ks)) {
          return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
        }
      }
      const resVal = evalObjectHasKey(state, tv, keyArg, false, loc, ctx.typeDB, ctx);
      if (resVal) return { state, value: resVal };
      return { state, value: D.opaque([], 'Boolean', loc) };
    }
    // --- 4b1c. Object.prototype.isPrototypeOf (`proto.isPrototypeOf(v)`) ---
    if (m === 'isPrototypeOf') {
      const targetArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      if (!targetArg || targetArg.kind === D.V.BOTTOM ||
          (targetArg.kind === D.V.CONCRETE && !isConcreteRegex(targetArg)) ||
          targetArg.kind === D.V.INTERVAL ||
          targetArg.kind === D.V.STR_PATTERN) {
        return { state, value: D.concrete(false, 'boolean', loc) };
      }
      const protoId = (tv && tv.kind === D.V.OBJECT && tv.objId) ? tv.objId : null;
      let mayTrue = false;
      let mayFalse = false;
      let unknown = false;
      const seen = new Set();
      const implicitProtoForCell = (cc, val) => {
        if (!cc) return null;
        if (cc.kind === 'Array' || (val && val.typeName === 'Array')) return 'builtin:Array.prototype';
        if (cc.kind === 'RegExp' || (val && val.typeName === 'RegExp')) return 'builtin:RegExp.prototype';
        if (cc.kind === 'Map' || (val && val.typeName === 'Map')) return 'builtin:Map.prototype';
        if (cc.kind === 'Set' || (val && val.typeName === 'Set')) return 'builtin:Set.prototype';
        if (cc.kind === 'Date' || (val && val.typeName === 'Date')) return 'builtin:Date.prototype';
        if (cc.kind === 'Error' || cc.kind === 'DOMException') return 'builtin:Error.prototype';
        if (cc.kind === 'Promise') return 'builtin:Promise.prototype';
        return null;
      };
      const work = D.disjunctVariants(targetArg).slice();
      const stepIsProtoItem = (cur) => {
        if (!cur || cur.kind === D.V.BOTTOM) return null;
        if (isConcreteRegex(cur)) {
          if (protoId === 'builtin:RegExp.prototype' || protoId === 'builtin:Object.prototype') mayTrue = true;
          else mayFalse = true;
          return null;
        }
        if (cur.kind === D.V.CONCRETE || cur.kind === D.V.INTERVAL || cur.kind === D.V.STR_PATTERN) {
          mayFalse = true;
          return null;
        }
        if (cur.kind === D.V.CLOSURE || cur.boundCall) {
          if (cur.fnCell) {
            const fc = D.overlayGet(state.heap, cur.fnCell);
            if (fc && (fc.protoUnknown || fc.nullProto || D.cellProtos(fc).length > 0)) {
              work.push(D.objectRef(cur.fnCell, 'Function', loc));
              return null;
            }
          }
          const fnProto = cur.kind === D.V.CLOSURE ? closureBuiltinProtoId(ctx, cur) : 'builtin:Function.prototype';
          if (protoId && fnProto === protoId) mayTrue = true;
          else work.push(D.objectRef(fnProto, 'Function', loc));
          return null;
        }
        if (cur.kind === D.V.BOUND_METHOD) {
          if (protoId === 'builtin:Function.prototype') mayTrue = true;
          else work.push(D.objectRef('builtin:Function.prototype', 'Function', loc));
          return null;
        }
        if (cur.kind !== D.V.OBJECT || !cur.objId) {
          unknown = true;
          return null;
        }
        if (seen.has(cur.objId)) { mayFalse = true; return null; }
        seen.add(cur.objId);
        const cc = D.overlayGet(state.heap, cur.objId);
        if (!cc) {
          const bParent = builtinProtoParent(ctx, cur.objId);
          if (bParent !== undefined) {
            if (bParent === null) mayFalse = true;
            else if (protoId && bParent === protoId) mayTrue = true;
            else if (bParent === 'builtin:Object.prototype') mayFalse = true;
            else work.push(D.objectRef(bParent, null, loc));
            return null;
          }
          unknown = true;
          return null;
        }
        if (cc.kind === 'Proxy') {
          const chain = resolveProxyChain(state, cur, 'getPrototypeOf');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            return 'throw';
          }
          if (chain.revoked) state = markMayThrow(state);
          if (chain.traps.length > 0) return chain;
          for (let ti = 0; ti < chain.targets.length; ti++) {
            work.push(chain.targets[ti]);
          }
          return null;
        }
        if (cc.protoUnknown) { unknown = true; return null; }
        const pids = D.cellProtos(cc);
        if (pids.length === 0) {
          if (cc.nullProto) {
            mayFalse = true;
          } else {
            const imp = implicitProtoForCell(cc, cur);
            if (protoId === 'builtin:Object.prototype' || (imp && protoId === imp)) mayTrue = true;
            else mayFalse = true;
          }
          return null;
        }
        for (let pi = 0; pi < pids.length; pi++) {
          const pid = pids[pi];
          if (pid === null) {
            mayFalse = true;
          } else if (protoId && pid === protoId) {
            mayTrue = true;
          } else if (pid === 'builtin:Object.prototype') {
            mayFalse = true;
          } else {
            work.push(D.objectRef(pid, null, loc));
          }
        }
        return null;
      };
      const finishIsProto = () => {
        if (!unknown && mayTrue && !mayFalse) return { state, value: D.concrete(true, 'boolean', loc) };
        if (!unknown && !mayTrue && mayFalse) return { state, value: D.concrete(false, 'boolean', loc) };
        return { state, value: D.opaque([], 'Boolean', loc) };
      };
      while (work.length > 0) {
        const res = stepIsProtoItem(work.pop());
        if (res === 'throw') return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        if (res) {
          return (async () => {
            let pendingChain = res;
            while (true) {
              if (pendingChain) {
                for (let ti = 0; ti < pendingChain.traps.length; ti++) {
                  const tr = pendingChain.traps[ti];
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                  state = r.state;
                  const rv = unwrapPromiseValue(r.value);
                  for (const pv of D.disjunctVariants(rv)) {
                    if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
                      mayFalse = true;
                    } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
                      if (protoId && pv.objId === protoId) mayTrue = true;
                      else work.push(pv);
                    } else {
                      unknown = true;
                    }
                  }
                }
                for (let ti = 0; ti < pendingChain.targets.length; ti++) {
                  work.push(pendingChain.targets[ti]);
                }
                pendingChain = null;
              }
              if (work.length === 0) break;
              const r2 = stepIsProtoItem(work.pop());
              if (r2 === 'throw') return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              if (r2) pendingChain = r2;
            }
            return finishIsProto();
          })();
        }
      }
      return finishIsProto();
    }
    // --- 4b2. Annex B Object.prototype.__defineGetter__ / __defineSetter__ ---
    if (m === '__defineGetter__' || m === '__defineSetter__') {
      const keyVal = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      const rawFnVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
      // Annex B §B.2.2.2/.3 step 2: If IsCallable(getter/setter) is false, throw TypeError.
      const fnVars = D.disjunctVariants(rawFnVal);
      const callableFnVars = [];
      let nonCallFn = fnVars.length === 0;
      for (let fi = 0; fi < fnVars.length; fi++) {
        const fv = fnVars[fi];
        if (!fv || fv.kind === D.V.BOTTOM) continue;
        if (!valueMayBeCallable(state, fv)) {
          nonCallFn = true;
          continue;
        }
        callableFnVars.push(fv);
      }
      if (callableFnVars.length === 0) {
        return { state: markMayThrow(state), value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      if (nonCallFn) state = markMayThrow(state);
      const fnVal = callableFnVars.length === 1 ? callableFnVars[0] : D.joinMany(callableFnVars, ctx.typeDB);
      const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
      const keyCands = isSymKey ? [keyVal.symbolName || 'any'] : extractStringCandidates(keyVal);
      const tVars = D.disjunctVariants(tv);
      const isMulti = weak || tVars.length > 1 || keyCands.length > 1;
      const accMap = m === '__defineGetter__'
        ? (isSymKey ? 'symbolGetters' : 'getters')
        : (isSymKey ? 'symbolSetters' : 'setters');
      const dataMap = isSymKey ? 'symbols' : 'fields';
      if (fnVal && fnVal.kind !== D.V.BOTTOM && keyCands.length > 0) {
        const defNs = isSymKey ? 'symbol' : 'field';
        for (let ki = 0; ki < keyCands.length; ki++) {
          noteAccessorClosures(ctx, fnVal, keyCands[ki], defNs);
        }
        for (const t of tVars) {
          if (t && t.kind === D.V.OPAQUE) {
            if (!ctx.opaque.metaMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, t, keyVal, m);
            }
            ctx.opaque.metaMutated = true;
            if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, t, keyVal, m);
            }
            ctx.opaque.toStringTagMutated = true;
            if (!ctx.opaque.jsonOrProtoMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, t, keyVal, m);
            }
            ctx.opaque.jsonOrProtoMutated = true;
          }
          if (!t || t.kind !== D.V.OBJECT || !t.objId) continue;
          if (typeof t.objId === 'string' && t.objId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
          const cell0 = D.overlayGet(state.heap, t.objId);
          if (!cell0) continue;
          if (cell0.frozen || cell0.nonExtensible) {
            state = markMayThrow(state);
            continue;
          }
          for (const ks of keyCands) {
            const cur = D.overlayGet(state.heap, t.objId);
            const prevFn = D.cellMapGet(cur, accMap, ks);
            const nextFn = (isMulti && prevFn !== undefined) ? D.join(prevFn, fnVal, ctx.typeDB) : fnVal;
            const patch = Object.create(null);
            patch[accMap] = Object.create(null);
            patch[accMap][ks] = nextFn;
            if (!isMulti && cur && cur[dataMap] && hasOwn(cur[dataMap], ks)) {
              patch[dataMap] = Object.create(null);
              patch[dataMap][ks] = undefined;
            }
            state = replaceHeapCell(state, t.objId, D.cellPatchMaps(cur, patch), isMulti);
          }
        }
      }
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    // --- 4b3. Annex B Object.prototype.__lookupGetter__ / __lookupSetter__ ---
    if (m === '__lookupGetter__' || m === '__lookupSetter__') {
      const keyVal = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
      const keyCands = isSymKey ? [keyVal.symbolName || 'any'] : extractStringCandidates(keyVal);
      const accMap = m === '__lookupGetter__'
        ? (isSymKey ? 'symbolGetters' : 'getters')
        : (isSymKey ? 'symbolSetters' : 'setters');
      const otherAccMap = m === '__lookupGetter__'
        ? (isSymKey ? 'symbolSetters' : 'setters')
        : (isSymKey ? 'symbolGetters' : 'getters');
      const dataMap = isSymKey ? 'symbols' : 'fields';
      if (keyCands.length > 0) {
        let joined = null;
        for (const t of D.disjunctVariants(tv)) {
          if (!t || t.kind !== D.V.OBJECT || !t.objId) continue;
          for (const ks of keyCands) {
            const seen = new Set();
            const stack = [t.objId];
            let foundAny = false;
            while (stack.length > 0) {
              const cid = stack.pop();
              if (!cid || seen.has(cid)) continue;
              seen.add(cid);
              const c = D.overlayGet(state.heap, cid);
              if (!c) continue;
              const hit = D.cellMapGet(c, accMap, ks);
              if (hit !== undefined) {
                foundAny = true;
                joined = joined ? D.join(joined, hit, ctx.typeDB) : hit;
                continue;
              }
              if (D.cellMapGet(c, otherAccMap, ks) !== undefined ||
                  D.cellMapGet(c, dataMap, ks) !== undefined) {
                continue;
              }
              const pids = D.cellProtoIds(c);
              for (let pi = pids.length - 1; pi >= 0; pi--) stack.push(pids[pi]);
            }
            if (!foundAny && joined) {
              joined = D.join(joined, D.concrete(undefined, undefined, loc), ctx.typeDB);
            }
          }
        }
        return { state, value: joined || D.concrete(undefined, undefined, loc) };
      }
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    return null;
  }

  return { handle };
}

module.exports = { createObjectReflectProto };
