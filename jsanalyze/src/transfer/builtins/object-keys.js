// transfer/builtins/object-keys.js — Object.assign, keys, values, entries, fromEntries, getOwnPropertyNames, getOwnPropertySymbols, groupBy
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const RX = require('../../regex.js');
const { dbType } = require('../primitives.js');
const { narrowComputedWriteForProp } = require('../props/helpers.js');
const { NON_CALLABLE_JSON_OR_PROTO_TYPES, valueMayBeCallable } = require('../props/json-closure.js');
function createObjectKeysEntries(deps, descHelpers) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, collectReachableHeapTaint,
    extractStringCandidates, propLookupForVariant, writePropCore, recordDynamicOpaqueWrite,
    recordProtoPollutionWrite, replaceHeapCell, writeHeapCell, mergeOpaqueSourceIntoFields,
    collectWebPairEntries, enumerableOwnEntries, invokeCalleeValue, siteObjId,
    materializeCustomIterable, resolveProxyChain, markMayThrow, maybeEmitDynamicDomWriteSink,
    isArrayCell, isMapCell, isSetCell, isGeneratorCell,
    collectSetElements, collectMapEntries, inspectArrayCell, allocArrayFromValues,
    isCallableValue, resolveOwnKeyRefToken,
  } = deps;
  const {
    isDefNullish, isDefPrimitive, classifyNullishThrow, classifyNonObjectThrow,
  } = descHelpers;

  function handle(ctx, state, instr, effectiveArgs, loc, m) {
    switch (m) {
        case 'assign': return (async () => {
          const target = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishTgt = classifyNullishThrow(target);
          if (nullishTgt === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (nullishTgt === 'may') state = markMayThrow(state);
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefNullish(v));
          const targetWeak = targetVariants.length > 1;
          for (let si = 1; si < effectiveArgs.length; si++) {
            const src = unwrapPromiseValue(effectiveArgs[si]);
            if (!src || src.kind === D.V.BOTTOM) continue;
            const srcVariants = D.disjunctVariants(src);
            const srcWeak = targetWeak || srcVariants.length > 1;
            for (const sv of srcVariants) {
              if (!sv || sv.kind === D.V.BOTTOM || isDefNullish(sv)) continue;
              if (sv.kind === D.V.CONCRETE && typeof sv.value === 'string' && sv.value.length <= 256) {
                const s = sv.value;
                for (let ci = 0; ci < s.length; ci++) {
                  let chVal = D.withFormula(D.concrete(s[ci], 'string', loc, sv.labels), SMT.mkConst(s[ci]));
                  if (sv.assumptionIds && sv.assumptionIds.length > 0) chVal = D.withAssumptionIds(chVal, sv.assumptionIds);
                  for (const tgt of targetVariants) {
                    state = await writePropCore(ctx, state, tgt, String(ci), chVal, loc, srcWeak);
                  }
                }
                continue;
              }
              const srcObjVal = ((sv.kind === D.V.CLOSURE || sv.boundCall) && sv.fnCell)
                ? D.objectRef(sv.fnCell, 'Object', loc)
                : sv;
              if (srcObjVal && srcObjVal.kind === D.V.OBJECT && srcObjVal.objId) {
                const sc = D.overlayGet(state.heap, srcObjVal.objId);
                if (sc && (sc.fields || sc.getters || sc.symbols || sc.symbolGetters || sc.kind === 'Proxy')) {
                  // [[Get]] on the source (getters & Proxy traps run), [[Set]] on the target.
                  const own = await enumerableOwnEntries(ctx, state, srcObjVal, sc, loc, { includeSymbols: true });
                  state = own.state;
                  for (const ent of own.entries) {
                    for (const tgt of targetVariants) {
                      state = await writePropCore(ctx, state, tgt, ent.key, ent.value, loc, srcWeak, ent.isSymbol ? 'symbol' : undefined);
                    }
                  }
                  const opaqueList = Array.isArray(own.opaqueSources) && own.opaqueSources.length > 0
                    ? own.opaqueSources
                    : (D.cellMeta(sc, 'opaqueSource')
                        ? [{ value: D.cellMeta(sc, 'opaqueSource'), omit: D.cellMeta(sc, 'restOmit') }]
                        : []);
                  for (const os of opaqueList) {
                    const scOpaque = os.value;
                    const scOmit = os.omit;
                    const srcMayHaveProtoKey = !(scOmit && scOmit.kind === D.V.CONCRETE && typeof scOmit.value === 'string' &&
                      scOmit.value.indexOf('\0__proto__\0') !== -1) &&
                      !(sc && sc.absentOwn && sc.absentOwn.has('__proto__'));
                    for (const tgt of targetVariants) {
                      if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                        if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
                          ctx.tamper.builtinProtoTouched = true;
                          recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, null, scOpaque, loc);
                        }
                        const tc = D.overlayGet(state.heap, tgt.objId);
                        if (tc && tc.fields) {
                          const nf = Object.assign(Object.create(null), tc.fields);
                          const nMeta = Object.assign(Object.create(null), tc.meta || null);
                          mergeOpaqueSourceIntoFields(ctx, state, nf, nMeta, scOpaque, loc, scOmit);
                          if (srcMayHaveProtoKey && !tc.nullProto && tc.proto !== null &&
                              tgt.objId !== 'builtin:Object.prototype' &&
                              !(tc.fields && hasOwn(tc.fields, '__proto__'))) {
                            nMeta.protoOpaque = nMeta.protoOpaque ? D.join(nMeta.protoOpaque, scOpaque) : scOpaque;
                          }
                          state = replaceHeapCell(state, tgt.objId, D.cellPatchMaps(tc, { fields: nf, meta: nMeta }), srcWeak);
                        }
                      } else if (tgt && tgt.kind === D.V.OPAQUE) {
                        if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                          maybeEmitDynamicDomWriteSink(ctx, tgt, scOpaque, loc, 'Object.assign');
                        }
                        state = recordDynamicOpaqueWrite(ctx, state, tgt, null, scOpaque, loc, false);
                      }
                    }
                  }
                  const srcCw = own.computedWrite || D.cellMeta(sc, 'computedWrite');
                  if (srcCw) {
                    for (const tgt of targetVariants) {
                      if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                        if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
                          ctx.tamper.builtinProtoTouched = true;
                          recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, D.cellMeta(sc, 'computedWriteKey'), srcCw, loc);
                        }
                        const tc = D.overlayGet(state.heap, tgt.objId);
                        if (tc && tc.fields) {
                          const nf = Object.assign(Object.create(null), tc.fields);
                          for (const k in nf) {
                            const narrowed = sc.kind !== 'Proxy'
                              ? narrowComputedWriteForProp(sc, srcCw, k, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES)
                              : srcCw;
                            if (narrowed) nf[k] = D.join(nf[k], narrowed);
                          }
                          const prevCw = D.cellMeta(tc, 'computedWrite');
                          const nextCw = prevCw ? D.join(prevCw, srcCw) : srcCw;
                          const cwMeta = { computedWrite: nextCw };
                          if (tc.meta) {
                            for (const mk in tc.meta) {
                              if (mk.startsWith('sk:')) cwMeta[mk] = D.join(tc.meta[mk], srcCw);
                            }
                          }
                          if (D.cellMeta(sc, 'definedOwnProto')) {
                            cwMeta.definedOwnProto = D.concrete(true, 'boolean', loc);
                          }
                          const prevCwKey = D.cellMeta(tc, 'computedWriteKey');
                          const srcCwKey = D.cellMeta(sc, 'computedWriteKey');
                          if (prevCwKey || srcCwKey) {
                            const keyA = prevCw ? (prevCwKey || D.opaque([], 'String', loc)) : null;
                            const keyB = srcCwKey || D.opaque([], 'String', loc);
                            cwMeta.computedWriteKey = keyA ? D.join(keyA, keyB) : keyB;
                          }
                          if (sc.kind !== 'Proxy') {
                            if ((!prevCw || D.cellMeta(tc, 'cwSpecialTracked')) && D.cellMeta(sc, 'cwSpecialTracked')) {
                              cwMeta.cwSpecialTracked = D.concrete(true, 'boolean', loc);
                              for (const smk of ['cwProto', 'cwCtor', 'cwPrototype']) {
                                const svSpec = D.cellMeta(sc, smk);
                                const tvSpec = D.cellMeta(tc, smk);
                                if (svSpec || tvSpec) {
                                  cwMeta[smk] = (tvSpec && svSpec) ? D.join(tvSpec, svSpec) : (tvSpec || svSpec);
                                }
                              }
                            }
                            if (!prevCw || D.cellMeta(tc, 'cwCallableTracked')) {
                              if (D.cellMeta(sc, 'cwCallableTracked')) {
                                cwMeta.cwCallableTracked = D.concrete(true, 'boolean', loc);
                                const svCk = D.cellMeta(sc, 'cwCallableKey');
                                const tvCk = D.cellMeta(tc, 'cwCallableKey');
                                if (svCk || tvCk) {
                                  cwMeta.cwCallableKey = (tvCk && svCk) ? D.join(tvCk, svCk) : (tvCk || svCk);
                                }
                              } else if (!valueMayBeCallable(state, srcCw)) {
                                cwMeta.cwCallableTracked = D.concrete(true, 'boolean', loc);
                              }
                            }
                          }
                          state = replaceHeapCell(state, tgt.objId, D.cellPatchMaps(tc, {
                            fields: nf,
                            meta: cwMeta,
                          }), true);
                        }
                      } else if (tgt && tgt.kind === D.V.OPAQUE) {
                        if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                          maybeEmitDynamicDomWriteSink(ctx, tgt, srcCw, loc, 'Object.assign');
                        }
                        state = recordDynamicOpaqueWrite(ctx, state, tgt, null, srcCw, loc, false);
                      }
                    }
                  }
                }
              } else if (sv && (sv.kind === D.V.OPAQUE || sv.kind === D.V.TOP)) {
                const svMayHaveProtoKey = !!(sv.kind === D.V.TOP || sv.jsonDecoded || !sv.typeName || sv.typeName === 'Object');
                for (const tgt of targetVariants) {
                  if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                    if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
                      ctx.tamper.builtinProtoTouched = true;
                      recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, null, sv, loc);
                    }
                    const tc = D.overlayGet(state.heap, tgt.objId);
                    if (tc && tc.fields) {
                      const nf = Object.assign(Object.create(null), tc.fields);
                      const nMeta = Object.assign(Object.create(null), tc.meta || null);
                      mergeOpaqueSourceIntoFields(ctx, state, nf, nMeta, sv, loc);
                      if (svMayHaveProtoKey && !tc.nullProto && tc.proto !== null &&
                          tgt.objId !== 'builtin:Object.prototype' &&
                          !(tc.fields && hasOwn(tc.fields, '__proto__'))) {
                        nMeta.protoOpaque = nMeta.protoOpaque ? D.join(nMeta.protoOpaque, sv) : sv;
                      }
                      state = replaceHeapCell(state, tgt.objId, D.cellPatchMaps(tc, { fields: nf, meta: nMeta }), srcWeak);
                    }
                  } else if (tgt && tgt.kind === D.V.OPAQUE) {
                    if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                      maybeEmitDynamicDomWriteSink(ctx, tgt, sv, loc, 'Object.assign');
                    }
                    state = recordDynamicOpaqueWrite(ctx, state, tgt, null, sv, loc, false);
                  }
                }
              }
            }
          }
          const outTgt = targetVariants.length === 1 ? targetVariants[0] : D.disjunct(targetVariants, loc);
          return { state, value: outTgt, mayThrow: nullishTgt === 'may' };
        })();
        case 'keys':
        case 'getOwnPropertyNames':
        case 'values':
        case 'entries': {
          const isKeyListOp = (m === 'keys' || m === 'getOwnPropertyNames');
          let arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') {
            anyMayThrow = true;
            state = markMayThrow(state);
            const nonNull = D.disjunctVariants(arg).filter(v => !isDefNullish(v));
            arg = nonNull.length === 1 ? nonNull[0] : D.disjunct(nonNull, loc);
          }
          if (arg.kind === D.V.CONCRETE) {
            if (typeof arg.value === 'number' || typeof arg.value === 'boolean' || typeof arg.value === 'bigint') {
              const res = allocArrayFromValues(ctx, state, instr, 'ov', [], 0, loc);
              return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
            }
            if (typeof arg.value === 'string' && arg.value.length <= 256) {
              const s = arg.value;
              const items = [];
              for (let si = 0; si < s.length; si++) {
                const kVal = D.concrete(String(si), 'string', loc);
                if (isKeyListOp) {
                  items.push(kVal);
                } else {
                  let chVal = D.concrete(s[si], 'string', loc, arg.labels);
                  if (arg.assumptionIds && arg.assumptionIds.length > 0) chVal = D.withAssumptionIds(chVal, arg.assumptionIds);
                  if (m === 'values') {
                    items.push(chVal);
                  } else {
                    const pair = allocArrayFromValues(ctx, state, instr, 'ose' + si, [kVal, chVal], 2, loc);
                    state = pair.state;
                    items.push(pair.ref);
                  }
                }
              }
              if (m === 'getOwnPropertyNames') items.push(D.concrete('length', 'string', loc));
              const res = allocArrayFromValues(ctx, state, instr, 'ov', items, items.length, loc);
              return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
            }
          }
          // Proxy `ownKeys` + `get` trap dispatch for `keys`, `getOwnPropertyNames`, `values`, `entries`:
          if (arg.kind === D.V.OBJECT && arg.objId) {
            const pc = D.overlayGet(state.heap, arg.objId);
            if (pc && pc.kind === 'Proxy') {
              const origProxy = arg;
              const chain = resolveProxyChain(state, arg, 'ownKeys');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              if (chain.traps.length > 0 && chain.targets.length === 0) {
                return (async () => {
                  let trapVal = null;
                  for (const tr of chain.traps) {
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                    state = r.state;
                    trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
                  }
                  if (isKeyListOp) {
                    return { state, value: trapVal || D.opaque([], 'Array', loc), mayThrow: anyMayThrow };
                  }
                  // `Object.values(proxy)` / `Object.entries(proxy)`: read each key from `ownKeys` via `get` trap / target.
                  const keyVals = [];
                  let exactKeys = true;
                  for (const kv of D.disjunctVariants(trapVal)) {
                    if (kv && kv.kind === D.V.OBJECT && kv.objId) {
                      const kc = D.overlayGet(state.heap, kv.objId);
                      if (kc && isArrayCell(kv, kc)) {
                        const info = inspectArrayCell(kc);
                        if (info.exactLen !== null) {
                          for (let ki = 0; ki < info.exactLen; ki++) {
                            if (hasOwn(info.fields, String(ki))) keyVals.push(info.fields[String(ki)]);
                          }
                        } else {
                          exactKeys = false;
                          if (info.joinedElems) keyVals.push(info.joinedElems);
                        }
                        continue;
                      }
                    }
                    exactKeys = false;
                  }
                  const getChain = resolveProxyChain(state, origProxy, 'get');
                  const outElems = [];
                  for (let ki = 0; ki < keyVals.length; ki++) {
                    const kVal = keyVals[ki];
                    const kStrs = extractStringCandidates(kVal);
                    let readVal = null;
                    for (const tr of getChain.traps) {
                      const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler,
                        [tr.target, kVal, origProxy], loc);
                      state = r.state;
                      readVal = readVal ? D.join(readVal, r.value, ctx.typeDB) : r.value;
                    }
                    for (const pt of getChain.targets) {
                      if (kStrs.length > 0) {
                        for (const ks of kStrs) {
                          const pv = propLookupForVariant(ctx, state, pt, { propName: ks }, loc);
                          readVal = readVal ? D.join(readVal, pv, ctx.typeDB) : pv;
                        }
                      } else {
                        const reached = collectReachableHeapTaint(state, [pt]);
                        const pv = D.opaque(reached.chainIds, null, loc, reached.labels);
                        readVal = readVal ? D.join(readVal, pv, ctx.typeDB) : pv;
                      }
                    }
                    const fv = readVal || D.concrete(undefined, undefined, loc);
                    if (m === 'values') {
                      outElems.push(fv);
                    } else {
                      const pair = allocArrayFromValues(ctx, state, instr, 'ope' + ki, [kVal, fv], 2, loc);
                      state = pair.state;
                      outElems.push(pair.ref);
                    }
                  }
                  const res = allocArrayFromValues(ctx, state, instr, 'opv', outElems, exactKeys ? outElems.length : null, loc);
                  return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
                })();
              }
              if (chain.targets.length > 0) {
                const getChain = !isKeyListOp ? resolveProxyChain(state, origProxy, 'get') : null;
                if (getChain && getChain.traps.length > 0) {
                  return (async () => {
                    // No `ownKeys` trap, but a `get` trap exists: read target's enumerable keys through `get` trap.
                    const outElems = [];
                    let exactAll = true;
                    for (const pt of chain.targets) {
                      const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
                      if (!ptc) { exactAll = false; continue; }
                      const own = await enumerableOwnEntries(ctx, state, pt, ptc, loc, { keysOnly: true });
                      state = own.state;
                      for (let ei = 0; ei < own.entries.length; ei++) {
                        const kVal = D.concrete(own.entries[ei].key, 'string', loc);
                        let readVal = null;
                        for (const tr of getChain.traps) {
                          const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler,
                            [tr.target, kVal, origProxy], loc);
                          state = r.state;
                          readVal = readVal ? D.join(readVal, r.value, ctx.typeDB) : r.value;
                        }
                        const fv = readVal || D.concrete(undefined, undefined, loc);
                        if (m === 'values') outElems.push(fv);
                        else {
                          const pair = allocArrayFromValues(ctx, state, instr, 'opg' + ei, [kVal, fv], 2, loc);
                          state = pair.state;
                          outElems.push(pair.ref);
                        }
                      }
                    }
                    const res = allocArrayFromValues(ctx, state, instr, 'opv', outElems, exactAll ? outElems.length : null, loc);
                    return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
                  })();
                }
                arg = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
              }
            }
          }
          const variants = D.disjunctVariants(arg);
          // Collect all concrete heap cells when every variant is a concrete
          // ObjectRef / Closure cell on the heap, throwing nullish primitive
          // (ECMA-262 §7.1.18 ToObject), zero-own-property primitive wrapper
          // (Boolean/Number/Symbol/BigInt), or untampered built-in function/
          // constructor whose intrinsic properties are non-enumerable (§10.3/§17).
          const resolvedCells = [];
          const resolvedVals = [];
          let emptyPrimCount = 0;
          let threwCount = 0;
          let stringPrimCount = 0;
          let stringPrimLabels = D.EMPTY_LABELS;
          let stringPrimIds = null;
          let allHeapCells = variants.length > 0;
          const isZeroOwnPrim = (v) => (
            typeof v === 'boolean' || typeof v === 'number' ||
            typeof v === 'symbol' || typeof v === 'bigint'
          );
          const recordStrPrim = (vv) => {
            stringPrimCount++;
            if (vv.labels && vv.labels.size > 0) stringPrimLabels = mergeLabelSets(stringPrimLabels, vv.labels);
            if (vv.assumptionIds && vv.assumptionIds.length > 0) {
              if (!stringPrimIds) stringPrimIds = [];
              for (let ai = 0; ai < vv.assumptionIds.length; ai++) {
                if (stringPrimIds.indexOf(vv.assumptionIds[ai]) === -1) stringPrimIds.push(vv.assumptionIds[ai]);
              }
            }
          };
          const isCleanZeroEnumCell = (c) => {
            if (!c) return true;
            if (c.fields) {
              for (const fk in c.fields) {
                if (hasOwn(c.fields, fk) && (!c.nonEnum || !c.nonEnum.has(fk))) return false;
              }
            }
            if (c.getters) {
              for (const gk in c.getters) {
                if (hasOwn(c.getters, gk) && (!c.nonEnum || !c.nonEnum.has(gk))) return false;
              }
            }
            if (c.setters) {
              for (const sk in c.setters) {
                if (hasOwn(c.setters, sk) && (!c.nonEnum || !c.nonEnum.has(sk))) return false;
              }
            }
            return !D.cellMeta(c, 'computedWrite') && !D.cellMeta(c, 'opaqueSource') && !D.cellMeta(c, 'any');
          };
          for (let vi = 0; vi < variants.length; vi++) {
            const vv = variants[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            if (vv.kind === D.V.CONCRETE) {
              if (vv.value === null || vv.value === undefined) {
                anyMayThrow = true;
                threwCount++;
                continue;
              }
              if (isZeroOwnPrim(vv.value)) {
                emptyPrimCount++;
                continue;
              }
              if (typeof vv.value === 'string' && isKeyListOp) {
                if (vv.value.length === 0 && m !== 'getOwnPropertyNames') {
                  emptyPrimCount++;
                } else if (vv.value.length <= 32) {
                  // ECMA-262 §10.4.3.5 StringOwnPropertyKeys: concrete string own
                  // keys are exact integer indices `"0".."len-1"` (enumerable)
                  // plus non-enumerable `"length"`.
                  const synFields = Object.create(null);
                  for (let si = 0; si < vv.value.length; si++) {
                    synFields[String(si)] = D.concrete(vv.value[si], 'string', loc, vv.labels);
                  }
                  if (m === 'getOwnPropertyNames') {
                    synFields.length = D.concrete(vv.value.length, 'number', loc, vv.labels);
                  }
                  resolvedCells.push(Object.freeze({
                    kind: 'object',
                    fields: Object.freeze(synFields),
                    nonEnum: m === 'getOwnPropertyNames' ? D.freezeSet(['length']) : undefined,
                  }));
                  resolvedVals.push(vv);
                } else {
                  recordStrPrim(vv);
                }
                continue;
              }
              allHeapCells = false;
              break;
            }
            if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
              let hasNullish = false;
              let hasEmptyPrim = false;
              let hasStrPrim = false;
              let hasOther = false;
              for (let oi = 0; oi < vv.values.length; oi++) {
                const x = vv.values[oi];
                if (x === null || x === undefined) hasNullish = true;
                else if (isZeroOwnPrim(x)) hasEmptyPrim = true;
                else if (typeof x === 'string' && isKeyListOp) {
                  if (x.length === 0 && m !== 'getOwnPropertyNames') hasEmptyPrim = true;
                  else hasStrPrim = true;
                } else { hasOther = true; break; }
              }
              if (!hasOther) {
                if (hasNullish) { anyMayThrow = true; threwCount++; }
                if (hasEmptyPrim) emptyPrimCount++;
                if (hasStrPrim) recordStrPrim(vv);
                continue;
              }
              allHeapCells = false;
              break;
            }
            if (vv.kind === D.V.INTERVAL) {
              emptyPrimCount++;
              continue;
            }
            if (vv.kind === D.V.STR_PATTERN && isKeyListOp) {
              recordStrPrim(vv);
              continue;
            }
            if (vv.kind === D.V.OPAQUE && (
                vv.typeName === 'Boolean' || vv.typeName === 'Number' ||
                vv.typeName === 'Symbol' || vv.typeName === 'BigInt')) {
              emptyPrimCount++;
              continue;
            }
            if (vv.kind === D.V.OPAQUE && vv.typeName === 'String' && isKeyListOp) {
              recordStrPrim(vv);
              continue;
            }
            if (m !== 'getOwnPropertyNames' && vv.kind === D.V.BOUND_METHOD) {
              const bKey = 'dom:bound:' + (vv.ownerType || '') + ':' + (vv.namespaceName || '') + ':' + (vv.methodName || '');
              const bc = D.overlayGet(state.heap, bKey);
              if (isCleanZeroEnumCell(bc)) {
                emptyPrimCount++;
                continue;
              }
              if (bc && bc.fields) {
                resolvedCells.push(bc);
                resolvedVals.push(vv);
                continue;
              }
              allHeapCells = false;
              break;
            }
            if (m !== 'getOwnPropertyNames' && vv.kind === D.V.OPAQUE &&
                vv.typeName && vv.typeName.startsWith('Global') && !vv.domCell) {
              const tdG = dbType(ctx ? ctx.typeDB : null, vv.typeName);
              if (tdG && typeof tdG.builtinName === 'string') {
                const gc = D.overlayGet(state.heap, 'dom:global:' + tdG.builtinName);
                if (isCleanZeroEnumCell(gc)) {
                  emptyPrimCount++;
                  continue;
                }
              }
              allHeapCells = false;
              break;
            }
            const cid = (vv.kind === D.V.OBJECT && vv.objId)
              ? vv.objId
              : ((vv.kind === D.V.CLOSURE && vv.fnCell) ? vv.fnCell : null);
            const cell = cid ? D.overlayGet(state.heap, cid) : null;
            const isBuiltinProto = vv.kind === D.V.OBJECT && typeof cid === 'string' &&
              cid.startsWith('builtin:') && cid.endsWith('.prototype');
            const isUserCtorProto = vv.kind === D.V.OBJECT && typeof cid === 'string' &&
              cid.endsWith(':proto') && (cid.startsWith('O:fn:') || cid.startsWith('O:cls:'));
            if (m !== 'getOwnPropertyNames' && isBuiltinProto && isCleanZeroEnumCell(cell)) {
              // ECMA-262 §17: all built-in own properties on standard intrinsic
              // prototypes (`Object.prototype`, `Array.prototype`, `Function.prototype`, ...)
              // are non-enumerable; when no user-added enumerable properties exist on
              // the prototype cell, `Object.keys/values/entries` yields `[]`.
              emptyPrimCount++;
              continue;
            }
            if (cell && cell.fields) {
              resolvedCells.push(cell);
              resolvedVals.push(vv);
            } else if (isUserCtorProto && !cell) {
              // ECMA-262 §10.2.5 MakeConstructor: an unmaterialized ordinary
              // constructor `.prototype` has zero own enumerable properties
              // and a single non-enumerable own data property `constructor`.
              if (m !== 'getOwnPropertyNames') {
                emptyPrimCount++;
                continue;
              }
              const synFields = Object.create(null);
              synFields.constructor = D.top(loc);
              resolvedCells.push(Object.freeze({
                kind: 'object',
                fields: Object.freeze(synFields),
                nonEnum: D.freezeSet(['constructor']),
              }));
              resolvedVals.push(vv);
            } else {
              allHeapCells = false;
              break;
            }
          }
          if (allHeapCells && resolvedCells.length === 0) {
            if (emptyPrimCount === 0 && stringPrimCount === 0 && threwCount > 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (stringPrimCount === 0) {
              const res = allocArrayFromValues(ctx, state, instr, 'ov', [], 0, loc, { denseBounded: true });
              return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
            }
            let strKey = D.opaque(stringPrimIds || [], 'String', loc, stringPrimLabels);
            strKey = D.withSanitizedFor(strKey, D.freezeSet(['!__proto__', '!constructor', '!prototype']));
            const res = allocArrayFromValues(ctx, state, instr, 'ov', [strKey], null, loc);
            return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
          }
          if (allHeapCells) {
            const totalNormalVariants = resolvedCells.length + emptyPrimCount + stringPrimCount;
            let keyOrder = [];
            const valByKey = new Map();
            const maybeAbsentKeys = new Set();
            let dynSrc = stringPrimCount > 0
              ? D.withSanitizedFor(
                D.opaque(stringPrimIds || [], 'String', loc, stringPrimLabels),
                D.freezeSet(['!__proto__', '!constructor', '!prototype'])
              )
              : null;
            let dynKeySrc = dynSrc;
            let hasMaybeAbsent = (emptyPrimCount + stringPrimCount) > 0;
            let hasUnknownDyn = stringPrimCount > 0;
            let firstVariantKeys = null;
            let allVariantsSameKeys = (emptyPrimCount + stringPrimCount) === 0;
            const variantKeyLists = [];
            const keyVariantCount = new Map();
            const consumeOwnCell = (c, rv, own) => {
              state = own.state;
              const varKeys = [];
              let sawCtor = false;
              for (const ent of own.entries) {
                const k = ent.key;
                if (k === 'constructor') sawCtor = true;
                varKeys.push(k);
                keyVariantCount.set(k, (keyVariantCount.get(k) || 0) + 1);
                if (c && c.maybeAbsentFields && c.maybeAbsentFields.has(k)) {
                  hasMaybeAbsent = true;
                  maybeAbsentKeys.add(k);
                }
                if (!valByKey.has(k)) {
                  keyOrder.push(k);
                  valByKey.set(k, ent.value);
                } else if (!isKeyListOp) {
                  valByKey.set(k, D.join(valByKey.get(k), ent.value));
                }
              }
              if (m === 'getOwnPropertyNames' && !sawCtor &&
                  rv && rv.kind === D.V.OBJECT && typeof rv.objId === 'string' &&
                  rv.objId.endsWith(':proto') && (rv.objId.startsWith('O:fn:') || rv.objId.startsWith('O:cls:'))) {
                varKeys.push('constructor');
                keyVariantCount.set('constructor', (keyVariantCount.get('constructor') || 0) + 1);
                if (D.cellMeta(c, 'hasDeletedProp')) {
                  hasMaybeAbsent = true;
                  maybeAbsentKeys.add('constructor');
                }
                if (!valByKey.has('constructor')) {
                  keyOrder.push('constructor');
                  valByKey.set('constructor', null);
                }
              }
              variantKeyLists.push(varKeys);
              if (firstVariantKeys === null) {
                firstVariantKeys = varKeys;
              } else if (varKeys.length !== firstVariantKeys.length ||
                  varKeys.some((vk, idx) => vk !== firstVariantKeys[idx])) {
                allVariantsSameKeys = false;
              }
              const isBoundedTa = !!(c && c.kind === 'TypedArray' && c.fields && c.fields.length &&
                c.fields.length.kind === D.V.CONCRETE && typeof c.fields.length.value === 'number' &&
                Number.isInteger(c.fields.length.value) && c.fields.length.value >= 0 &&
                c.fields.length.value <= 256);
              const os = D.cellMeta(c, 'opaqueSource') || (isBoundedTa ? null : D.cellMeta(c, 'any')) || null;
              const cw = D.cellMeta(c, 'computedWrite') || null;
              const cwk = D.cellMeta(c, 'computedWriteKey') || null;
              const ds = os || cw || null;
              if (ds) {
                hasUnknownDyn = true;
                if (ds.labels && ds.labels.size > 0) {
                  dynSrc = dynSrc ? D.join(dynSrc, ds) : ds;
                } else if (!dynSrc) {
                  dynSrc = ds;
                }
              }
              if (os) dynKeySrc = dynKeySrc ? D.join(dynKeySrc, os) : os;
              if (cwk) dynKeySrc = dynKeySrc ? D.join(dynKeySrc, cwk) : cwk;
              else if (cw) dynKeySrc = dynKeySrc ? D.join(dynKeySrc, cw) : cw;
              if (D.cellMeta(c, 'widened')) hasUnknownDyn = true;
            };
            const finishAllHeapCells = () => {
            let orderConsistent = allVariantsSameKeys;
            if (!allVariantsSameKeys && !dynSrc && !hasUnknownDyn && keyOrder.length > 0) {
              // Check whether all variants share a single consistent ECMA-262
              // enumeration supersequence (acyclic precedence DAG via Kahn's sort).
              const adj = new Map();
              const indeg = new Map();
              for (let ki = 0; ki < keyOrder.length; ki++) {
                adj.set(keyOrder[ki], new Set());
                indeg.set(keyOrder[ki], 0);
              }
              for (let vi = 0; vi < variantKeyLists.length; vi++) {
                const vk = variantKeyLists[vi];
                for (let j = 0; j + 1 < vk.length; j++) {
                  const u = vk[j];
                  const w = vk[j + 1];
                  const s = adj.get(u);
                  if (!s.has(w)) {
                    s.add(w);
                    indeg.set(w, indeg.get(w) + 1);
                  }
                }
              }
              const queue = [];
              for (let ki = 0; ki < keyOrder.length; ki++) {
                if (indeg.get(keyOrder[ki]) === 0) queue.push(keyOrder[ki]);
              }
              const topo = [];
              let qHead = 0;
              while (qHead < queue.length) {
                const cur = queue[qHead++];
                topo.push(cur);
                for (const nxt of adj.get(cur)) {
                  const d = indeg.get(nxt) - 1;
                  indeg.set(nxt, d);
                  if (d === 0) queue.push(nxt);
                }
              }
              if (topo.length === keyOrder.length) {
                keyOrder = topo;
                orderConsistent = true;
                for (let ki = 0; ki < keyOrder.length; ki++) {
                  const k = keyOrder[ki];
                  if (keyVariantCount.get(k) < totalNormalVariants) {
                    maybeAbsentKeys.add(k);
                    hasMaybeAbsent = true;
                  }
                }
              }
            }
            const firstCid = (resolvedVals[0] && resolvedVals[0].kind === D.V.OBJECT && resolvedVals[0].objId)
              ? resolvedVals[0].objId
              : ((resolvedVals[0] && resolvedVals[0].kind === D.V.CLOSURE && resolvedVals[0].fnCell) ? resolvedVals[0].fnCell : null);
            const srcBaseM = firstCid ? /^O:[^:]+:(i\d+|u\d+)/.exec(firstCid) : null;
            const srcTagSuf = srcBaseM ? ('_' + srcBaseM[1]) : '';
            const isEnumKeyListOp = (m === 'keys');
            let ownKeyOwnersSet = null;
            let sameRefTok = null;
            if (isKeyListOp && resolveOwnKeyRefToken && instr && Array.isArray(instr.args) &&
                instr.args.length >= 1 && !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
                unwrapPromiseValue(D.getReg(state, instr.args[0])) === arg) {
              const allNonProxyPlain = (isEnumKeyListOp || (emptyPrimCount === 0 && stringPrimCount === 0)) &&
                resolvedCells.every((c) => c &&
                (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' || c.kind === 'array' || c.kind === 'Function') &&
                !D.cellMeta(c, 'hasDeletedProp'));
              if (allNonProxyPlain) {
                sameRefTok = resolveOwnKeyRefToken(ctx, state, instr.args[0], true);
              }
            }
            if (isKeyListOp && resolvedCells.length > 0 && (isEnumKeyListOp || emptyPrimCount === 0) && stringPrimCount === 0) {
              let allPlainNonSummary = true;
              const ownerIds = [];
              for (let ci = 0; ci < resolvedCells.length; ci++) {
                const c = resolvedCells[ci];
                const rv = resolvedVals[ci];
                const cid = (rv && rv.kind === D.V.OBJECT && rv.objId) ? rv.objId
                  : ((rv && rv.kind === D.V.CLOSURE && rv.fnCell) ? rv.fnCell : null);
                if (!cid || !c || (c.kind !== 'Object' && c.kind !== 'object' &&
                    c.kind !== 'Array' && c.kind !== 'array' && c.kind !== 'Function')) {
                  allPlainNonSummary = false;
                  break;
                }
                D.noteAuxMetaRead(state.heap, cid, D.AUX_META_IS_SUMMARY);
                if (c.isSummary || D.cellMeta(c, 'hasDeletedProp')) {
                  allPlainNonSummary = false;
                  break;
                }
                if (ownerIds.indexOf(cid) === -1) ownerIds.push(cid);
              }
              if (allPlainNonSummary && ownerIds.length > 0) {
                if (sameRefTok) ownerIds.push(sameRefTok);
                ownKeyOwnersSet = D.freezeSet(ownerIds);
              } else if (sameRefTok) {
                ownKeyOwnersSet = D.freezeSet([sameRefTok]);
              }
            }
            const ownKeyExtra = ownKeyOwnersSet
              ? (isEnumKeyListOp
                ? { ownKeyOf: ownKeyOwnersSet, forInOf: ownKeyOwnersSet, keyFresh: true }
                : { ownKeyOf: ownKeyOwnersSet, keyFresh: true })
              : null;
            const items = [];
            let pairIdx = 0;
            for (let ki = 0; ki < keyOrder.length; ki++) {
              const k = keyOrder[ki];
              const fv = valByKey.get(k);
              if (isKeyListOp) {
                let kVal = D.concrete(k, 'string', loc);
                if (ownKeyExtra) kVal = Object.freeze(Object.assign({}, kVal, ownKeyExtra));
                items.push(kVal);
              } else if (m === 'values') {
                items.push(fv);
              } else {
                const pair = allocArrayFromValues(
                  ctx, state, instr, 'oe' + (pairIdx++) + srcTagSuf,
                  [D.concrete(k, 'string', loc), fv], 2, loc
                );
                state = pair.state;
                items.push(pair.ref);
              }
            }
            if (dynSrc) {
              const keySrc = dynKeySrc || dynSrc;
              let dynKey = D.opaque(keySrc.assumptionIds || [], 'String', loc, keySrc.labels);
              if (isKeyListOp) {
                const opCell = D.overlayGet(state.heap, 'builtin:Object.prototype');
                const opCw = opCell && D.cellMeta(opCell, 'computedWrite');
                const opCwk = opCw ? D.cellMeta(opCell, 'computedWriteKey') : null;
                const opCwMayHitProto = !!(opCw && (!opCwk || !D.disjunctVariants(opCwk).every(kv =>
                  kv && (kv.kind === D.V.INTERVAL ||
                    (kv.kind === D.V.CONCRETE && String(kv.value) !== '__proto__') ||
                    (kv.sanitizedFor && (kv.sanitizedFor.has('!__proto__') || kv.sanitizedFor.has('num'))))
                )));
                const objProtoHasIntactProtoSetter = !(opCell && (
                  (opCell.fields && hasOwn(opCell.fields, '__proto__')) ||
                  (opCell.getters && hasOwn(opCell.getters, '__proto__')) ||
                  (opCell.setters && hasOwn(opCell.setters, '__proto__')) ||
                  D.cellMeta(opCell, 'definedOwnProto') ||
                  D.cellMeta(opCell, 'hasDeletedProp') ||
                  opCwMayHitProto ||
                  D.cellMeta(opCell, 'opaqueSource')
                ));
                const SPECIAL_K = ['__proto__', 'constructor', 'prototype'];
                let allFromComputedWrite = resolvedCells.length > 0;
                let interSan = stringPrimCount > 0 ? new Set(['!__proto__', '!constructor', '!prototype']) : null;
                let allNoOwnProto = resolvedCells.length > 0;
                const intersectInto = (cur, add) => {
                  if (!add || add.size === 0) return null;
                  if (cur === null) return new Set(add);
                  for (const f of cur) { if (!add.has(f)) cur.delete(f); }
                  return cur.size > 0 ? cur : null;
                };
                for (let ci = 0; ci < resolvedCells.length; ci++) {
                  const c = resolvedCells[ci];
                  const hasCellCw = !!D.cellMeta(c, 'computedWrite');
                  const hasCellAny = !!D.cellMeta(c, 'any');
                  const hasCellOs = !!D.cellMeta(c, 'opaqueSource');
                  const isArrCell = c.kind === 'Array' || c.kind === 'array';
                  if (c.nullProto || c.protoUnknown ||
                      (c.fields && hasOwn(c.fields, '__proto__')) ||
                      (c.getters && hasOwn(c.getters, '__proto__')) ||
                      (c.setters && hasOwn(c.setters, '__proto__')) ||
                      D.cellMeta(c, 'definedOwnProto') || hasCellOs) {
                    allNoOwnProto = false;
                  } else if (hasCellCw) {
                    if (!objProtoHasIntactProtoSetter) {
                      allNoOwnProto = false;
                    } else {
                      const pSeen = new Set();
                      const pQueue = D.cellProtos(c).slice();
                      for (let qi = 0; qi < pQueue.length && allNoOwnProto; qi++) {
                        const pid = pQueue[qi];
                        if (pid === null) { allNoOwnProto = false; break; }
                        if (pid === 'builtin:Object.prototype' || pSeen.has(pid)) continue;
                        pSeen.add(pid);
                        if (typeof pid !== 'string') { allNoOwnProto = false; break; }
                        const pc = D.overlayGet(state.heap, pid);
                        if (!pc) {
                          if (pid.startsWith('builtin:') && pid.endsWith('.prototype')) continue;
                          allNoOwnProto = false;
                          break;
                        }
                        if (pc.nullProto || pc.protoUnknown ||
                            (pc.fields && hasOwn(pc.fields, '__proto__')) ||
                            (pc.getters && hasOwn(pc.getters, '__proto__')) ||
                            (pc.setters && hasOwn(pc.setters, '__proto__')) ||
                            D.cellMeta(pc, 'definedOwnProto') || D.cellMeta(pc, 'opaqueSource')) {
                          allNoOwnProto = false;
                          break;
                        }
                        const nps = D.cellProtos(pc);
                        for (let ni = 0; ni < nps.length; ni++) pQueue.push(nps[ni]);
                      }
                    }
                  }
                  if (hasCellOs || (!isArrCell && hasCellAny)) {
                    allFromComputedWrite = false;
                  } else {
                    // Array `meta.any` only holds integer-index keys ("0".."4294967294"),
                    // which can never equal __proto__, constructor, or prototype.
                    if (isArrCell && hasCellAny) {
                      interSan = intersectInto(interSan, new Set(['!__proto__', '!constructor', '!prototype']));
                      if (!interSan) allFromComputedWrite = false;
                    }
                    if (hasCellCw) {
                      const cwk = D.cellMeta(c, 'computedWriteKey');
                      const cwkSan = cwk ? (() => {
                        const kvs = D.disjunctVariants(cwk);
                        let common = null;
                        for (let ki = 0; ki < kvs.length; ki++) {
                          const kv = kvs[ki];
                          if (!kv || kv.kind === D.V.BOTTOM) continue;
                          let vSet = null;
                          if (kv.kind === D.V.INTERVAL) {
                            vSet = new Set(['!__proto__', '!constructor', '!prototype']);
                          } else if (kv.kind === D.V.CONCRETE) {
                            const ks = String(kv.value);
                            vSet = new Set();
                            for (let si = 0; si < SPECIAL_K.length; si++) {
                              if (ks !== SPECIAL_K[si]) vSet.add('!' + SPECIAL_K[si]);
                            }
                            if (kv.sanitizedFor && kv.sanitizedFor.size > 0) {
                              for (const f of kv.sanitizedFor) vSet.add(f);
                            }
                          } else if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
                            vSet = new Set();
                            for (let si = 0; si < SPECIAL_K.length; si++) {
                              const sk = SPECIAL_K[si];
                              if (kv.values.every(x => String(x) !== sk)) vSet.add('!' + sk);
                            }
                            if (kv.sanitizedFor && kv.sanitizedFor.size > 0) {
                              for (const f of kv.sanitizedFor) vSet.add(f);
                            }
                          } else if (kv.sanitizedFor && kv.sanitizedFor.size > 0) {
                            vSet = kv.sanitizedFor;
                          }
                          if (!vSet || vSet.size === 0) return null;
                          common = intersectInto(common, vSet);
                          if (!common) return null;
                        }
                        return common;
                      })() : null;
                      if (!cwkSan) {
                        allFromComputedWrite = false;
                      } else {
                        interSan = intersectInto(interSan, cwkSan);
                        if (!interSan) allFromComputedWrite = false;
                      }
                    }
                  }
                }
                let interOmit = null;
                for (let ci = 0; ci < resolvedCells.length; ci++) {
                  const c = resolvedCells[ci];
                  const osV = D.cellMeta(c, 'opaqueSource');
                  const anyV = D.cellMeta(c, 'any');
                  const hasDyn = !!(osV || D.cellMeta(c, 'computedWrite') || anyV);
                  if (!hasDyn) continue;
                  const ov = D.cellMeta(c, 'restOmit');
                  if (!ov || ov.kind !== D.V.CONCRETE || typeof ov.value !== 'string' ||
                      (anyV && anyV !== osV)) {
                    interOmit = null;
                    break;
                  }
                  const hasCw = !!D.cellMeta(c, 'computedWrite');
                  const cwk = hasCw ? D.cellMeta(c, 'computedWriteKey') : null;
                  const cSet = new Set();
                  const parts = ov.value.split('\0');
                  for (let pi = 0; pi < parts.length; pi++) {
                    const ok = parts[pi];
                    if (!ok) continue;
                    if ((c.fields && hasOwn(c.fields, ok)) ||
                        (c.getters && hasOwn(c.getters, ok)) ||
                        (c.setters && hasOwn(c.setters, ok))) {
                      continue;
                    }
                    if (hasCw) {
                      if (!cwk) continue;
                      const kvs = D.disjunctVariants(cwk);
                      if (kvs.length === 0 || !kvs.every(kv => kv && kv.sanitizedFor && kv.sanitizedFor.has('!' + ok))) {
                        continue;
                      }
                    }
                    cSet.add(ok);
                  }
                  if (cSet.size === 0) { interOmit = null; break; }
                  if (interOmit === null) interOmit = cSet;
                  else {
                    for (const ok of interOmit) { if (!cSet.has(ok)) interOmit.delete(ok); }
                    if (interOmit.size === 0) { interOmit = null; break; }
                  }
                }
                const hasLabels = !!(dynKey.labels && dynKey.labels.size > 0);
                let keySan = null;
                if (allFromComputedWrite && interSan && interSan.size > 0) {
                  for (const tok of interSan) {
                    if (hasLabels || tok === '!__proto__' || tok === '!constructor' || tok === '!prototype' ||
                        tok.startsWith('!str:') || tok.startsWith('!sub:')) {
                      if (!keySan) keySan = new Set();
                      keySan.add(tok);
                    }
                  }
                }
                if (allNoOwnProto) {
                  if (!keySan) keySan = new Set();
                  keySan.add('!__proto__');
                }
                if (interOmit && interOmit.size > 0) {
                  if (!keySan) keySan = new Set();
                  for (const ok of interOmit) keySan.add('!' + ok);
                }
                if (keySan && keySan.size > 0) {
                  dynKey = D.withSanitizedFor(dynKey, D.freezeSet(keySan));
                }
                if (ownKeyExtra) {
                  dynKey = Object.freeze(Object.assign({}, dynKey, ownKeyExtra));
                }
                items.push(dynKey);
              } else if (m === 'values') {
                items.push(dynSrc);
              } else {
                const pair = allocArrayFromValues(
                  ctx, state, instr, 'oe' + (pairIdx++) + srcTagSuf,
                  [dynKey, dynSrc], 2, loc
                );
                state = pair.state;
                items.push(pair.ref);
              }
            }
            const ovTag = 'ov' + srcTagSuf;
            let outItems = items;
            let exactLen = (dynSrc || hasUnknownDyn || hasMaybeAbsent || !orderConsistent) ? null : items.length;
            let arrOpts;
            if (!dynSrc && !hasUnknownDyn && hasMaybeAbsent && orderConsistent && items.length > 0) {
              // Every key in `keyOrder` is in exact ECMA-262 enumeration order;
              // some subset (`maybeAbsentKeys`) may be absent at runtime.
              // A key at original index `p` can shift left by at most the count
              // `maBefore[p]` of maybe-absent keys before `p`. Keys strictly
              // before the first maybe-absent key stay at exact indices, and
              // `length` is bounded in exact integer `[defCount, items.length]`.
              const maBefore = new Array(keyOrder.length);
              let maSeen = 0;
              let defCount = 0;
              for (let p = 0; p < keyOrder.length; p++) {
                maBefore[p] = maSeen;
                if (maybeAbsentKeys.has(keyOrder[p])) maSeen++;
                else defCount++;
              }
              if (defCount === 0) {
                // Every key is maybe-absent: summarize all items into `meta.any`
                // with exact bounded length `[0, items.length]` in O(N log N)
                // instead of materializing N quadratic suffix OneOf slots.
                outItems = [];
                arrOpts = {
                  lengthVal: D.interval(0, items.length, loc, undefined, true),
                  anyElem: D.joinMany(items, ctx.typeDB),
                };
              } else {
                // `p - maBefore[p]` is monotonically non-decreasing in `p`, so the
                // reachable items for slot `pos` form a contiguous slice `[pos, right)`
                // computable via a single two-pointer sweep + bulk `D.joinMany`.
                outItems = new Array(items.length);
                const maFields = new Set();
                let right = 0;
                for (let pos = 0; pos < items.length; pos++) {
                  if (right < pos) right = pos;
                  while (right < items.length && right - maBefore[right] <= pos) right++;
                  if (right <= pos + 1) {
                    outItems[pos] = items[pos];
                  } else {
                    outItems[pos] = D.joinMany(items.slice(pos, right), ctx.typeDB);
                  }
                  if (pos >= defCount) maFields.add(String(pos));
                }
                arrOpts = {
                  lengthVal: D.interval(defCount, items.length, loc, undefined, true),
                  maybeAbsentFields: maFields,
                  denseBounded: true,
                };
              }
            } else if ((dynSrc || hasUnknownDyn || !orderConsistent) && items.length > 0) {
              // ECMA-262 §10.1.11.1 OrdinaryOwnPropertyKeys orders array-index
              // keys before string keys and string keys by creation order, so
              // dynamic writes, opaque sources, or inconsistent variant orders
              // can place any key at index 0. Summarize into `meta.any` instead
              // of pinning known keys to fixed indices.
              const anySummaryCell = resolvedCells.some((c) => c && c.isSummary);
              let defCount = 0;
              if (!anySummaryCell) {
                for (let p = 0; p < keyOrder.length; p++) {
                  const k = keyOrder[p];
                  if (!maybeAbsentKeys.has(k) && keyVariantCount.get(k) === totalNormalVariants) defCount++;
                }
              }
              outItems = [];
              arrOpts = {
                lengthVal: D.interval(
                  defCount,
                  (dynSrc || hasUnknownDyn) ? Infinity : items.length,
                  loc, undefined, true
                ),
                anyElem: D.joinMany(items, ctx.typeDB),
              };
            } else if (!dynSrc && !hasUnknownDyn && exactLen != null) {
              arrOpts = { denseBounded: true };
            }
            const res = allocArrayFromValues(ctx, state, instr, ovTag, outItems, exactLen, loc, arrOpts);
            return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
            };
            for (let ci = 0; ci < resolvedCells.length; ci++) {
              const c = resolvedCells[ci];
              const rv = resolvedVals[ci];
              // Accessor properties are keys too; `values` / `entries`
              // read them (the getter runs), the key lists do not.
              const own = enumerableOwnEntries(ctx, state, rv, c, loc, {
                includeNonEnumerable: m === 'getOwnPropertyNames',
                keysOnly: isKeyListOp,
              });
              if (own && typeof own.then === 'function') {
                return (async () => {
                  consumeOwnCell(c, rv, await own);
                  for (let ci2 = ci + 1; ci2 < resolvedCells.length; ci2++) {
                    const c2 = resolvedCells[ci2];
                    const rv2 = resolvedVals[ci2];
                    consumeOwnCell(c2, rv2, await enumerableOwnEntries(ctx, state, rv2, c2, loc, {
                      includeNonEnumerable: m === 'getOwnPropertyNames',
                      keysOnly: isKeyListOp,
                    }));
                  }
                  return finishAllHeapCells();
                })();
              }
              consumeOwnCell(c, rv, own);
            }
            return finishAllHeapCells();
          }
          const reached = collectReachableHeapTaint(state, [arg]);
          let elemVal;
          if (isKeyListOp) {
            elemVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
            if (resolveOwnKeyRefToken && instr && Array.isArray(instr.args) &&
                instr.args.length >= 1 && !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
                unwrapPromiseValue(D.getReg(state, instr.args[0])) === arg) {
              const allSafeOwnKeys = variants.length > 0 && variants.every((vv) => {
                if (!vv || vv.kind === D.V.BOTTOM) return true;
                if (vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined || isZeroOwnPrim(vv.value))) return true;
                if (vv.kind === D.V.INTERVAL) return true;
                if (vv.kind === D.V.OBJECT && vv.objId) {
                  const c = D.overlayGet(state.heap, vv.objId);
                  if (!c && typeof vv.objId === 'string' && vv.objId.startsWith('builtin:') && vv.objId.endsWith('.prototype')) {
                    return true;
                  }
                  return !!(c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' || c.kind === 'array' || c.kind === 'Function') &&
                    !D.cellMeta(c, 'hasDeletedProp'));
                }
                if (vv.kind === D.V.CLOSURE && vv.fnCell) {
                  const c = D.overlayGet(state.heap, vv.fnCell);
                  return !!(c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Function') &&
                    !D.cellMeta(c, 'hasDeletedProp'));
                }
                return !!(vv.kind === D.V.OPAQUE &&
                  (vv.jsonDecoded || (vv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) &&
                  !(ctx && ctx.opaque.metaMutated));
              });
              if (allSafeOwnKeys) {
                const refTok = resolveOwnKeyRefToken(ctx, state, instr.args[0], true);
                if (refTok) {
                  const refSet = D.freezeSet([refTok]);
                  const fallbackExtra = (m === 'keys')
                    ? { ownKeyOf: refSet, forInOf: refSet, keyFresh: true }
                    : { ownKeyOf: refSet, keyFresh: true };
                  elemVal = Object.freeze(Object.assign({}, elemVal, fallbackExtra));
                }
              }
            }
            const unwrapKeySym = (symName) => {
              if (!symName || !ctx || !ctx.symbols) return symName || null;
              let cur = symName;
              const seen = new Set();
              while (cur && !seen.has(cur)) {
                seen.add(cur);
                const sm = ctx.symbols.table[cur];
                if (sm && sm.parent && sm.prop === '0' && !sm.splitRoot &&
                    !(ctx.symbols.table[sm.parent] && ctx.symbols.table[sm.parent].splitRoot)) {
                  cur = sm.parent;
                  continue;
                }
                break;
              }
              return cur;
            };
            let argKeySym = null;
            for (let vi = 0; vi < variants.length; vi++) {
              const sv = variants[vi];
              if (!sv || sv.kind === D.V.BOTTOM || (sv.kind === D.V.CONCRETE && (sv.value === null || sv.value === undefined))) continue;
              let cand = sv._keySourceSym || (sv.formula && sv.formula.symName) || null;
              if (!cand && sv.kind === D.V.OBJECT && sv.objId && state && state.heap) {
                const sc = D.overlayGet(state.heap, sv.objId);
                const os = sc ? D.cellMeta(sc, 'opaqueSource') : null;
                if (os) cand = os._keySourceSym || (os.formula && os.formula.symName) || null;
              }
              cand = unwrapKeySym(cand);
              if (!cand) continue;
              if (argKeySym === null) argKeySym = cand;
              else if (argKeySym !== cand) { argKeySym = null; break; }
            }
            if (argKeySym) {
              elemVal = Object.freeze(Object.assign({}, elemVal, { _keySourceSym: argKeySym }));
            }
          } else if (m === 'values') {
            elemVal = D.opaque(reached.chainIds, null, loc, reached.labels);
          } else {
            let entryKey = D.opaque(reached.chainIds, 'String', loc, reached.labels);
            let entryVal = D.opaque(reached.chainIds, null, loc, reached.labels);
            if (variants.length === 1 && variants[0]) {
              const sv = variants[0];
              const cand = sv._keySourceSym || (sv.formula && sv.formula.symName) || null;
              if (cand) {
                entryKey = Object.freeze(Object.assign({}, entryKey, { _keySourceSym: cand }));
                entryVal = Object.freeze(Object.assign({}, entryVal, { _keySourceSym: cand }));
              }
            }
            const pair = allocArrayFromValues(
              ctx, state, instr, 'oe',
              [entryKey, entryVal],
              2, loc
            );
            state = pair.state;
            elemVal = pair.ref;
          }
          const res = allocArrayFromValues(ctx, state, instr, 'ov', [elemVal], null, loc);
          return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
        }
        case 'fromEntries': return (async () => {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const primThrow = classifyNonObjectThrow(arg);
          if (primThrow === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = primThrow === 'may';
          if (anyMayThrow) state = markMayThrow(state);
          const objId = siteObjId(ctx, state, instr, 'of');
          const fields = Object.create(null);
          let symbols = null;
          let meta = null;
          let objLabels = D.EMPTY_LABELS;
          let objChainIds = [];
          const recordKeyVal = (ek, ev, weakEntry) => {
            const keyVars = ek ? D.disjunctVariants(ek) : [D.concrete(undefined, undefined, loc)];
            const isW = weakEntry || keyVars.length > 1;
            for (let ki = 0; ki < keyVars.length; ki++) {
              const kv = keyVars[ki];
              if (kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' && kv.symbolName) {
                if (!symbols) symbols = Object.create(null);
                symbols[kv.symbolName] = (isW || hasOwn(symbols, kv.symbolName))
                  ? (hasOwn(symbols, kv.symbolName) ? D.join(symbols[kv.symbolName], ev) : ev)
                  : ev;
                continue;
              }
              if (kv && kv.kind === D.V.CONCRETE && typeof kv.value !== 'symbol') {
                let ks = null;
                if (kv.value && typeof kv.value === 'object') {
                  const rxSrc = RX.regexSourceOf(kv.value);
                  if (rxSrc) ks = '/' + (rxSrc.pattern || '(?:)') + '/' + (rxSrc.flags || '');
                } else {
                  ks = String(kv.value);
                }
                if (ks !== null) {
                  fields[ks] = hasOwn(fields, ks) ? D.join(fields[ks], ev) : ev;
                  continue;
                }
              }
              if (ev && ev.labels && ev.labels.size > 0) {
                objLabels = mergeLabelSets(objLabels, ev.labels);
              }
              if (!meta) meta = Object.create(null);
              meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, ev) : ev;
              if (!(kv && kv.sanitizedFor && kv.sanitizedFor.has('!__proto__'))) {
                meta.definedOwnProto = D.concrete(true, 'boolean', loc);
              }
            }
          };
          const absorbPairEntry = (entry, weakOuter) => {
            const eVars = entry ? D.disjunctVariants(entry) : [];
            const isW = weakOuter || eVars.length > 1;
            for (let ei = 0; ei < eVars.length; ei++) {
              const ev0 = eVars[ei];
              if (isDefPrimitive(ev0)) {
                anyMayThrow = true;
                state = markMayThrow(state);
                continue;
              }
              if (ev0 && ev0.kind === D.V.OBJECT && ev0.objId) {
                const ec = D.overlayGet(state.heap, ev0.objId);
                if (ec && ec.fields) {
                  const ek = hasOwn(ec.fields, '0') ? ec.fields['0'] : D.concrete(undefined, undefined, loc);
                  const ev = hasOwn(ec.fields, '1') ? ec.fields['1'] : D.concrete(undefined, undefined, loc);
                  recordKeyVal(ek, ev, isW);
                }
              } else if (ev0 && (ev0.kind === D.V.OPAQUE || ev0.kind === D.V.TOP)) {
                const reachedE = collectReachableHeapTaint(state, [ev0]);
                if (reachedE.labels.size > 0) objLabels = mergeLabelSets(objLabels, reachedE.labels);
                if (!meta) meta = Object.create(null);
                const valE = D.opaque(reachedE.chainIds, null, loc, reachedE.labels);
                meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, valE) : valE;
                meta.definedOwnProto = D.concrete(true, 'boolean', loc);
              }
            }
          };
          const outerVars = D.disjunctVariants(arg).filter(v => !isDefPrimitive(v));
          const multiOuter = outerVars.length > 1;
          let handledConcrete = false;
          for (let oi = 0; oi < outerVars.length; oi++) {
            const iv = outerVars[oi];
            const web = collectWebPairEntries(ctx, state, iv, loc);
            if (web) {
              handledConcrete = true;
              for (const ent of web.entries) {
                recordKeyVal(ent.key, ent.val, multiOuter);
              }
              if (web.hasTainted) {
                if (web.chainIds.length > 0) objChainIds = objChainIds.concat(web.chainIds);
                if (web.kind === 'URLSearchParams') {
                  if (!meta) meta = Object.create(null);
                  meta.urlParamsBacked = D.concrete(true, 'boolean', loc);
                  meta.definedOwnProto = D.concrete(true, 'boolean', loc);
                } else {
                  objLabels = mergeLabelSets(objLabels, web.taintedLabels);
                  if (!meta) meta = Object.create(null);
                  const ov = D.opaque(web.chainIds, web.kind === 'Headers' ? 'String' : null, loc, web.taintedLabels);
                  meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, ov) : ov;
                  meta.definedOwnProto = D.concrete(true, 'boolean', loc);
                }
              }
              continue;
            }
            if (iv && iv.kind === D.V.OBJECT && iv.objId) {
              handledConcrete = true;
              const c = D.overlayGet(state.heap, iv.objId);
              if (isMapCell(iv, c)) {
                const me = collectMapEntries(c, loc);
                for (const ent of me.entries) {
                  recordKeyVal(ent.key, ent.val, multiOuter);
                }
                if (me.hasDynamic && me.joinedVals) {
                  if (me.joinedVals.labels && me.joinedVals.labels.size > 0) {
                    objLabels = mergeLabelSets(objLabels, me.joinedVals.labels);
                  }
                  if (!meta) meta = Object.create(null);
                  meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, me.joinedVals) : me.joinedVals;
                  meta.definedOwnProto = D.concrete(true, 'boolean', loc);
                }
              } else if (c && (isGeneratorCell(iv, c) || isSetCell(iv, c))) {
                if (c.entries) {
                  for (const k in c.entries) absorbPairEntry(c.entries[k], multiOuter);
                }
                const anyItem = D.cellMeta(c, 'any');
                if (anyItem) absorbPairEntry(anyItem, true);
              } else if (c && isArrayCell(iv, c) && c.fields) {
                const info = inspectArrayCell(c);
                if (info.exactLen !== null) {
                  for (let i = 0; i < info.exactLen; i++) {
                    if (hasOwn(info.fields, String(i))) absorbPairEntry(info.fields[String(i)], multiOuter);
                    else { anyMayThrow = true; state = markMayThrow(state); }
                  }
                } else {
                  for (const k in c.fields) {
                    if (c.kind === 'Array' && !(/^(?:0|[1-9]\d*)$/.test(k) && Number(k) < 0xffffffff)) continue;
                    absorbPairEntry(c.fields[k], true);
                  }
                  const anyItem = D.cellMeta(c, 'any');
                  if (anyItem) absorbPairEntry(anyItem, true);
                }
              } else if (c) {
                const customIt = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
                if (customIt) {
                  state = customIt.state;
                  for (let ci = 0; ci < customIt.items.length; ci++) absorbPairEntry(customIt.items[ci], multiOuter || !customIt.exact);
                } else if (c.fields) {
                  for (const k in c.fields) {
                    absorbPairEntry(c.fields[k], multiOuter);
                  }
                }
              }
            } else if (iv) {
              const reached = collectReachableHeapTaint(state, [iv]);
              objLabels = mergeLabelSets(objLabels, reached.labels);
              if (!handledConcrete && outerVars.length === 1 && objLabels.size > 0) {
                return { state, value: D.opaque(reached.chainIds, 'Object', loc, objLabels), mayThrow: anyMayThrow };
              }
              if (objLabels.size > 0) {
                if (!meta) meta = Object.create(null);
                const ov = D.opaque(reached.chainIds, null, loc, reached.labels);
                meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, ov) : ov;
                meta.definedOwnProto = D.concrete(true, 'boolean', loc);
              }
            }
          }
          const cellObj = {
            kind: 'object', fields: Object.freeze(fields), typeName: null, origin: loc,
          };
          if (symbols) cellObj.symbols = Object.freeze(symbols);
          if (meta) cellObj.meta = Object.freeze(meta);
          const cell = Object.freeze(cellObj);
          state = writeHeapCell(state, objId, cell);
          let ref = D.objectRef(objId, null, loc);
          if (objLabels.size > 0) ref = D.withLabels(ref, objLabels);
          if (objChainIds.length > 0) ref = D.withAssumptionIds(ref, objChainIds);
          return { state, value: ref, mayThrow: anyMayThrow };
        })();
        case 'getOwnPropertySymbols': {
          const arg = effectiveArgs.length > 0
            ? unwrapPromiseValue(effectiveArgs[0])
            : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') { anyMayThrow = true; state = markMayThrow(state); }
          // ECMA-262 built-in own Symbol properties on the 6 closed standard
          // prototypes and their constructors (none have @@toStringTag).
          const BUILTIN_PROTO_OWN_SYMS = {
            'builtin:Object.prototype': [],
            'builtin:Number.prototype': [],
            'builtin:Boolean.prototype': [],
            'builtin:Function.prototype': ['hasInstance'],
            'builtin:Array.prototype': ['iterator', 'unscopables'],
            'builtin:String.prototype': ['iterator'],
          };
          const GLOBAL_CTOR_OWN_SYMS = {
            GlobalObjectCtor: { cell: 'dom:global:Object', syms: [] },
            GlobalArrayCtor: { cell: 'dom:global:Array', syms: ['species'] },
            GlobalFunctionCtor: { cell: 'dom:global:Function', syms: [] },
            GlobalStringCtor: { cell: 'dom:global:String', syms: [] },
            GlobalNumber: { cell: 'dom:global:Number', syms: [] },
            GlobalBoolean: { cell: 'dom:global:Boolean', syms: [] },
          };
          const variants = D.disjunctVariants(arg);
          const seen = new Set();
          const syms = [];
          let unknownSyms = false;
          let minSymCount = Infinity;
          let maxSymCount = 0;
          let validVariants = 0;
          let firstNonEmptyKey = null;
          let distinctNonEmpty = false;
          const cwMayBeSym = (c) => {
            const cw = D.cellMeta(c, 'computedWrite');
            const cwk = D.cellMeta(c, 'computedWriteKey');
            if (!cw || cw.kind === D.V.BOTTOM) return false;
            const kvMayBeSym = (kv) => {
              if (!kv || kv.kind === D.V.BOTTOM) return false;
              if (kv.kind === D.V.TOP) return true;
              if (kv.kind === D.V.OPAQUE) {
                if (kv.typeName === 'Symbol') return true;
                if (!kv.typeName) {
                  if (kv.jsonDecoded) return false;
                  if (kv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated)) return false;
                  return true;
                }
              }
              return false;
            };
            return !cwk || D.disjunctVariants(cwk).some(kvMayBeSym);
          };
          const addSymName = (k, vSeen) => {
            if (k === 'any') { unknownSyms = true; return false; }
            vSeen.add(k);
            if (!seen.has(k)) {
              seen.add(k);
              syms.push(Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: k })));
            }
            return true;
          };
          const collectCellSyms = (c, vSeen) => {
            if (!c) return true;
            if (c.kind === 'Proxy' || D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'anySymbol') || cwMayBeSym(c)) {
              unknownSyms = true;
              return false;
            }
            const maps = [c.symbols, c.symbolGetters, c.symbolSetters];
            for (let mi = 0; mi < maps.length; mi++) {
              const mp = maps[mi];
              if (!mp) continue;
              for (const k in mp) {
                if (!addSymName(k, vSeen)) return false;
              }
            }
            return true;
          };
          const noteVariantSet = (vSeen, vMin, vMax, isSubsets) => {
            if (vMin < minSymCount) minSymCount = vMin;
            if (vMax > maxSymCount) maxSymCount = vMax;
            if (isSubsets && vSeen.size > 1) distinctNonEmpty = true;
            if (vSeen.size > 0) {
              const sig = Array.from(vSeen).join('\0');
              if (firstNonEmptyKey === null) firstNonEmptyKey = sig;
              else if (firstNonEmptyKey !== sig) distinctNonEmpty = true;
            }
          };
          for (let vi = 0; vi < variants.length; vi++) {
            const v = variants[vi];
            if (!v || v.kind === D.V.BOTTOM) continue;
            if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
            validVariants++;
            if (v.kind === D.V.OBJECT && v.objId) {
              const c = D.overlayGet(state.heap, v.objId);
              const bpOwn = hasOwn(BUILTIN_PROTO_OWN_SYMS, v.objId) ? BUILTIN_PROTO_OWN_SYMS[v.objId] : null;
              if (bpOwn) {
                const vSeen = new Set();
                for (let bi = 0; bi < bpOwn.length; bi++) addSymName(bpOwn[bi], vSeen);
                if (c && !collectCellSyms(c, vSeen)) break;
                const hasDel = !!(c && D.cellMeta(c, 'hasDeletedProp'));
                noteVariantSet(vSeen, hasDel ? 0 : vSeen.size, vSeen.size, hasDel);
              } else {
                if (!c || !collectCellSyms(c, new Set())) {
                  if (!c) unknownSyms = true;
                  break;
                }
                const vSeen = new Set();
                collectCellSyms(c, vSeen);
                noteVariantSet(vSeen, vSeen.size, vSeen.size, false);
              }
            } else if (v.kind === D.V.CLOSURE) {
              const vSeen = new Set();
              if (v.fnCell) {
                const fc = D.overlayGet(state.heap, v.fnCell);
                if (fc && !collectCellSyms(fc, vSeen)) break;
              }
              noteVariantSet(vSeen, vSeen.size, vSeen.size, false);
            } else if (v.kind === D.V.BOUND_METHOD) {
              const bKey = 'dom:bound:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '');
              const bc = state.heap ? D.overlayGet(state.heap, bKey) : null;
              const vSeen = new Set();
              if (bc && !collectCellSyms(bc, vSeen)) break;
              noteVariantSet(vSeen, vSeen.size, vSeen.size, false);
            } else if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
                       v.kind === D.V.STR_PATTERN ||
                       (v.kind === D.V.OPAQUE && (
                         (v.jsonDecoded && !(ctx && ctx.opaque.metaMutated)) ||
                         v.typeName === 'String' || v.typeName === 'Number' ||
                         v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol'
                       ))) {
              // ECMA-262 §20.1.2.11 + §25.5.1: boxed primitives and unmutated
              // JSON.parse values have no own Symbol-keyed properties.
              if (0 < minSymCount) minSymCount = 0;
            } else if (v.kind === D.V.OPAQUE && v.typeName && hasOwn(GLOBAL_CTOR_OWN_SYMS, v.typeName)) {
              const gSpec = GLOBAL_CTOR_OWN_SYMS[v.typeName];
              const gc = state.heap ? D.overlayGet(state.heap, gSpec.cell) : null;
              const vSeen = new Set();
              for (let bi = 0; bi < gSpec.syms.length; bi++) addSymName(gSpec.syms[bi], vSeen);
              if (gc && !collectCellSyms(gc, vSeen)) break;
              const hasDel = !!(gc && D.cellMeta(gc, 'hasDeletedProp'));
              noteVariantSet(vSeen, hasDel ? 0 : vSeen.size, vSeen.size, hasDel);
            } else if (v.kind === D.V.OPAQUE && v.jsonOrProto &&
                       !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated))) {
              // ECMA-262 closure of JSON values + standard built-in prototypes
              // and their constructors/methods. Own symbols are drawn only from
              // the candidate intrinsics (plain JSON objects/primitives have 0).
              const vSeen = new Set();
              const checkProtos = [];
              const checkGlobals = [];
              const tn = v.typeName;
              if (tn === 'Function') {
                checkProtos.push('builtin:Function.prototype');
                checkGlobals.push('GlobalObjectCtor', 'GlobalArrayCtor', 'GlobalFunctionCtor', 'GlobalStringCtor', 'GlobalNumber', 'GlobalBoolean');
              } else if (tn === 'Array') {
                checkProtos.push('builtin:Array.prototype');
              } else if (tn === 'Object') {
                checkProtos.push('builtin:Object.prototype', 'builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
                if (!v.notArray) checkProtos.push('builtin:Array.prototype');
              } else {
                checkProtos.push('builtin:Object.prototype', 'builtin:Function.prototype', 'builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
                if (!v.notArray) checkProtos.push('builtin:Array.prototype');
                checkGlobals.push('GlobalObjectCtor', 'GlobalArrayCtor', 'GlobalFunctionCtor', 'GlobalStringCtor', 'GlobalNumber', 'GlobalBoolean');
              }
              for (let pi = 0; pi < checkProtos.length; pi++) {
                const pid = checkProtos[pi];
                const bpOwn = BUILTIN_PROTO_OWN_SYMS[pid];
                for (let bi = 0; bi < bpOwn.length; bi++) addSymName(bpOwn[bi], vSeen);
                const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                if (pc && !collectCellSyms(pc, vSeen)) break;
              }
              if (unknownSyms) break;
              for (let gi = 0; gi < checkGlobals.length; gi++) {
                const gSpec = GLOBAL_CTOR_OWN_SYMS[checkGlobals[gi]];
                for (let bi = 0; bi < gSpec.syms.length; bi++) addSymName(gSpec.syms[bi], vSeen);
                const gc = state.heap ? D.overlayGet(state.heap, gSpec.cell) : null;
                if (gc && !collectCellSyms(gc, vSeen)) break;
              }
              if (unknownSyms) break;
              noteVariantSet(vSeen, 0, vSeen.size, true);
            } else {
              unknownSyms = true;
              break;
            }
          }
          if (!unknownSyms && validVariants > 0) {
            if (syms.length === 0) {
              const res = allocArrayFromValues(ctx, state, instr, 'osym', [], 0, loc);
              return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
            }
            if (!distinctNonEmpty && minSymCount === maxSymCount && minSymCount === syms.length) {
              const res = allocArrayFromValues(ctx, state, instr, 'osym', syms, syms.length, loc);
              return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
            }
            const outElems = distinctNonEmpty
              ? new Array(maxSymCount).fill(D.joinMany(syms, ctx.typeDB))
              : syms;
            const ma = new Set();
            for (let si = minSymCount; si < outElems.length; si++) ma.add(String(si));
            const res = allocArrayFromValues(ctx, state, instr, 'osym', outElems, null, loc, {
              lengthVal: D.interval(minSymCount, maxSymCount, loc, undefined, true),
              maybeAbsentFields: ma,
              denseBounded: true,
            });
            return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
          }
          const res = allocArrayFromValues(ctx, state, instr, 'osym', [], null, loc, {
            anyElem: D.opaque([], 'Symbol', loc),
          });
          return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
        }
        case 'groupBy': return (async () => {
          const itemsArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const cb = effectiveArgs.length >= 2 ? effectiveArgs[1] : D.concrete(undefined, undefined, loc);
          const isDefNonIterableGb = (v) => {
            if (!v || v.kind === D.V.BOTTOM) return true;
            if (v.kind === D.V.CONCRETE) return typeof v.value !== 'string';
            if (v.kind === D.V.INTERVAL || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return true;
            if (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol')) return true;
            return false;
          };
          const itemVars = itemsArg ? D.disjunctVariants(itemsArg) : [];
          if (itemVars.length === 0 || itemVars.every(isDefNonIterableGb)) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const cbVars = cb ? D.disjunctVariants(cb) : [];
          const cbCanBeCallable = cbVars.some(v => v && (isCallableValue(ctx, v) ||
            (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown' || v.typeName === 'Function')) ||
            (v.kind === D.V.OBJECT && v.objId && (() => { const c = D.overlayGet(state.heap, v.objId); return !!(c && c.kind === 'Proxy'); })())));
          if (!cbCanBeCallable) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const objId = siteObjId(ctx, state, instr, 'ogb');
          const fields = Object.create(null);
          let meta = null;
          const groupBuckets = new Map();
          const addBucket = (kStr, elem) => {
            let arr = groupBuckets.get(kStr);
            if (!arr) { arr = []; groupBuckets.set(kStr, arr); }
            arr.push(elem);
          };
          let dynamicElems = null;
          let iterExact = true;
          const processOne = async (elem, idxVal) => {
            if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
              const r = await invokeCalleeValue(ctx, state, instr, cb, D.concrete(undefined, undefined, loc), [elem, idxVal], loc);
              state = r.state;
              const kc = extractStringCandidates(r.value);
              if (kc.length === 1) addBucket(kc[0], elem);
              else dynamicElems = dynamicElems ? D.join(dynamicElems, elem) : elem;
            } else {
              dynamicElems = dynamicElems ? D.join(dynamicElems, elem) : elem;
            }
          };
          if (itemsArg && itemsArg.kind === D.V.CONCRETE && typeof itemsArg.value === 'string') {
            const chars = Array.from(itemsArg.value);
            for (let i = 0; i < chars.length; i++) {
              let ch = D.withFormula(D.concrete(chars[i], 'string', loc, itemsArg.labels), SMT.mkConst(chars[i]));
              if (itemsArg.assumptionIds && itemsArg.assumptionIds.length > 0) ch = D.withAssumptionIds(ch, itemsArg.assumptionIds);
              await processOne(ch, D.concrete(i, 'number', loc));
            }
          } else if (itemsArg && itemsArg.kind === D.V.OBJECT && itemsArg.objId) {
            const ic = D.overlayGet(state.heap, itemsArg.objId);
            if (ic && isArrayCell(itemsArg, ic)) {
              const info = inspectArrayCell(ic);
              if (info.exactLen !== null) {
                for (let i = 0; i < info.exactLen; i++) {
                  const elem = hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc);
                  await processOne(elem, D.concrete(i, 'number', loc));
                }
              } else {
                iterExact = false;
                if (info.joinedElems) {
                  await processOne(info.joinedElems, D.interval(0, Infinity, loc, undefined, true));
                }
              }
            } else if (ic) {
              let iterItems = null;
              let subExact = false;
              if (isSetCell(itemsArg, ic) || isGeneratorCell(itemsArg, ic)) {
                const se = collectSetElements(ic);
                iterItems = se.items;
                subExact = se.exact;
              } else if (isMapCell(itemsArg, ic)) {
                const me = collectMapEntries(ic, loc);
                subExact = !me.hasDynamic;
                iterItems = [];
                for (let i = 0; i < me.entries.length; i++) {
                  const pair = allocArrayFromValues(ctx, state, instr, 'ogbm' + i, [me.entries[i].key, me.entries[i].val], 2, loc);
                  state = pair.state;
                  iterItems.push(pair.ref);
                }
              } else {
                const customIt = await materializeCustomIterable(ctx, state, instr, itemsArg, false, loc);
                if (customIt) {
                  state = customIt.state;
                  iterItems = customIt.items;
                  subExact = customIt.exact;
                }
              }
              if (!subExact) iterExact = false;
              if (iterItems) {
                for (let i = 0; i < iterItems.length; i++) {
                  const elem = iterItems[i];
                  const idxVal = subExact ? D.concrete(i, 'number', loc) : D.interval(0, Infinity, loc, undefined, true);
                  await processOne(elem, idxVal);
                }
              }
            }
          } else if (itemsArg && (itemsArg.kind === D.V.OPAQUE || itemsArg.kind === D.V.TOP || itemsArg.kind === D.V.DISJUNCT)) {
            iterExact = false;
            const elem = (itemsArg.formula && itemsArg.formula.symName && itemsArg.labels && itemsArg.labels.size > 0)
              ? propLookupForVariant(ctx, state, itemsArg, { propName: '0' }, loc)
              : D.opaque(itemsArg.assumptionIds || [], null, loc, itemsArg.labels);
            await processOne(elem, D.interval(0, Infinity, loc, undefined, true));
          }
          let bIdx = 0;
          const bucketExact = iterExact && !dynamicElems;
          for (const [kStr, elems] of groupBuckets.entries()) {
            const finalElems = dynamicElems ? elems.concat([dynamicElems]) : elems;
            const arr = allocArrayFromValues(ctx, state, instr, 'ogba' + (bIdx++), finalElems, bucketExact ? finalElems.length : null, loc);
            state = arr.state;
            fields[kStr] = arr.ref;
          }
          if (dynamicElems) {
            const dArr = allocArrayFromValues(ctx, state, instr, 'ogbd', [dynamicElems], null, loc);
            state = dArr.state;
            meta = Object.create(null);
            meta.any = dArr.ref;
          }
          const cellObj = {
            kind: 'Object', fields: Object.freeze(fields), typeName: null, origin: loc,
            proto: null, nullProto: true,
          };
          if (meta) cellObj.meta = Object.freeze(meta);
          state = writeHeapCell(state, objId, Object.freeze(cellObj));
          const reached = collectReachableHeapTaint(state, itemsArg ? [itemsArg] : []);
          let ref = D.objectRef(objId, null, loc);
          if (reached.labels.size > 0) ref = D.withLabels(ref, reached.labels);
          if (reached.chainIds.length > 0) ref = D.withAssumptionIds(ref, reached.chainIds);
          return { state, value: ref };
        })();
      default:
        return null;
    }
  }

  return { handle };
}

module.exports = { createObjectKeysEntries };
