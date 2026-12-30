// transfer/builtins/object-proto.js — Object.hasOwn, getPrototypeOf, setPrototypeOf, create, freeze/seal/preventExtensions, is*, is, getOwnPropertyDescriptor(s), defineProperty(ies)
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const { DEFAULT_ITERATOR_METHOD, builtinCtorDefaultParent, classProtoParentId, dbType, getFunctionById, materializeProtoTargetCell } = require('../primitives.js');
const {
  BUILTIN_SPECIES_CTORS,
  BUILTIN_TO_STRING_TAG,
  GLOBAL_NON_WRITABLE_CONSTANTS,
  GLOBAL_TO_STRING_TAG,
  GLOBAL_TYPED_ARRAY_BPE,
  builtinIteratorSpec,
  cellSpecialCwForProp,
  cwKeyCouldMatchProp,
} = require('../props/helpers.js');
const { refineClosureCellIfRead } = require('../../worklist/refine.js');
const { profilerRecordPrecisionEvent } = require('../../pipeline/context.js');
function createObjectProtoMeta(deps, descHelpers) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, collectReachableHeapTaint,
    extractStringCandidates, evalObjectHasKey, replaceHeapCell, writeHeapCell,
    enumerableOwnEntries, invokeCalleeValue, siteObjId, resolveProxyChain,
    markMayThrow, isArrayCell, inspectArrayCell, coerceObjectToPrimitive,
    builtinInstanceTypeOfCtor, builtinProtoId,
  } = deps;
  const {
    isConcreteRegex, closureBuiltinProtoId, builtinProtoParent, isDefNullish,
    isDefPrimitive, isDefInvalidProto, classifyNullishThrow, classifyNonObjectThrow,
    classifyInvalidProtoThrow, checkCellIntegrity, definePropertyOnTarget, defineDynamicPropOnTargets,
    buildDescriptorObj,
  } = descHelpers;

  function handle(ctx, state, instr, effectiveArgs, loc, weak, m) {
    switch (m) {
        case 'hasOwn': {
          const objArg = unwrapPromiseValue(effectiveArgs[0]);
          const keyArg0 = unwrapPromiseValue(effectiveArgs[1]);
          const needsCoerce = !!(coerceObjectToPrimitive && keyArg0 &&
            D.disjunctVariants(keyArg0).some(kv => kv && kv.kind === D.V.OBJECT));
          const isProxyObj = !!(objArg && objArg.kind === D.V.OBJECT && objArg.objId &&
            (() => { const pc = D.overlayGetRaw(state.heap, objArg.objId); return !!(pc && pc.kind === 'Proxy'); })());
          if (!needsCoerce && !isProxyObj) {
            const resVal = evalObjectHasKey(state, objArg, keyArg0, false, loc, ctx.typeDB, ctx);
            return { state, value: resVal || D.opaque([], 'Boolean', loc) };
          }
          return (async () => {
            let keyArg = keyArg0;
            if (needsCoerce) {
              const kr = await coerceObjectToPrimitive(ctx, state, instr, keyArg, 'string', loc);
              state = kr.state;
              if (kr.threw) {
                return { state, value: D.bottom(), threw: true, thrownValue: kr.thrownValue };
              }
              keyArg = kr.value;
            }
            if (isProxyObj) {
              const chain = resolveProxyChain(state, objArg, 'getOwnPropertyDescriptor');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) state = markMayThrow(state);
              let trapKey = keyArg || D.concrete(undefined, undefined, loc);
              if (trapKey.kind === D.V.CONCRETE && typeof trapKey.value !== 'string') {
                let sk = D.concrete(String(trapKey.value), 'string', loc, trapKey.labels);
                if (trapKey.assumptionIds && trapKey.assumptionIds.length > 0) {
                  sk = D.withAssumptionIds(sk, trapKey.assumptionIds);
                }
                trapKey = sk;
              }
              let acc = null;
              for (const tr of chain.traps) {
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
                state = r.state;
                for (const dv of D.disjunctVariants(r.value)) {
                  if (!dv || dv.kind === D.V.BOTTOM) continue;
                  const b = (dv.kind === D.V.CONCRETE && dv.value === undefined)
                    ? D.concrete(false, 'boolean', loc)
                    : (dv.kind === D.V.OBJECT ? D.concrete(true, 'boolean', loc) : D.opaque([], 'Boolean', loc));
                  acc = acc ? D.join(acc, b) : b;
                }
              }
              for (const pt of chain.targets) {
                const tv2 = evalObjectHasKey(state, pt, keyArg, false, loc, ctx.typeDB, ctx) || D.opaque([], 'Boolean', loc);
                acc = acc ? D.join(acc, tv2) : tv2;
              }
              return { state, value: acc || D.opaque([], 'Boolean', loc) };
            }
            const resVal = evalObjectHasKey(state, objArg, keyArg, false, loc, ctx.typeDB, ctx);
            return { state, value: resVal || D.opaque([], 'Boolean', loc) };
          })();
        }
        case 'getPrototypeOf': {
          let arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') {
            anyMayThrow = true;
            state = markMayThrow(state);
          }
          if (arg && arg.kind === D.V.OBJECT && arg.objId) {
            const pc = D.overlayGetStruct(state.heap, arg.objId);
            if (pc && pc.kind === 'Proxy') {
              const chain = resolveProxyChain(state, arg, 'getPrototypeOf');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              if (chain.traps.length > 0 && chain.targets.length === 0) {
                return (async () => {
                  let trapVal = null;
                  let anyTrapBottom = false;
                  for (const tr of chain.traps) {
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                    state = r.state;
                    if (!r.value || r.value.kind === D.V.BOTTOM) { anyTrapBottom = true; continue; }
                    trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
                  }
                  return {
                    state,
                    value: trapVal || (anyTrapBottom ? D.bottom() : D.opaque([], 'Object', loc)),
                    mayThrow: anyMayThrow,
                  };
                })();
              }
              if (chain.targets.length > 0) {
                arg = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
              }
            }
          }
          const getProtoSingle = (v) => {
            if (v && v.kind === D.V.CONCRETE) {
              if (v.value === null || v.value === undefined) return D.bottom();
              if (isConcreteRegex(v)) return D.objectRef('builtin:RegExp.prototype', 'RegExp', loc);
              if (typeof v.value === 'string') return D.objectRef('builtin:String.prototype', 'String', loc);
              if (typeof v.value === 'number') return D.objectRef('builtin:Number.prototype', 'Number', loc);
              if (typeof v.value === 'boolean') return D.objectRef('builtin:Boolean.prototype', 'Boolean', loc);
              if (typeof v.value === 'bigint') return D.objectRef('builtin:BigInt.prototype', 'BigInt', loc);
            }
            if (v && (v.kind === D.V.CLOSURE || v.boundCall)) {
              if (v.fnCell) {
                const fc = D.overlayGetStruct(state.heap, v.fnCell);
                if (fc) {
                  const protos = D.cellProtos(fc);
                  const po = D.cellMeta(fc, 'protoOpaque');
                  if (protos.length > 0 || fc.protoUnknown || fc.nullProto) {
                    let pAcc = null;
                    for (let pi = 0; pi < protos.length; pi++) {
                      const pVal = protos[pi] === null
                        ? D.concrete(null, 'null', loc)
                        : D.objectRef(protos[pi], protos[pi] === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
                      pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
                    }
                    if (fc.protoUnknown) {
                      const unkP = (po && po.kind !== D.V.BOTTOM)
                        ? po
                        : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
                      pAcc = pAcc ? D.join(pAcc, unkP, ctx.typeDB) : unkP;
                    }
                    if (pAcc) return pAcc;
                  }
                }
              }
              const pId = v.kind === D.V.CLOSURE ? closureBuiltinProtoId(ctx, v) : 'builtin:Function.prototype';
              return D.objectRef(pId, pId === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
            }
            if (v && v.kind === D.V.BOUND_METHOD) {
              return D.objectRef('builtin:Function.prototype', 'Function', loc);
            }
            if (v && v.kind === D.V.ONE_OF) {
              if (v.typeName === 'string') return D.objectRef('builtin:String.prototype', 'String', loc);
              if (v.typeName === 'number') return D.objectRef('builtin:Number.prototype', 'Number', loc);
              if (v.typeName === 'boolean') return D.objectRef('builtin:Boolean.prototype', 'Boolean', loc);
              if (Array.isArray(v.values) && v.values.length > 0) {
                let pAcc = null;
                let allHandled = true;
                for (let oi = 0; oi < v.values.length; oi++) {
                  const xv = v.values[oi];
                  if (xv === null || xv === undefined) {
                    anyMayThrow = true;
                    state = markMayThrow(state);
                    continue;
                  }
                  let pr = null;
                  if (typeof xv === 'string') pr = D.objectRef('builtin:String.prototype', 'String', loc);
                  else if (typeof xv === 'number') pr = D.objectRef('builtin:Number.prototype', 'Number', loc);
                  else if (typeof xv === 'boolean') pr = D.objectRef('builtin:Boolean.prototype', 'Boolean', loc);
                  else if (typeof xv === 'bigint') pr = D.objectRef('builtin:BigInt.prototype', 'BigInt', loc);
                  else if (typeof xv === 'symbol') pr = D.objectRef('builtin:Symbol.prototype', 'Symbol', loc);
                  else { allHandled = false; break; }
                  pAcc = pAcc ? D.join(pAcc, pr, ctx.typeDB) : pr;
                }
                if (allHandled) return pAcc || D.bottom();
              }
            }
            if (v && v.kind === D.V.INTERVAL) return D.objectRef('builtin:Number.prototype', 'Number', loc);
            if (v && v.kind === D.V.STR_PATTERN) return D.objectRef('builtin:String.prototype', 'String', loc);
            if (v && v.kind === D.V.OPAQUE) {
              if (v.typeNames && v.typeNames.size > 1) {
                let tnAcc = null;
                for (const tn of v.typeNames) {
                  const copy = Object.assign({}, v);
                  copy.typeName = tn;
                  delete copy.typeNames;
                  const subP = getProtoSingle(Object.freeze(copy));
                  tnAcc = tnAcc ? D.join(tnAcc, subP, ctx.typeDB) : subP;
                }
                return tnAcc || D.bottom();
              }
              if (v.typeName === 'String') return D.objectRef('builtin:String.prototype', 'String', loc);
              if (v.typeName === 'Number') return D.objectRef('builtin:Number.prototype', 'Number', loc);
              if (v.typeName === 'Boolean') return D.objectRef('builtin:Boolean.prototype', 'Boolean', loc);
              if (v.typeName === 'BigInt') return D.objectRef('builtin:BigInt.prototype', 'BigInt', loc);
              if (v.typeName === 'Symbol') return D.objectRef('builtin:Symbol.prototype', 'Symbol', loc);
              if (v.typeName) {
                const tdG = dbType(ctx ? ctx.typeDB : null, v.typeName);
                const gCellKey = (tdG && typeof tdG.builtinName === 'string') ? ('dom:global:' + tdG.builtinName) : null;
                const gc = gCellKey && state && state.heap ? D.overlayGetStruct(state.heap, gCellKey) : null;
                if (gc) {
                  const gProtos = D.cellProtos(gc);
                  const gPo = D.cellMeta(gc, 'protoOpaque');
                  if (gProtos.length > 0 || gc.protoUnknown) {
                    let gAcc = null;
                    for (let gi = 0; gi < gProtos.length; gi++) {
                      const pv = gProtos[gi] === null
                        ? D.concrete(null, 'null', loc)
                        : D.objectRef(gProtos[gi], gProtos[gi] === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
                      gAcc = gAcc ? D.join(gAcc, pv, ctx.typeDB) : pv;
                    }
                    if (gc.protoUnknown) {
                      const unkP = (gPo && gPo.kind !== D.V.BOTTOM)
                        ? gPo
                        : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
                      gAcc = gAcc ? D.join(gAcc, unkP, ctx.typeDB) : unkP;
                    }
                    return gAcc;
                  }
                }
                const ctorParent = builtinCtorDefaultParent(ctx ? ctx.typeDB : null, v.typeName);
                if (ctorParent) {
                  return ctorParent.kind === 'opaque'
                    ? D.opaque([], ctorParent.typeName, loc)
                    : D.objectRef(ctorParent.objId, ctorParent.typeName, loc);
                }
              }
              const mayBeArrProto = !v.notArray && (!v.typeName || v.typeName === 'Array' || v.typeName === 'Object');
              if ((v.jsonDecoded || v.jsonOrProto) && !(ctx && ctx.opaque.metaMutated) &&
                  !(mayBeArrProto && ctx && ctx.opaque.arrayNonIdxMutated)) {
                if (v.typeName === 'Function') {
                  return D.objectRef('builtin:Function.prototype', 'Function', loc);
                }
                if (v.typeName === 'Array') {
                  const arrP = D.objectRef('builtin:Array.prototype', 'Array', loc);
                  return v.jsonDecoded ? arrP : D.disjunct([arrP, D.objectRef('builtin:Object.prototype', 'Object', loc)], loc);
                }
                if (v.typeName === 'Object') {
                  const objP = D.objectRef('builtin:Object.prototype', 'Object', loc);
                  const ps = [objP];
                  if (!v.notArray) ps.push(D.objectRef('builtin:Array.prototype', 'Array', loc));
                  if (v.jsonOrProto) ps.push(D.concrete(null, 'null', loc));
                  return ps.length === 1 ? ps[0] : D.disjunct(ps, loc);
                }
                if (!v.typeName) {
                  if (!v.notNull) { anyMayThrow = true; state = markMayThrow(state); }
                  const ps = [
                    D.objectRef('builtin:Object.prototype', 'Object', loc),
                    D.objectRef('builtin:String.prototype', 'String', loc),
                    D.objectRef('builtin:Number.prototype', 'Number', loc),
                    D.objectRef('builtin:Boolean.prototype', 'Boolean', loc),
                  ];
                  if (!v.notArray) ps.push(D.objectRef('builtin:Array.prototype', 'Array', loc));
                  if (v.jsonOrProto) {
                    ps.push(D.objectRef('builtin:Function.prototype', 'Function', loc));
                    ps.push(D.concrete(null, 'null', loc));
                  }
                  return D.disjunct(ps, loc);
                }
              } else if ((v.jsonDecoded || v.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
                if (!v.typeName && !v.notNull) { anyMayThrow = true; state = markMayThrow(state); }
                const jpObj = Object.freeze(Object.assign({}, D.opaque([], 'Object', loc), { jsonOrProto: true }));
                return D.disjunct([jpObj, D.concrete(null, 'null', loc)], loc);
              }
            }
            if (v && v.kind === D.V.OBJECT && v.objId) {
              if (v.objId === 'builtin:Object.prototype') {
                return D.concrete(null, 'null', loc);
              }
              const c = D.overlayGetStruct(state.heap, v.objId);
              if (c) {
                const protos = D.cellProtos(c);
                const po = D.cellMeta(c, 'protoOpaque');
                if (protos.length > 0 || c.protoUnknown) {
                  let pAcc = null;
                  for (let pi = 0; pi < protos.length; pi++) {
                    const pVal = protos[pi] === null
                      ? D.concrete(null, 'null', loc)
                      : D.objectRef(protos[pi], 'Object', loc);
                    pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
                  }
                  if (c.protoUnknown) {
                    const unkP = (po && po.kind !== D.V.BOTTOM)
                      ? po
                      : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
                    pAcc = pAcc ? D.join(pAcc, unkP, ctx.typeDB) : unkP;
                  }
                  return pAcc;
                }
              }
              const bParent = builtinProtoParent(ctx, v.objId);
              if (bParent !== undefined) {
                return bParent === null
                  ? D.concrete(null, 'null', loc)
                  : D.objectRef(bParent, bParent === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
              }
              const classParentProto = classProtoParentId(state, v.objId);
              if (classParentProto !== undefined) {
                return classParentProto === null
                  ? D.concrete(null, 'null', loc)
                  : D.objectRef(classParentProto, 'Object', loc);
              }
              if (c && (c.kind === 'Array' || v.typeName === 'Array')) {
                return D.objectRef('builtin:Array.prototype', 'Array', loc);
              }
              if (c && c.kind === 'TypedArray') {
                const tn = c.typeName || v.typeName || 'Uint8Array';
                return D.objectRef('builtin:' + tn + '.prototype', tn, loc);
              }
              if (c && c.kind === 'Iterator') {
                const tn = c.typeName || v.typeName || 'Iterator';
                return D.objectRef('builtin:' + tn + '.prototype', tn, loc);
              }
              if (c && c.kind === 'Generator') {
                const gt = c.typeName === 'AsyncGenerator' ? 'AsyncGenerator' : 'Generator';
                return D.objectRef('builtin:' + gt + '.prototype', gt, loc);
              }
              if (v.typeName === 'GeneratorProto' || (c && c.typeName === 'GeneratorProto')) {
                return D.objectRef('builtin:Generator.prototype', 'Generator', loc);
              }
              if (v.typeName === 'AsyncGeneratorProto' || (c && c.typeName === 'AsyncGeneratorProto')) {
                return D.objectRef('builtin:AsyncGenerator.prototype', 'AsyncGenerator', loc);
              }
              if (c && (c.kind === 'Map' || c.kind === 'Set' || c.kind === 'WeakMap' || c.kind === 'WeakSet' ||
                  c.kind === 'Date' || c.kind === 'RegExp' || c.kind === 'ArrayBuffer' ||
                  c.kind === 'SharedArrayBuffer' || c.kind === 'DataView' || c.kind === 'Promise')) {
                return D.objectRef('builtin:' + c.kind + '.prototype', c.kind, loc);
              }
              if (c && (c.kind === 'Object' || c.kind === 'object')) {
                if (c.typeName && c.typeName !== 'Object' && c.typeName !== 'object' &&
                    dbType(ctx ? ctx.typeDB : null, c.typeName)) {
                  return D.objectRef('builtin:' + c.typeName + '.prototype', c.typeName, loc);
                }
                return D.objectRef('builtin:Object.prototype', 'Object', loc);
              }
            }
            return D.opaque([], 'Object', loc);
          };
          const vars = D.disjunctVariants(arg);
          let acc = null;
          const rawGroups = vars.length >= 2 ? new Map() : null;
          const protoBucketKey = (p) => {
            if (!p) return 'other';
            if (p.kind === D.V.CONCRETE && p.value === null) return 'null';
            if (p.kind === D.V.OBJECT && p.objId) return 'obj:' + p.objId;
            return 'other';
          };
          let anyProxyTrapBottom = false;
          const recordProtoVar = (vi, p) => {
            if (p && p.kind === D.V.BOTTOM) {
              anyMayThrow = true;
              state = markMayThrow(state);
              return;
            }
            acc = acc ? D.join(acc, p, ctx.typeDB) : p;
            if (rawGroups) {
              const bk = protoBucketKey(p);
              let g = rawGroups.get(bk);
              if (!g) { g = { argVars: [], protoVal: null }; rawGroups.set(bk, g); }
              g.argVars.push(vi);
              g.protoVal = g.protoVal ? D.join(g.protoVal, p, ctx.typeDB) : p;
            }
          };
          const finishGetProto = () => {
            if (!acc || acc.kind === D.V.BOTTOM) {
              if (anyProxyTrapBottom && !anyMayThrow) {
                return { state, value: D.bottom() };
              }
              return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (rawGroups && rawGroups.size >= 2 &&
                instr && Array.isArray(instr.args) && instr.args.length === effectiveArgs.length &&
                instr.args.length > 0 && typeof instr.args[0] === 'string' &&
                !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
                D.getReg(state, instr.args[0]) === arg) {
              const argReg = instr.args[0];
              const ordered = [];
              const pushKey = (k) => {
                if (rawGroups.has(k)) {
                  ordered.push({ key: k, g: rawGroups.get(k) });
                  rawGroups.delete(k);
                }
              };
              pushKey('null');
              pushKey('obj:builtin:Object.prototype');
              for (const [k, g] of rawGroups) {
                if (ordered.length < 3) {
                  ordered.push({ key: k, g });
                } else {
                  let tail = ordered.length === 4 ? ordered[3] : null;
                  if (!tail) {
                    tail = { key: 'other', g: { argVars: [], protoVal: null } };
                    ordered.push(tail);
                  }
                  for (let ai = 0; ai < g.argVars.length; ai++) tail.g.argVars.push(g.argVars[ai]);
                  tail.g.protoVal = tail.g.protoVal ? D.join(tail.g.protoVal, g.protoVal, ctx.typeDB) : g.protoVal;
                }
              }
              if (ordered.length >= 2) {
                const baseState = D.freezeState(state);
                const curFn = (ctx && ctx.module && ctx.step.currentFnId)
                  ? getFunctionById(ctx.module, ctx.step.currentFnId)
                  : null;
                const callerDefs = curFn && curFn._defs;
                const splitOutputs = [];
                for (let oi = 0; oi < ordered.length; oi++) {
                  const og = ordered[oi].g;
                  const gArg = og.argVars.length === 1 ? og.argVars[0] : D.joinMany(og.argVars, ctx.typeDB);
                  let gSt = D.refineReg(baseState, argReg, gArg);
                  if (callerDefs) gSt = refineClosureCellIfRead(gSt, callerDefs, argReg, gArg);
                  splitOutputs.push({ state: gSt, value: og.protoVal, mayThrow: anyMayThrow });
                }
                return { state: baseState, value: acc, mayThrow: anyMayThrow, splitOutputs };
              }
            }
            return { state, value: acc, mayThrow: anyMayThrow };
          };
          const stepGetProtoVar = (vi) => {
            let p = null;
            if (vi && vi.kind === D.V.OBJECT && vi.objId) {
              const vpc = D.overlayGetRaw(state.heap, vi.objId);
              if (vpc && vpc.kind === 'Proxy') {
                const chain = resolveProxyChain(state, vi, 'getPrototypeOf');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  anyMayThrow = true;
                  state = markMayThrow(state);
                  return null;
                }
                if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
                if (chain.traps.length > 0) return chain;
                for (const pt of chain.targets) {
                  const tp = getProtoSingle(pt);
                  if (tp && tp.kind !== D.V.BOTTOM) {
                    p = p ? D.join(p, tp, ctx.typeDB) : tp;
                  }
                }
                if (!p) {
                  anyMayThrow = true;
                  state = markMayThrow(state);
                  return null;
                }
              }
            }
            if (p === null) p = getProtoSingle(vi);
            recordProtoVar(vi, p);
            return null;
          };
          for (let i = 0; i < vars.length; i++) {
            const pendingChain = stepGetProtoVar(vars[i]);
            if (pendingChain) {
              return (async () => {
                let chain = pendingChain;
                for (let j = i; j < vars.length; j++) {
                  const vj = vars[j];
                  if (j > i) chain = stepGetProtoVar(vj);
                  if (!chain) continue;
                  let p = null;
                  let thisTrapBottom = false;
                  for (const tr of chain.traps) {
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                    state = vars.length === 1 ? r.state : D.joinStates(state, r.state, ctx.typeDB);
                    if (!r.value || r.value.kind === D.V.BOTTOM) {
                      thisTrapBottom = true;
                    } else {
                      p = p ? D.join(p, r.value, ctx.typeDB) : r.value;
                    }
                  }
                  for (const pt of chain.targets) {
                    const tp = getProtoSingle(pt);
                    if (tp && tp.kind !== D.V.BOTTOM) {
                      p = p ? D.join(p, tp, ctx.typeDB) : tp;
                    }
                  }
                  if (!p) {
                    if (thisTrapBottom) {
                      anyProxyTrapBottom = true;
                    } else {
                      anyMayThrow = true;
                      state = markMayThrow(state);
                    }
                    continue;
                  }
                  recordProtoVar(vj, p);
                }
                return finishGetProto();
              })();
            }
          }
          return finishGetProto();
        }
        case 'setPrototypeOf': {
          const origTarget = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const proto = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const nullishTgt = classifyNullishThrow(origTarget);
          if (nullishTgt === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const badProto = classifyInvalidProtoThrow(proto);
          if (badProto === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = (nullishTgt === 'may' || badProto === 'may');
          if (anyMayThrow) state = markMayThrow(state);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          for (const pv of D.disjunctVariants(proto)) {
            if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
            } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
            } else if (pv && pv.kind !== D.V.BOTTOM && !isDefInvalidProto(pv)) {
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
          const tVars = D.disjunctVariants(origTarget).filter(v => !isDefNullish(v));
          const isMultiTarget = weak || tVars.length > 1;
          const finishSetProto = () => {
            const outTgt = tVars.length === 1 ? tVars[0] : (tVars.length > 1 ? D.disjunct(tVars, loc) : D.opaque([], 'Object', loc));
            return { state, value: outTgt, mayThrow: anyMayThrow };
          };
          const applySetProtoTargets = (chain, subWeak) => {
            for (let ci = 0; ci < chain.targets.length; ci++) {
              const nextTgt = chain.targets[ci];
              if (!nextTgt || nextTgt.kind !== D.V.OBJECT || !nextTgt.objId) continue;
              const ntc = D.overlayGet(state.heap, nextTgt.objId);
              if (!ntc) continue;
              if (ntc.nonExtensible) { anyMayThrow = true; state = markMayThrow(state); continue; }
              const nextCellObj = Object.assign({}, ntc);
              D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
              setProtoOpaqueMeta(nextCellObj);
              if (typeof nextTgt.objId === 'string' && nextTgt.objId.startsWith('builtin:')) {
                ctx.tamper.builtinProtoTouched = true;
                ctx.opaque.metaMutated = true;
              }
              state = replaceHeapCell(state, nextTgt.objId, Object.freeze(nextCellObj), subWeak);
            }
          };
          const stepSetProtoTarget = (target) => {
            if (target && target.kind === D.V.OPAQUE) {
              if (!ctx.opaque.metaMutated && ctx.profiler) {
                profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, target, null, 'Object.setPrototypeOf');
              }
              ctx.opaque.metaMutated = true;
              if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
                profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, target, null, 'Object.setPrototypeOf');
              }
              ctx.opaque.toStringTagMutated = true;
              if (!ctx.opaque.jsonOrProtoMutated && ctx.profiler) {
                profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, target, null, 'Object.setPrototypeOf');
              }
              ctx.opaque.jsonOrProtoMutated = true;
            }
            const isFnTgt = !!(target && (target.kind === D.V.CLOSURE || target.boundCall) && target.fnCell);
            const tgtObjId = (target && target.kind === D.V.OBJECT && target.objId)
              ? target.objId
              : (isFnTgt ? target.fnCell : null);
            if (!tgtObjId) return null;
            if (tgtObjId === 'builtin:Object.prototype') {
              // §10.4.7.1 immutable prototype exotic object: SetImmutablePrototype
              // returns false (→ TypeError) unless the new value is the current null.
              if (!(protoSet.size === 1 && protoSet.has(null) && !protoUnknown)) {
                if (!isMultiTarget && !protoSet.has(null) && !protoUnknown) {
                  return { threwRes: { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) } };
                }
                anyMayThrow = true;
                state = markMayThrow(state);
              }
              return null;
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
              // Lazily-materialised intrinsic / class prototype: §10.1.2
              // OrdinarySetPrototypeOf still mutates its [[Prototype]]; a weak
              // (may) update joins with its spec-default [[Prototype]].
              tc = materializeProtoTargetCell(ctx, state, tgtObjId, loc);
              if (isMultiTarget) state = replaceHeapCell(state, tgtObjId, tc, false);
              if (tgtObjId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
            }
            if (tc && tc.kind === 'Proxy') {
              const chain = resolveProxyChain(state, target, 'setPrototypeOf');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { threwRes: { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) } };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              if (chain.traps.length > 0) return { chain };
              const subWeak = isMultiTarget || chain.targets.length > 1;
              applySetProtoTargets(chain, subWeak);
              return null;
            }
            if (tc && tc.nonExtensible) {
              anyMayThrow = true;
              state = markMayThrow(state);
              return null;
            }
            if (tc) {
              if (typeof tgtObjId === 'string' && tgtObjId.startsWith('builtin:')) {
                ctx.tamper.builtinProtoTouched = true;
                ctx.opaque.metaMutated = true;
              }
              const nextCellObj = Object.assign({}, tc);
              D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
              setProtoOpaqueMeta(nextCellObj);
              state = replaceHeapCell(state, tgtObjId, Object.freeze(nextCellObj), isMultiTarget);
            }
            return null;
          };
          for (let ti = 0; ti < tVars.length; ti++) {
            const stepRes = stepSetProtoTarget(tVars[ti]);
            if (stepRes) {
              if (stepRes.threwRes) return stepRes.threwRes;
              return (async () => {
                let cur = stepRes;
                for (let tj = ti; tj < tVars.length; tj++) {
                  if (tj > ti) cur = stepSetProtoTarget(tVars[tj]);
                  if (!cur) continue;
                  if (cur.threwRes) return cur.threwRes;
                  const chain = cur.chain;
                  for (const tr of chain.traps) {
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, proto], loc);
                    state = r.state;
                    const trBool = D.truthiness(r.value);
                    if (trBool === false && !isMultiTarget && chain.traps.length === 1 && chain.targets.length === 0) {
                      return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                    }
                    if (trBool !== true) { anyMayThrow = true; state = markMayThrow(state); }
                  }
                  const subWeak = isMultiTarget || chain.targets.length > 1 || chain.traps.length > 0;
                  applySetProtoTargets(chain, subWeak);
                }
                return finishSetProto();
              })();
            }
          }
          return finishSetProto();
        }
        case 'create': {
          const proto = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const badProto = classifyInvalidProtoThrow(proto);
          if (badProto === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = badProto === 'may';
          if (anyMayThrow) state = markMayThrow(state);
          const propsArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
          if (propsArg && !(propsArg.kind === D.V.CONCRETE && propsArg.value === undefined)) {
            const propsVars = D.disjunctVariants(propsArg);
            const isNullOnly = (v) => !!(v && v.kind === D.V.CONCRETE && v.value === null);
            if (propsVars.length > 0 && propsVars.every(isNullOnly)) {
              return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (propsVars.some(isNullOnly)) {
              anyMayThrow = true;
              state = markMayThrow(state);
            }
          }
          const objId = siteObjId(ctx, state, instr, 'oc');
          const fields = Object.create(null);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          for (const pv of D.disjunctVariants(proto)) {
            if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
            } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
            } else if (pv && pv.kind !== D.V.BOTTOM && !isDefInvalidProto(pv)) {
              protoUnknown = true;
              if (pv.kind === D.V.TOP) protoUnbounded = true;
              else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
            }
          }
          const cellObj = {
            kind: 'object',
            fields: Object.freeze(fields),
            typeName: 'Object',
            origin: loc,
          };
          D.applyProtoSet(cellObj, protoSet, protoUnknown);
          if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
            cellObj.meta = Object.freeze({ protoOpaque });
          }
          const rlBeforeCreate = state.heap && state.heap._readLog;
          const wasAbsentBeforeCreate = D.overlayGetRaw(state.heap, objId) === undefined;
          const hadObjInLogBeforeCreate = !!(rlBeforeCreate && rlBeforeCreate.has(objId));
          state = writeHeapCell(state, objId, Object.freeze(cellObj));
          const createdRef = D.objectRef(objId, 'Object', loc);
          const finishCreate = () => {
            if (wasAbsentBeforeCreate && !hadObjInLogBeforeCreate) {
              const rlAfter = state.heap && state.heap._readLog;
              if (rlAfter) {
                rlAfter.delete(objId);
                if (rlAfter._full) rlAfter._full.delete(objId);
                if (rlAfter._fields) rlAfter._fields.delete(objId);
              }
            }
            return { state, value: createdRef, mayThrow: anyMayThrow };
          };
          if (propsArg && propsArg.kind === D.V.OBJECT && propsArg.objId) {
            const pc = D.overlayGet(state.heap, propsArg.objId);
            if (pc) {
              return (async () => {
                const ownRes = await enumerableOwnEntries(ctx, state, propsArg, pc, loc, { includeSymbols: true });
                state = ownRes.state;
                if (ownRes.revoked) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                for (let ei = 0; ei < ownRes.entries.length; ei++) {
                  const ent = ownRes.entries[ei];
                  state = await definePropertyOnTarget(ctx, state, instr, createdRef, ent.key, unwrapPromiseValue(ent.value), loc, false, !!ent.isSymbol);
                  if (D.isDefiniteThrow(state)) {
                    return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                  }
                }
                const pcAny = D.cellMeta(pc, 'any');
                const pcCw = D.cellMeta(pc, 'computedWrite');
                let dynDesc = null;
                if (pcAny && pcAny.kind !== D.V.BOTTOM) dynDesc = pcAny;
                if (pcCw && pcCw.kind !== D.V.BOTTOM) dynDesc = dynDesc ? D.join(dynDesc, pcCw, ctx.typeDB) : pcCw;
                if (dynDesc) {
                  const dynInstr = instr ? Object.assign({}, instr, { args: null }) : instr;
                  state = await defineDynamicPropOnTargets(ctx, state, dynInstr, [createdRef], D.opaque([], 'String', loc), dynDesc, loc);
                  if (D.isDefiniteThrow(state)) {
                    return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                  }
                }
                return finishCreate();
              })();
            }
          }
          return finishCreate();
        }
        case 'freeze':
        case 'seal':
        case 'preventExtensions': {
          const target = unwrapPromiseValue(effectiveArgs[0]);
          if (!target || target.kind === D.V.BOTTOM) {
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          const applyIntegrity = (tgtVal, weakUpd) => {
            if (!tgtVal || tgtVal.kind !== D.V.OBJECT || !tgtVal.objId) return;
            const isBuiltinOrProto = typeof tgtVal.objId === 'string' &&
              (tgtVal.objId.startsWith('builtin:') || tgtVal.objId.endsWith(':proto'));
            let c = D.overlayGet(state.heap, tgtVal.objId);
            if (!c) {
              if (!isBuiltinOrProto) return;
              c = Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: null,
                origin: loc,
              });
            }
            const extra = { nonExtensible: true };
            if (m === 'seal' || m === 'freeze') extra.sealed = true;
            if (m === 'freeze') extra.frozen = true;
            state = replaceHeapCell(state, tgtVal.objId, Object.freeze(Object.assign({}, c, extra)), weakUpd);
          };
          const tVars = D.disjunctVariants(target);
          const multiTop = weak || tVars.length > 1;
          let anyMayThrow = false;
          const stepIntegrityTarget = (tgt) => {
            // ECMA-262 §7.3.15 / §10.1.4: freeze/seal/preventExtensions only modify
            // [[Extensible]], [[Writable]], and [[Configurable]] — never [[Prototype]],
            // own property values, accessors, or Symbol properties.
            if (tgt && tgt.kind === D.V.OPAQUE) ctx.opaque.integrityMutated = true;
            if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
              const tc = D.overlayGet(state.heap, tgt.objId);
              if (tc && tc.kind === 'Proxy') {
                const chain = resolveProxyChain(state, tgt, 'preventExtensions');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  return { threwRes: { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) } };
                }
                if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
                if (chain.traps.length > 0) return { chain };
                const multi = multiTop || chain.targets.length > 1;
                for (const pt of chain.targets) applyIntegrity(pt, multi);
              } else {
                applyIntegrity(tgt, multiTop);
              }
            }
            return null;
          };
          for (let ti = 0; ti < tVars.length; ti++) {
            const stepRes = stepIntegrityTarget(tVars[ti]);
            if (stepRes) {
              if (stepRes.threwRes) return stepRes.threwRes;
              return (async () => {
                let cur = stepRes;
                for (let tj = ti; tj < tVars.length; tj++) {
                  if (tj > ti) cur = stepIntegrityTarget(tVars[tj]);
                  if (!cur) continue;
                  if (cur.threwRes) return cur.threwRes;
                  const chain = cur.chain;
                  for (const tr of chain.traps) {
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                    state = r.state;
                    const trBool = D.truthiness(r.value);
                    if (trBool === false && !multiTop && chain.traps.length === 1 && chain.targets.length === 0) {
                      return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                    }
                    if (trBool !== true) { anyMayThrow = true; state = markMayThrow(state); }
                  }
                  const multi = multiTop || chain.traps.length + chain.targets.length > 1;
                  for (const pt of chain.targets) applyIntegrity(pt, multi);
                }
                return { state, value: target, mayThrow: anyMayThrow };
              })();
            }
          }
          return { state, value: target, mayThrow: anyMayThrow };
        }
        case 'isFrozen':
        case 'isSealed':
        case 'isExtensible': {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.opaque([], 'Boolean', loc) };
          const vars = D.disjunctVariants(arg);
          let acc = null;
          const stepCheckVar = (v) => {
            let b = null;
            if (isConcreteRegex(v)) {
              b = m === 'isExtensible';
            } else if (v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) {
              b = m !== 'isExtensible';
            } else if ((v.kind === D.V.CLOSURE || v.boundCall) && v.fnCell) {
              const fc = D.overlayGetStruct(state.heap, v.fnCell);
              if (fc) b = checkCellIntegrity(fc, m);
            } else if (v.kind === D.V.OBJECT && v.objId) {
              const c = D.overlayGetStruct(state.heap, v.objId);
              if (c && c.kind === 'Proxy') {
                const chain = resolveProxyChain(state, v, 'isExtensible');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  return { threwRes: { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) } };
                }
                if (chain.revoked) state = markMayThrow(state);
                if (chain.traps.length > 0) return { chain };
                let pAcc = null;
                for (const pt of chain.targets) {
                  const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGetStruct(state.heap, pt.objId) : null;
                  const tb = ptc ? checkCellIntegrity(ptc, m) : null;
                  const bv = tb !== null
                    ? D.withFormula(D.concrete(tb, 'boolean', loc), SMT.mkConst(tb))
                    : D.opaque([], 'Boolean', loc);
                  pAcc = pAcc ? D.join(pAcc, bv) : bv;
                }
                acc = acc ? D.join(acc, pAcc || D.opaque([], 'Boolean', loc)) : (pAcc || D.opaque([], 'Boolean', loc));
                return null;
              }
              if (c) {
                b = checkCellIntegrity(c, m);
              }
            }
            const bv = b !== null
              ? D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b))
              : D.opaque([], 'Boolean', loc);
            acc = acc ? D.join(acc, bv) : bv;
            return null;
          };
          for (let vi = 0; vi < vars.length; vi++) {
            const stepRes = stepCheckVar(vars[vi]);
            if (stepRes) {
              if (stepRes.threwRes) return stepRes.threwRes;
              return (async () => {
                let cur = stepRes;
                for (let vj = vi; vj < vars.length; vj++) {
                  if (vj > vi) cur = stepCheckVar(vars[vj]);
                  if (!cur) continue;
                  if (cur.threwRes) return cur.threwRes;
                  const chain = cur.chain;
                  let pAcc = null;
                  for (const tr of chain.traps) {
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                    state = r.state;
                    const trv = D.truthiness(r.value);
                    const bv = (m === 'isExtensible' && trv !== null)
                      ? D.withFormula(D.concrete(trv, 'boolean', loc), SMT.mkConst(trv))
                      : D.opaque([], 'Boolean', loc);
                    pAcc = pAcc ? D.join(pAcc, bv) : bv;
                  }
                  for (const pt of chain.targets) {
                    const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGetStruct(state.heap, pt.objId) : null;
                    const tb = ptc ? checkCellIntegrity(ptc, m) : null;
                    const bv = tb !== null
                      ? D.withFormula(D.concrete(tb, 'boolean', loc), SMT.mkConst(tb))
                      : D.opaque([], 'Boolean', loc);
                    pAcc = pAcc ? D.join(pAcc, bv) : bv;
                  }
                  acc = acc ? D.join(acc, pAcc || D.opaque([], 'Boolean', loc)) : (pAcc || D.opaque([], 'Boolean', loc));
                }
                return { state, value: acc || D.opaque([], 'Boolean', loc) };
              })();
            }
          }
          return { state, value: acc || D.opaque([], 'Boolean', loc) };
        }
        case 'is': {
          const a = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const b = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const expandAtoms = (v) => {
            const out = [];
            for (const dv of D.disjunctVariants(v)) {
              if (!dv || dv.kind === D.V.BOTTOM) continue;
              if (dv.kind === D.V.ONE_OF && Array.isArray(dv.values)) {
                for (let i = 0; i < dv.values.length; i++) {
                  out.push(D.concrete(dv.values[i], typeof dv.values[i], loc));
                }
              } else {
                out.push(dv);
              }
            }
            return out;
          };
          const sameValueAtom = (x, y) => {
            if (x.kind === D.V.CONCRETE && y.kind === D.V.CONCRETE) {
              if (x.value !== null && typeof x.value === 'object' && x.value === y.value) {
                return null;
              }
              return Object.is(x.value, y.value);
            }
            if (x.kind === D.V.OBJECT && y.kind === D.V.OBJECT && x.objId && y.objId) {
              if (x.objId !== y.objId) return false;
              if (x.objId.startsWith('builtin:') ||
                  (x.typeName && x.typeName.startsWith('class:') && !x.objId.includes('@'))) {
                return true;
              }
              return null;
            }
            if (x.kind === D.V.CLOSURE && y.kind === D.V.CLOSURE &&
                x.functionId && y.functionId && x.functionId !== y.functionId) {
              return false;
            }
            if (x.kind === D.V.BOUND_METHOD && y.kind === D.V.BOUND_METHOD &&
                x.ownerType && y.ownerType && x.methodName && y.methodName) {
              const canonM = (o, m) => (o === 'Set' && m === 'keys') ? 'values' : m;
              return x.ownerType === y.ownerType &&
                canonM(x.ownerType, x.methodName) === canonM(y.ownerType, y.methodName) &&
                (x.namespaceName || null) === (y.namespaceName || null);
            }
            const xSym = x.kind === D.V.OPAQUE && x.typeName === 'Symbol';
            const ySym = y.kind === D.V.OPAQUE && y.typeName === 'Symbol';
            if (xSym && ySym) {
              if (x.symbolName && y.symbolName && x.symbolName !== 'any' && y.symbolName !== 'any') {
                if (x.symbolName !== y.symbolName) return false;
                if (!x.symIsSummary && !y.symIsSummary) return true;
              }
              return null;
            }
            const checkConcreteVsOther = (c, o) => {
              const cv = c.value;
              if (o.kind === D.V.OBJECT || o.kind === D.V.CLOSURE ||
                  o.kind === D.V.BOUND_METHOD || o.kind === D.V.KEY_LIST) {
                return false;
              }
              if (o.kind === D.V.OPAQUE && o.typeName === 'Symbol') return false;
              if (o.kind === D.V.INTERVAL) {
                if (typeof cv !== 'number') return false;
                if (!Number.isNaN(cv) && (cv < o.lo || cv > o.hi)) return false;
                return null;
              }
              if (o.kind === D.V.STR_PATTERN) {
                if (typeof cv !== 'string') return false;
                if (o.prefix && !cv.startsWith(o.prefix)) return false;
                if (o.suffix && !cv.endsWith(o.suffix)) return false;
                return null;
              }
              if (o.kind === D.V.OPAQUE && o.typeName) {
                const tn = o.typeName;
                if (cv === null || cv === undefined) {
                  if (tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
                      tn === 'BigInt' || tn === 'Function' || tn.startsWith('Global')) {
                    return false;
                  }
                } else if (typeof cv === 'string' && tn !== 'String' && tn !== 'Object') {
                  if (tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Function') return false;
                } else if (typeof cv === 'number' && tn !== 'Number' && tn !== 'Object') {
                  if (tn === 'String' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Function') return false;
                } else if (typeof cv === 'boolean' && tn !== 'Boolean' && tn !== 'Object') {
                  if (tn === 'String' || tn === 'Number' || tn === 'BigInt' || tn === 'Function') return false;
                }
              }
              return null;
            };
            if (x.kind === D.V.CONCRETE) return checkConcreteVsOther(x, y);
            if (y.kind === D.V.CONCRETE) return checkConcreteVsOther(y, x);
            return null;
          };
          const aAtoms = expandAtoms(a);
          const bAtoms = expandAtoms(b);
          if (aAtoms.length > 0 && bAtoms.length > 0) {
            let sawTrue = false;
            let sawFalse = false;
            let undecidable = false;
            for (let ai = 0; ai < aAtoms.length && !undecidable; ai++) {
              for (let bi = 0; bi < bAtoms.length; bi++) {
                const r = sameValueAtom(aAtoms[ai], bAtoms[bi]);
                if (r === null) { undecidable = true; break; }
                if (r) sawTrue = true;
                else sawFalse = true;
                if (sawTrue && sawFalse) { undecidable = true; break; }
              }
            }
            if (!undecidable && (sawTrue !== sawFalse)) {
              return { state, value: D.withFormula(D.concrete(sawTrue, 'boolean', loc), SMT.mkConst(sawTrue)) };
            }
          }
          // When SameValue agrees with `===` (non-zero non-NaN numbers, strings,
          // booleans, null/undefined), attach the SMT equality formula so branch
          // refinement (`if (Object.is(location.hash, "safe"))`) stays precise.
          const isStrictEqSafeConc = (v) => !!(v && v.kind === D.V.CONCRETE &&
            (typeof v.value === 'string' || typeof v.value === 'boolean' ||
             v.value === null || v.value === undefined ||
             (typeof v.value === 'number' && v.value !== 0 && !Number.isNaN(v.value))));
          const fa = a && (a.formula || (isStrictEqSafeConc(a) ? SMT.mkConst(a.value) : null));
          const fb = b && (b.formula || (isStrictEqSafeConc(b) ? SMT.mkConst(b.value) : null));
          if (fa && fb && !fa.incompatible && !fb.incompatible &&
              (isStrictEqSafeConc(a) || isStrictEqSafeConc(b) ||
               (fa.sort === 'String' && fb.sort === 'String'))) {
            const eqF = SMT.mkCmp('===', fa, fb);
            if (eqF && !eqF.incompatible) {
              return { state, value: D.withFormula(D.opaque([], 'Boolean', loc), eqF) };
            }
          }
          return { state, value: D.opaque([], 'Boolean', loc) };
        }
        case 'getOwnPropertyDescriptor': {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') { anyMayThrow = true; state = markMayThrow(state); }
          const keyVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
          const keyCands = isSymKey
            ? [keyVal.symbolName || 'any']
            : extractStringCandidates(keyVal);
          if (arg && arg.kind === D.V.OBJECT && arg.objId && keyCands.length === 1) {
            let c = D.overlayGet(state.heap, arg.objId);
            if (c && c.kind === 'Proxy') {
              const chain = resolveProxyChain(state, arg, 'getOwnPropertyDescriptor');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              if (chain.traps.length > 0 && chain.targets.length === 0) {
                return (async () => {
                  let trapVal = null;
                  for (const tr of chain.traps) {
                    const r = await invokeCalleeValue(
                      ctx, state, instr, tr.trap, tr.handler,
                      [tr.target, keyVal || D.concrete(keyCands[0], 'string', loc)], loc
                    );
                    state = r.state;
                    trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
                  }
                  return { state, value: trapVal || D.opaque([], 'Object', loc), mayThrow: anyMayThrow };
                })();
              }
              const nextTgt = chain.targets[0];
              c = (nextTgt && nextTgt.kind === D.V.OBJECT && nextTgt.objId)
                ? D.overlayGet(state.heap, nextTgt.objId)
                : null;
            }
            if (c) {
              const bd = buildDescriptorObj(ctx, state, instr, c, keyCands[0], 'gopd', loc, isSymKey);
              if (!(bd.value && bd.value.kind === D.V.CONCRETE && bd.value.value === undefined &&
                    typeof arg.objId === 'string' && arg.objId.startsWith('builtin:'))) {
                return anyMayThrow ? { state: bd.state, value: bd.value, mayThrow: true } : bd;
              }
            }
          }
          if (arg && arg.kind === D.V.BOUND_METHOD && !isSymKey && keyCands.length === 1 && keyCands[0] === 'length') {
            let exactBmLen = null;
            if ((arg.methodName === 'next' && typeof arg.ownerType === 'string' && arg.ownerType.endsWith('Iterator')) ||
                (arg.ownerType === 'AsyncIterator' && arg.methodName === '@@asyncIterator') ||
                (arg.ownerType === 'Iterator' && arg.methodName === '@@iterator')) {
              exactBmLen = 0;
            } else if ((arg.ownerType === 'Generator' && arg.methodName === 'next') ||
                (arg.ownerType === 'Symbol' && arg.methodName === '@@toPrimitive') ||
                (arg.ownerType === 'RegExp' && arg.methodName === '@@matchAll')) {
              exactBmLen = 1;
            }
            if (exactBmLen !== null) {
              const dId = siteObjId(ctx, state, instr, 'gopdbml');
              const df = Object.create(null);
              df.value = D.withFormula(D.concrete(exactBmLen, 'number', loc), SMT.mkConst(exactBmLen));
              df.writable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
              df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
              df.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              const dCell = Object.freeze({
                kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
              });
              state = replaceHeapCell(state, dId, dCell, false);
              return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
            }
          }
          // ECMA-262 §20.1.2.8 & §B.2.2.1: own properties written onto materialized
          // `dom:global:<Name>` cells and built-in descriptors on built-in prototypes
          // (`Function.prototype.call`, `Array.prototype.slice`,
          // `Object.prototype.__proto__`, ...) and Global* namespaces.
          if (keyCands.length === 1 && ctx.typeDB && ctx.typeDB.types && arg &&
              ((arg.kind === D.V.OBJECT && typeof arg.objId === 'string' && arg.objId.startsWith('builtin:') && arg.objId.endsWith('.prototype')) ||
               (arg.kind === D.V.OPAQUE && typeof arg.typeName === 'string' && arg.typeName.startsWith('Global')))) {
            const ks = keyCands[0];
            const absKey = isSymKey ? ('\x01sym:' + ks) : ks;
            const isProtoObj = arg.kind === D.V.OBJECT;
            const ptName = isProtoObj ? arg.objId.slice('builtin:'.length, -'.prototype'.length) : null;
            const bName = !isProtoObj ? TDB.builtinNameOf(ctx.typeDB, arg) : null;
            const targetCell = state && state.heap
              ? (isProtoObj ? D.overlayGet(state.heap, arg.objId) : (bName ? D.overlayGet(state.heap, 'dom:global:' + bName) : null))
              : null;
            const hasOwnEntry = !!(targetCell && (isSymKey
              ? ((targetCell.symbols && hasOwn(targetCell.symbols, ks)) ||
                 (targetCell.symbolGetters && hasOwn(targetCell.symbolGetters, ks)) ||
                 (targetCell.symbolSetters && hasOwn(targetCell.symbolSetters, ks)))
              : ((targetCell.fields && hasOwn(targetCell.fields, ks)) ||
                 (targetCell.getters && hasOwn(targetCell.getters, ks)) ||
                 (targetCell.setters && hasOwn(targetCell.setters, ks)))));
            if (!isProtoObj && hasOwnEntry) {
              const bd = buildDescriptorObj(ctx, state, instr, targetCell, ks, 'gopd', loc, isSymKey);
              return anyMayThrow ? { state: bd.state, value: bd.value, mayThrow: true } : bd;
            }
            const targetWildcard = !!(targetCell && (isSymKey
              ? (D.cellMeta(targetCell, 'anySymbol') || D.cellMeta(targetCell, 'opaqueSource'))
              : (D.cellMeta(targetCell, 'any') || D.cellMeta(targetCell, 'widened') ||
                 D.cellMeta(targetCell, 'opaqueSource') ||
                 (D.cellMeta(targetCell, 'computedWrite') && cwKeyCouldMatchProp(D.cellMeta(targetCell, 'computedWriteKey'), ks)))));
            if (!hasOwnEntry && !targetWildcard && targetCell && targetCell.absentOwn && targetCell.absentOwn.has(absKey)) {
              return { state, value: D.concrete(undefined, undefined, loc), mayThrow: anyMayThrow };
            }
            const mayBeDeleted = !!(targetCell && D.cellMeta(targetCell, 'hasDeletedProp'));
            const mkDataDesc = (val, wFlag, eFlag, cFlag, tag) => {
              const dId = siteObjId(ctx, state, instr, tag || 'gopdb');
              const df = Object.create(null);
              df.value = val;
              df.writable = D.withFormula(D.concrete(wFlag, 'boolean', loc), SMT.mkConst(wFlag));
              df.enumerable = D.withFormula(D.concrete(eFlag, 'boolean', loc), SMT.mkConst(eFlag));
              df.configurable = D.withFormula(D.concrete(cFlag, 'boolean', loc), SMT.mkConst(cFlag));
              const dCell = Object.freeze({
                kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
              });
              state = replaceHeapCell(state, dId, dCell, false);
              let outV = D.objectRef(dId, 'Object', loc);
              if (mayBeDeleted) outV = D.join(outV, D.concrete(undefined, undefined, loc), ctx.typeDB);
              return { state, value: outV, mayThrow: anyMayThrow };
            };
            if (!isSymKey) {
              if (arg.kind === D.V.OBJECT && arg.objId === 'builtin:Object.prototype' && ks === '__proto__') {
                if (!mayBeDeleted) {
                  const dId = siteObjId(ctx, state, instr, 'gopdp');
                  const df = Object.create(null);
                  df.get = D.boundMethod('Object', '__getProto__', loc);
                  df.set = D.boundMethod('Object', '__setProto__', loc);
                  df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                  df.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                  const dCell = Object.freeze({
                    kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                  });
                  state = replaceHeapCell(state, dId, dCell, false);
                  return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
                }
              }
              const lookupTypeName = isProtoObj ? ptName : arg.typeName;
              const tDesc = ctx.typeDB.types[lookupTypeName];
              if (arg.kind === D.V.OPAQUE && ks === 'prototype') {
                if (tDesc && tDesc.noPrototype) {
                  if (!targetWildcard) {
                    return { state, value: D.concrete(undefined, undefined, loc), mayThrow: anyMayThrow };
                  }
                } else {
                  const instType = builtinInstanceTypeOfCtor(ctx.typeDB, arg);
                  if (instType) {
                    const dId = siteObjId(ctx, state, instr, 'gopdb');
                    const df = Object.create(null);
                    df.value = D.objectRef(builtinProtoId(instType), instType, loc);
                    df.writable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                    df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                    df.configurable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                    const dCell = Object.freeze({
                      kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                    });
                    state = replaceHeapCell(state, dId, dCell, false);
                    return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
                  }
                }
              }
              if (tDesc && tDesc.methods && hasOwn(tDesc.methods, ks)) {
                const bmVal = D.boundMethod(lookupTypeName, ks, loc, arg.labels, arg.assumptionIds, isProtoObj ? null : bName);
                return mkDataDesc(bmVal, true, false, true, 'gopdb');
              }
              if (!isProtoObj && ks === 'BYTES_PER_ELEMENT' && hasOwn(GLOBAL_TYPED_ARRAY_BPE, arg.typeName)) {
                const dId = siteObjId(ctx, state, instr, 'gopdb');
                const df = Object.create(null);
                df.value = D.concrete(GLOBAL_TYPED_ARRAY_BPE[arg.typeName], 'number', loc);
                df.writable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                df.configurable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                const dCell = Object.freeze({
                  kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                });
                state = replaceHeapCell(state, dId, dCell, false);
                return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
              }
              if (!isProtoObj && tDesc && tDesc.props && hasOwn(tDesc.props, ks)) {
                const nonWConsts = GLOBAL_NON_WRITABLE_CONSTANTS[arg.typeName];
                if (nonWConsts && nonWConsts.has(ks)) {
                  const cVal = (arg.typeName === 'GlobalSymbolCtor')
                    ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: ks }))
                    : (arg.typeName === 'GlobalMath' && typeof Math[ks] === 'number')
                      ? D.concrete(Math[ks], 'number', loc)
                      : ((arg.typeName === 'GlobalNumber' && typeof Number[ks] === 'number')
                        ? D.concrete(Number[ks], 'number', loc)
                        : D.opaque([], 'Number', loc));
                  const dId = siteObjId(ctx, state, instr, 'gopdb');
                  const df = Object.create(null);
                  df.value = cVal;
                  df.writable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                  df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                  df.configurable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                  const dCell = Object.freeze({
                    kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                  });
                  state = replaceHeapCell(state, dId, dCell, false);
                  return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
                }
              }
            } else if (ks !== 'any') {
              if (isProtoObj) {
                if (ks === 'toStringTag' && hasOwn(BUILTIN_TO_STRING_TAG, ptName)) {
                  return mkDataDesc(D.concrete(BUILTIN_TO_STRING_TAG[ptName], 'string', loc), false, false, true, 'gopdst');
                }
                if (ks === 'iterator') {
                  const itSpec = builtinIteratorSpec(ptName, DEFAULT_ITERATOR_METHOD, true);
                  if (itSpec) {
                    return mkDataDesc(D.boundMethod(itSpec.ownerType, itSpec.methodName, loc), true, false, true, 'gopdsi');
                  }
                }
                if (ks === 'toPrimitive' && ptName === 'Symbol') {
                  return mkDataDesc(D.boundMethod('Symbol', '@@toPrimitive', loc), false, false, true, 'gopdtp');
                }
                if (ks === 'asyncIterator' && ptName === 'AsyncIterator') {
                  return mkDataDesc(D.boundMethod('AsyncIterator', '@@asyncIterator', loc), true, false, true, 'gopdai');
                }
                if (ks === 'matchAll' && ptName === 'RegExp') {
                  return mkDataDesc(D.boundMethod('RegExp', '@@matchAll', loc), true, false, true, 'gopdma');
                }
              } else {
                if (ks === 'toStringTag' && hasOwn(GLOBAL_TO_STRING_TAG, arg.typeName)) {
                  return mkDataDesc(D.concrete(GLOBAL_TO_STRING_TAG[arg.typeName], 'string', loc), false, false, true, 'gopdst');
                }
                if (ks === 'species' && BUILTIN_SPECIES_CTORS.has(arg.typeName)) {
                  const dId = siteObjId(ctx, state, instr, 'gopdsp');
                  const df = Object.create(null);
                  df.get = D.opaque([], 'Function', loc);
                  df.set = D.concrete(undefined, undefined, loc);
                  df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                  df.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                  const dCell = Object.freeze({
                    kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                  });
                  state = replaceHeapCell(state, dId, dCell, false);
                  let outV = D.objectRef(dId, 'Object', loc);
                  if (mayBeDeleted) outV = D.join(outV, D.concrete(undefined, undefined, loc), ctx.typeDB);
                  return { state, value: outV, mayThrow: anyMayThrow };
                }
              }
            }
          }
          // ECMA-262 §20.1.2.8: dynamic key or multi-variant receiver.
          // Construct a sound descriptor carrying receiver values, accessors,
          // taint labels, and `jsonDecoded` provenance instead of returning an
          // untainted `Opaque('Object')`.
          const rawDynVars = D.disjunctVariants(arg);
          const dynVars = [];
          for (let ri = 0; ri < rawDynVars.length; ri++) {
            const rv = rawDynVars[ri];
            if (rv && rv.kind === D.V.OPAQUE && rv.typeNames && rv.typeNames.size > 1) {
              for (const tn of rv.typeNames) {
                const copy = Object.assign({}, rv);
                copy.typeName = tn;
                delete copy.typeNames;
                dynVars.push(Object.freeze(copy));
              }
            } else {
              dynVars.push(rv);
            }
          }
          let descValJoin = null;
          let descGetJoin = null;
          let descSetJoin = null;
          let anyHasGet = false;
          let anyHasSet = false;
          let allJsonData = dynVars.length > 0;
          let anyUnresolved = false;
          let mayBeUndefined = false;
          let protoAccessorRef = null;
          let descLabels = D.EMPTY_LABELS;
          const descChain = [];
          const addChain = (ids) => {
            if (!ids) return;
            for (let ci = 0; ci < ids.length; ci++) {
              if (descChain.indexOf(ids[ci]) < 0) descChain.push(ids[ci]);
            }
          };
          const keyCanMatchName = (targetName, excludeFact) => !isSymKey && (!keyVal || !(
            keyVal.kind === D.V.INTERVAL ||
            (keyVal.kind === D.V.CONCRETE && String(keyVal.value) !== targetName) ||
            (keyVal.kind === D.V.ONE_OF && Array.isArray(keyVal.values) &&
              !keyVal.values.some(v => String(v) === targetName)) ||
            (keyVal.sanitizedFor && (keyVal.sanitizedFor.has(excludeFact) || keyVal.sanitizedFor.has('num')))
          ));
          const keyCanMatchProto = keyCanMatchName('__proto__', '!__proto__');
          const keyCanMatchCtor = keyCanMatchName('constructor', '!constructor');
          const keyIsNumericOnly = !isSymKey && !!(keyVal && (
            keyVal.kind === D.V.INTERVAL ||
            (keyVal.sanitizedFor && keyVal.sanitizedFor.has('num'))
          ));
          const ensureProtoAccessorRef = () => {
            if (!protoAccessorRef) {
              const pId = siteObjId(ctx, state, instr, 'gopdp');
              const pf = Object.create(null);
              pf.get = D.boundMethod('Object', '__getProto__', loc);
              pf.set = D.boundMethod('Object', '__setProto__', loc);
              pf.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
              pf.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              const pCell = Object.freeze({
                kind: 'Object', fields: Object.freeze(pf), typeName: 'Object', origin: loc,
              });
              state = replaceHeapCell(state, pId, pCell, false);
              protoAccessorRef = D.objectRef(pId, 'Object', loc);
            }
          };
          const STD_PROTO_CTOR_MAP = {
            'builtin:Object.prototype': 'GlobalObjectCtor',
            'builtin:Array.prototype': 'GlobalArrayCtor',
            'builtin:Function.prototype': 'GlobalFunctionCtor',
            'builtin:String.prototype': 'GlobalStringCtor',
            'builtin:Number.prototype': 'GlobalNumber',
            'builtin:Boolean.prototype': 'GlobalBoolean',
          };
          const STD_GLOBAL_CTOR_PROTO_MAP = {
            GlobalObjectCtor: { name: 'Object', protoId: 'builtin:Object.prototype', instType: 'Object' },
            GlobalArrayCtor: { name: 'Array', protoId: 'builtin:Array.prototype', instType: 'Array' },
            GlobalFunctionCtor: { name: 'Function', protoId: 'builtin:Function.prototype', instType: 'Function' },
            GlobalStringCtor: { name: 'String', protoId: 'builtin:String.prototype', instType: 'String' },
            GlobalNumber: { name: 'Number', protoId: 'builtin:Number.prototype', instType: 'Number' },
            GlobalBoolean: { name: 'Boolean', protoId: 'builtin:Boolean.prototype', instType: 'Boolean' },
          };
          const keyCanMatchLength = keyCanMatchName('length', '!length');
          const keyCanMatchProtoProp = keyCanMatchName('prototype', '!prototype');
          const jpFnMethod = Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true }));
          const knownSingleKey = (keyCands.length === 1 && (!isSymKey || keyCands[0] !== 'any'))
            ? keyCands[0] : null;
          const collectCellOwnIntoDesc = (dc) => {
            const valMap = isSymKey ? dc.symbols : dc.fields;
            if (valMap) {
              if (knownSingleKey !== null) {
                if (hasOwn(valMap, knownSingleKey)) {
                  const fv = valMap[knownSingleKey];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    descValJoin = descValJoin ? D.join(descValJoin, fv, ctx.typeDB) : fv;
                  }
                }
              } else {
                for (const fk in valMap) {
                  if (!isSymKey && keyVal && !cwKeyCouldMatchProp(keyVal, fk)) continue;
                  const fv = valMap[fk];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    descValJoin = descValJoin ? D.join(descValJoin, fv, ctx.typeDB) : fv;
                  }
                }
              }
            }
            const cw = !isSymKey ? D.cellMeta(dc, 'computedWrite') : null;
            if (cw && cw.kind !== D.V.BOTTOM) {
              if (knownSingleKey !== null) {
                const specCw = cellSpecialCwForProp(dc, knownSingleKey);
                if (specCw) {
                  if (specCw.value && specCw.value.kind !== D.V.BOTTOM) {
                    descValJoin = descValJoin ? D.join(descValJoin, specCw.value, ctx.typeDB) : specCw.value;
                  }
                } else if (cwKeyCouldMatchProp(D.cellMeta(dc, 'computedWriteKey'), knownSingleKey)) {
                  descValJoin = descValJoin ? D.join(descValJoin, cw, ctx.typeDB) : cw;
                }
              } else {
                descValJoin = descValJoin ? D.join(descValJoin, cw, ctx.typeDB) : cw;
              }
            }
            const anyV = isSymKey ? D.cellMeta(dc, 'anySymbol') : D.cellMeta(dc, 'any');
            if (anyV && anyV.kind !== D.V.BOTTOM) {
              descValJoin = descValJoin ? D.join(descValJoin, anyV, ctx.typeDB) : anyV;
            }
            const os = !isSymKey ? D.cellMeta(dc, 'opaqueSource') : null;
            if (os && os.kind !== D.V.BOTTOM) {
              const osVal = D.opaque(os.assumptionIds ? os.assumptionIds.slice() : [], null, loc, os.labels);
              descValJoin = descValJoin ? D.join(descValJoin, osVal, ctx.typeDB) : osVal;
            }
            const gm = isSymKey ? dc.symbolGetters : dc.getters;
            if (gm) {
              if (knownSingleKey !== null) {
                if (hasOwn(gm, knownSingleKey)) {
                  anyHasGet = true;
                  descGetJoin = descGetJoin ? D.join(descGetJoin, gm[knownSingleKey], ctx.typeDB) : gm[knownSingleKey];
                }
              } else {
                for (const gk in gm) {
                  if (!isSymKey && keyVal && !cwKeyCouldMatchProp(keyVal, gk)) continue;
                  anyHasGet = true;
                  descGetJoin = descGetJoin ? D.join(descGetJoin, gm[gk], ctx.typeDB) : gm[gk];
                }
              }
            }
            const sm = isSymKey ? dc.symbolSetters : dc.setters;
            if (sm) {
              if (knownSingleKey !== null) {
                if (hasOwn(sm, knownSingleKey)) {
                  anyHasSet = true;
                  descSetJoin = descSetJoin ? D.join(descSetJoin, sm[knownSingleKey], ctx.typeDB) : sm[knownSingleKey];
                }
              } else {
                for (const sk in sm) {
                  if (!isSymKey && keyVal && !cwKeyCouldMatchProp(keyVal, sk)) continue;
                  anyHasSet = true;
                  descSetJoin = descSetJoin ? D.join(descSetJoin, sm[sk], ctx.typeDB) : sm[sk];
                }
              }
            }
          };
          let proxyTrapDescJoin = null;
          const seenProxyIds = new Set();
          const pushGopdProxyTargets = (chain) => {
            for (const pt of chain.targets) {
              if (pt && pt.kind === D.V.OPAQUE && pt.typeNames && pt.typeNames.size > 1) {
                for (const tn of pt.typeNames) {
                  const copy = Object.assign({}, pt);
                  copy.typeName = tn;
                  delete copy.typeNames;
                  dynVars.push(Object.freeze(copy));
                }
              } else if (pt && pt.kind !== D.V.BOTTOM) {
                dynVars.push(pt);
              }
            }
            if (chain.traps.length === 0 && chain.targets.length === 0) {
              anyUnresolved = true;
            }
          };
          const runGopdDynSync = (startIdx) => {
          for (let di = startIdx; di < dynVars.length; di++) {
            const dv = dynVars[di];
            if (!dv || dv.kind === D.V.BOTTOM) continue;
            if (dv.kind === D.V.CONCRETE && (dv.value === null || dv.value === undefined)) continue;
            // ECMA-262 §20.1.2.8 + §7.1.18 (ToObject): primitive Number/Boolean/Symbol/BigInt
            // wrappers have zero own properties; String wrappers have only `length` and char indices.
            if (dv.kind === D.V.INTERVAL ||
                (dv.kind === D.V.CONCRETE && typeof dv.value !== 'string' && typeof dv.value !== 'object' && typeof dv.value !== 'function') ||
                (dv.kind === D.V.ONE_OF && Array.isArray(dv.values) &&
                 dv.values.every(x => x === null || (typeof x !== 'string' && typeof x !== 'object' && typeof x !== 'function')))) {
              allJsonData = false;
              mayBeUndefined = true;
              continue;
            }
            if (dv.kind === D.V.STR_PATTERN ||
                (dv.kind === D.V.CONCRETE && typeof dv.value === 'string') ||
                (dv.kind === D.V.ONE_OF && Array.isArray(dv.values) &&
                 dv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function')))) {
              allJsonData = false;
              mayBeUndefined = true;
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              if (!isSymKey) {
                if (keyCanMatchLength) {
                  const lenV = D.interval(0, Infinity, loc, dv.labels, true);
                  descValJoin = descValJoin ? D.join(descValJoin, lenV, ctx.typeDB) : lenV;
                }
                const chV = D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], 'String', loc, dv.labels);
                descValJoin = descValJoin ? D.join(descValJoin, chV, ctx.typeDB) : chV;
              }
              continue;
            }
            if (dv.kind === D.V.BOUND_METHOD) {
              allJsonData = false;
              mayBeUndefined = true;
              if (!isSymKey && !keyIsNumericOnly) {
                if (keyCanMatchLength) {
                  const lenV = D.interval(0, Infinity, loc, undefined, true);
                  descValJoin = descValJoin ? D.join(descValJoin, lenV, ctx.typeDB) : lenV;
                }
                if (keyCanMatchName('name', '!name')) {
                  const nameV = D.opaque([], 'String', loc);
                  descValJoin = descValJoin ? D.join(descValJoin, nameV, ctx.typeDB) : nameV;
                }
              }
              continue;
            }
            if (dv.kind === D.V.OPAQUE && !(dv.typeNames && dv.typeNames.size > 1) &&
                (dv.typeName === 'Number' || dv.typeName === 'Boolean' ||
                 dv.typeName === 'Symbol' || dv.typeName === 'BigInt')) {
              allJsonData = false;
              mayBeUndefined = true;
              continue;
            }
            if (dv.kind === D.V.OPAQUE && !(dv.typeNames && dv.typeNames.size > 1) && dv.typeName === 'String') {
              allJsonData = false;
              mayBeUndefined = true;
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              if (!isSymKey) {
                if (keyCanMatchLength) {
                  const lenV = D.interval(0, Infinity, loc, dv.labels, true);
                  descValJoin = descValJoin ? D.join(descValJoin, lenV, ctx.typeDB) : lenV;
                }
                const chV = D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], 'String', loc, dv.labels);
                descValJoin = descValJoin ? D.join(descValJoin, chV, ctx.typeDB) : chV;
              }
              continue;
            }
            if (dv.kind === D.V.OPAQUE && dv.jsonDecoded && !ctx.opaque.metaMutated &&
                (!ctx.opaque.jsonPropMutated || !ctx.opaque.jsonOrProtoMutated)) {
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              mayBeUndefined = true;
              if (!isSymKey) {
                let jv = D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels);
                jv = Object.freeze(Object.assign({}, jv, !ctx.opaque.jsonPropMutated ? { jsonDecoded: true } : { jsonOrProto: true }));
                descValJoin = descValJoin ? D.join(descValJoin, jv, ctx.typeDB) : jv;
              }
              continue;
            }
            allJsonData = false;
            if (dv.kind === D.V.OPAQUE && dv.jsonOrProto && !ctx.opaque.metaMutated && !ctx.opaque.jsonOrProtoMutated) {
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              mayBeUndefined = true;
              if (dv.typeName === 'Function' && !(dv.typeNames && dv.typeNames.size > 1)) {
                if (!isSymKey && !keyIsNumericOnly) {
                  if (keyCanMatchLength) {
                    const lenV = D.interval(0, Infinity, loc, undefined, true);
                    descValJoin = descValJoin ? D.join(descValJoin, lenV, ctx.typeDB) : lenV;
                  }
                  if (keyCanMatchName('name', '!name')) {
                    const nameV = D.opaque([], 'String', loc);
                    descValJoin = descValJoin ? D.join(descValJoin, nameV, ctx.typeDB) : nameV;
                  }
                }
              } else if (!isSymKey && keyCands.length === 1 && ctx.typeDB && ctx.typeDB.types) {
                const ks = keyCands[0];
                if (ks === '__proto__' && dv.typeName !== 'Array') {
                  ensureProtoAccessorRef();
                }
                const candProtos = dv.typeName === 'Array'
                  ? ['Array']
                  : (dv.typeName === 'Object'
                    ? (dv.notArray ? ['Object'] : ['Object', 'Array'])
                    : (dv.notArray ? ['Object', 'String', 'Number', 'Boolean'] : ['Object', 'Array', 'String', 'Number', 'Boolean']));
                for (let cpi = 0; cpi < candProtos.length; cpi++) {
                  const pt = candProtos[cpi];
                  const tDesc = ctx.typeDB.types[pt];
                  if (tDesc && tDesc.methods && hasOwn(tDesc.methods, ks)) {
                    const bm = D.boundMethod(pt, ks, loc, dv.labels, dv.assumptionIds);
                    descValJoin = descValJoin ? D.join(descValJoin, bm, ctx.typeDB) : bm;
                  }
                  if (ks === 'constructor') {
                    const ctorName = STD_PROTO_CTOR_MAP['builtin:' + pt + '.prototype'];
                    if (ctorName) {
                      const ctorV = D.opaque([], ctorName, loc);
                      descValJoin = descValJoin ? D.join(descValJoin, ctorV, ctx.typeDB) : ctorV;
                    }
                  }
                  if (ks === 'length' && (pt === 'Array' || pt === 'String')) {
                    const zV = D.concrete(0, 'number', loc);
                    descValJoin = descValJoin ? D.join(descValJoin, zV, ctx.typeDB) : zV;
                  }
                  const pCell = state && state.heap ? D.overlayGet(state.heap, 'builtin:' + pt + '.prototype') : null;
                  if (pCell) collectCellOwnIntoDesc(pCell);
                }
                if (!(dv.typeName === 'Array' && !ctx.opaque.arrayNonIdxMutated && !/^\d+$/.test(ks) && ks !== 'length')) {
                  const jv = Object.freeze(Object.assign(
                    {}, D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels),
                    !ctx.opaque.jsonPropMutated ? { jsonDecoded: true } : { jsonOrProto: true }
                  ));
                  descValJoin = descValJoin ? D.join(descValJoin, jv, ctx.typeDB) : jv;
                }
              } else if (isSymKey && keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol' &&
                  keyVal.symbolName && keyVal.symbolName !== 'any' &&
                  !(ctx && ctx.opaque.toStringTagMutated) &&
                  keyVal.symbolName !== 'iterator' && keyVal.symbolName !== 'unscopables' &&
                  keyVal.symbolName !== 'hasInstance' && keyVal.symbolName !== 'species' &&
                  keyVal.symbolName !== 'toStringTag' && keyVal.symbolName !== 'toPrimitive') {
                const candPids = dv.notArray
                  ? ['builtin:Object.prototype']
                  : ['builtin:Object.prototype', 'builtin:Array.prototype'];
                for (let cpi = 0; cpi < candPids.length; cpi++) {
                  const pCell = state && state.heap ? D.overlayGetStruct(state.heap, candPids[cpi]) : null;
                  if (pCell) collectCellOwnIntoDesc(pCell);
                }
              } else {
                if (!isSymKey && keyCanMatchProto && dv.typeName !== 'Array') {
                  ensureProtoAccessorRef();
                }
                const jv = Object.freeze(Object.assign(
                  {}, D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels), { jsonOrProto: true }
                ));
                descValJoin = descValJoin ? D.join(descValJoin, jv, ctx.typeDB) : jv;
              }
              continue;
            }
            if (dv.kind === D.V.OPAQUE && !(dv.typeNames && dv.typeNames.size > 1) &&
                hasOwn(STD_GLOBAL_CTOR_PROTO_MAP, dv.typeName) &&
                !ctx.opaque.metaMutated && !ctx.opaque.jsonOrProtoMutated) {
              const gInfo = STD_GLOBAL_CTOR_PROTO_MAP[dv.typeName];
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              mayBeUndefined = true;
              if (!isSymKey && !keyIsNumericOnly) {
                descValJoin = descValJoin ? D.join(descValJoin, jpFnMethod, ctx.typeDB) : jpFnMethod;
                if (keyCanMatchLength) {
                  const lenV = D.interval(0, Infinity, loc, undefined, true);
                  descValJoin = descValJoin ? D.join(descValJoin, lenV, ctx.typeDB) : lenV;
                }
                if (keyCanMatchName('name', '!name')) {
                  const nameV = D.concrete(gInfo.name, 'string', loc);
                  descValJoin = descValJoin ? D.join(descValJoin, nameV, ctx.typeDB) : nameV;
                }
                if (keyCanMatchProtoProp) {
                  const pRef = D.objectRef(gInfo.protoId, gInfo.instType, loc);
                  descValJoin = descValJoin ? D.join(descValJoin, pRef, ctx.typeDB) : pRef;
                }
              } else if (isSymKey && dv.typeName === 'GlobalArrayCtor' &&
                  (knownSingleKey === null || knownSingleKey === 'species')) {
                anyHasGet = true;
                anyHasSet = true;
                descGetJoin = descGetJoin ? D.join(descGetJoin, jpFnMethod, ctx.typeDB) : jpFnMethod;
                descSetJoin = descSetJoin ? D.join(descSetJoin, D.concrete(undefined, undefined, loc), ctx.typeDB) : D.concrete(undefined, undefined, loc);
              }
              const gc = state && state.heap ? D.overlayGet(state.heap, 'dom:global:' + gInfo.name) : null;
              if (gc) collectCellOwnIntoDesc(gc);
              continue;
            }
            if (dv.kind === D.V.OBJECT && dv.objId) {
              const dc = D.overlayGet(state.heap, dv.objId);
              if (hasOwn(STD_PROTO_CTOR_MAP, dv.objId)) {
                mayBeUndefined = true;
                if (!isSymKey) {
                  if (dv.objId === 'builtin:Object.prototype' && keyCanMatchProto) {
                    ensureProtoAccessorRef();
                  }
                  if (keyCands.length === 1 && ctx.typeDB && ctx.typeDB.types) {
                    const ks = keyCands[0];
                    const ptName = dv.objId.slice('builtin:'.length, -'.prototype'.length);
                    const tDesc = ctx.typeDB.types[ptName];
                    if (tDesc && tDesc.methods && hasOwn(tDesc.methods, ks)) {
                      const bm = D.boundMethod(ptName, ks, loc, dv.labels, dv.assumptionIds);
                      descValJoin = descValJoin ? D.join(descValJoin, bm, ctx.typeDB) : bm;
                    }
                    if (ks === 'constructor') {
                      const ctorV = D.opaque([], STD_PROTO_CTOR_MAP[dv.objId], loc);
                      descValJoin = descValJoin ? D.join(descValJoin, ctorV, ctx.typeDB) : ctorV;
                    }
                    if (ks === 'length' && (dv.objId === 'builtin:Array.prototype' ||
                        dv.objId === 'builtin:Function.prototype' || dv.objId === 'builtin:String.prototype')) {
                      const zV = D.concrete(0, 'number', loc);
                      descValJoin = descValJoin ? D.join(descValJoin, zV, ctx.typeDB) : zV;
                    }
                    if (dv.objId === 'builtin:Function.prototype' && ks === 'name') {
                      const emptyN = D.concrete('', 'string', loc);
                      descValJoin = descValJoin ? D.join(descValJoin, emptyN, ctx.typeDB) : emptyN;
                    }
                  } else if (!keyIsNumericOnly) {
                    descValJoin = descValJoin ? D.join(descValJoin, jpFnMethod, ctx.typeDB) : jpFnMethod;
                    if (keyCanMatchCtor) {
                      const ctorV = D.opaque([], STD_PROTO_CTOR_MAP[dv.objId], loc);
                      descValJoin = descValJoin ? D.join(descValJoin, ctorV, ctx.typeDB) : ctorV;
                    }
                    if (keyCanMatchLength && (dv.objId === 'builtin:Array.prototype' ||
                        dv.objId === 'builtin:Function.prototype' || dv.objId === 'builtin:String.prototype')) {
                      const zV = D.concrete(0, 'number', loc);
                      descValJoin = descValJoin ? D.join(descValJoin, zV, ctx.typeDB) : zV;
                    }
                    if (dv.objId === 'builtin:Function.prototype' && keyCanMatchName('name', '!name')) {
                      const emptyN = D.concrete('', 'string', loc);
                      descValJoin = descValJoin ? D.join(descValJoin, emptyN, ctx.typeDB) : emptyN;
                    }
                  }
                } else {
                  if (dv.objId === 'builtin:Array.prototype') {
                    if (knownSingleKey === null) {
                      const symV = Object.freeze(Object.assign({}, D.opaque([], null, loc), { jsonOrProto: true }));
                      descValJoin = descValJoin ? D.join(descValJoin, symV, ctx.typeDB) : symV;
                    } else if (knownSingleKey === 'iterator') {
                      const itBm = D.boundMethod('Array', 'values', loc);
                      descValJoin = descValJoin ? D.join(descValJoin, itBm, ctx.typeDB) : itBm;
                    } else if (knownSingleKey === 'unscopables') {
                      const unscopV = Object.freeze(Object.assign({}, D.opaque([], 'Object', loc), { notArray: true, jsonOrProto: true }));
                      descValJoin = descValJoin ? D.join(descValJoin, unscopV, ctx.typeDB) : unscopV;
                    }
                  } else if (dv.objId === 'builtin:Function.prototype' &&
                      (knownSingleKey === null || knownSingleKey === 'hasInstance')) {
                    descValJoin = descValJoin ? D.join(descValJoin, jpFnMethod, ctx.typeDB) : jpFnMethod;
                  } else if (dv.objId === 'builtin:String.prototype' &&
                      (knownSingleKey === null || knownSingleKey === 'iterator')) {
                    descValJoin = descValJoin ? D.join(descValJoin, jpFnMethod, ctx.typeDB) : jpFnMethod;
                  }
                }
                if (dc) collectCellOwnIntoDesc(dc);
                if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
                addChain(dv.assumptionIds);
                continue;
              }
              if (dc && dc.kind === 'Proxy') {
                if (seenProxyIds.has(dv.objId)) continue;
                seenProxyIds.add(dv.objId);
                const chain = resolveProxyChain(state, dv, 'getOwnPropertyDescriptor');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  if (dynVars.length === 1) {
                    return { threwRes: { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) } };
                  }
                  anyMayThrow = true;
                  state = markMayThrow(state);
                  continue;
                }
                if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
                if (chain.traps.length > 0) {
                  return { di, chain };
                }
                pushGopdProxyTargets(chain);
                continue;
              }
              if (dc) {
                mayBeUndefined = true;
                collectCellOwnIntoDesc(dc);
                if (!isSymKey && !D.cellMeta(dc, 'any') && (dc.kind === 'TypedArray' || dc.kind === 'Buffer')) {
                  const elemT = (dc.typeName === 'BigInt64Array' || dc.typeName === 'BigUint64Array') ? 'BigInt' : 'Number';
                  const ev = D.opaque([], elemT, loc);
                  descValJoin = descValJoin ? D.join(descValJoin, ev, ctx.typeDB) : ev;
                }
                if (dc.kind !== 'Object' && dc.kind !== 'object' && dc.kind !== 'Array' &&
                    dc.kind !== 'TypedArray' && dc.kind !== 'Buffer' &&
                    !descValJoin && !anyHasGet && !anyHasSet) {
                  anyUnresolved = true;
                }
                if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
                addChain(dv.assumptionIds);
                continue;
              }
            }
            if (dv.kind === D.V.OPAQUE) {
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              if (typeof dv.typeName === 'string' && dv.typeName.startsWith('Global') && ctx.typeDB && state.heap) {
                const bNameG = TDB.builtinNameOf(ctx.typeDB, dv);
                if (bNameG && D.overlayGet(state.heap, 'dom:global:' + bNameG)) {
                  const gReached = collectReachableHeapTaint(state, [D.objectRef('dom:global:' + bNameG, 'Object', loc)]);
                  if (gReached.labels && gReached.labels.size > 0) descLabels = mergeLabelSets(descLabels, gReached.labels);
                  addChain(gReached.chainIds);
                }
              }
              const ov = D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels);
              descValJoin = descValJoin ? D.join(descValJoin, ov, ctx.typeDB) : ov;
              anyUnresolved = true;
              continue;
            }
            anyUnresolved = true;
          }
          return null;
          };
          const finishGopdDyn = () => {
          if (!anyUnresolved) {
            let outVal = null;
            if (descValJoin || anyHasGet || anyHasSet) {
              const dId = siteObjId(ctx, state, instr, 'gopdd');
              const df = Object.create(null);
              if (allJsonData) {
                df.value = descValJoin;
                const intMut = !!(ctx && ctx.opaque.integrityMutated);
                df.writable = intMut ? D.opaque([], 'Boolean', loc) : D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                df.enumerable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                df.configurable = intMut ? D.opaque([], 'Boolean', loc) : D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              } else {
                if (descValJoin) {
                  df.value = (anyHasGet || anyHasSet)
                    ? D.join(descValJoin, D.concrete(undefined, undefined, loc), ctx.typeDB)
                    : descValJoin;
                  df.writable = D.opaque([], 'Boolean', loc);
                }
                if (anyHasGet) df.get = D.join(descGetJoin, D.concrete(undefined, undefined, loc), ctx.typeDB);
                if (anyHasSet) df.set = D.join(descSetJoin, D.concrete(undefined, undefined, loc), ctx.typeDB);
                df.enumerable = D.opaque([], 'Boolean', loc);
                df.configurable = D.opaque([], 'Boolean', loc);
              }
              const dCell = Object.freeze({
                kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
              });
              state = replaceHeapCell(state, dId, dCell, false);
              outVal = D.objectRef(dId, 'Object', loc);
            }
            if (protoAccessorRef) {
              outVal = outVal ? D.join(outVal, protoAccessorRef, ctx.typeDB) : protoAccessorRef;
            }
            if (proxyTrapDescJoin) {
              outVal = outVal ? D.join(outVal, proxyTrapDescJoin, ctx.typeDB) : proxyTrapDescJoin;
            }
            if (!outVal) {
              outVal = D.concrete(undefined, undefined, loc);
            } else if (mayBeUndefined || protoAccessorRef) {
              outVal = D.join(outVal, D.concrete(undefined, undefined, loc), ctx.typeDB);
            }
            return { state, value: outVal, mayThrow: anyMayThrow };
          }
          const reached = collectReachableHeapTaint(state, [arg]);
          if (reached.labels && reached.labels.size > 0) descLabels = mergeLabelSets(descLabels, reached.labels);
          addChain(reached.chainIds);
          let fallbackDesc = D.opaque(descChain, 'Object', loc, descLabels);
          if (protoAccessorRef) {
            fallbackDesc = D.join(fallbackDesc, protoAccessorRef, ctx.typeDB);
          }
          if (proxyTrapDescJoin) {
            fallbackDesc = D.join(fallbackDesc, proxyTrapDescJoin, ctx.typeDB);
          }
          return { state, value: fallbackDesc, mayThrow: anyMayThrow };
          };
          const pausedDyn = runGopdDynSync(0);
          if (pausedDyn) {
            if (pausedDyn.threwRes) return pausedDyn.threwRes;
            return (async () => {
              let cur = pausedDyn;
              while (cur) {
                if (cur.threwRes) return cur.threwRes;
                const chain = cur.chain;
                for (const tr of chain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, keyVal], loc);
                  state = dynVars.length === 1 ? r.state : D.joinStates(state, r.state, ctx.typeDB);
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    proxyTrapDescJoin = proxyTrapDescJoin ? D.join(proxyTrapDescJoin, r.value, ctx.typeDB) : r.value;
                  }
                }
                pushGopdProxyTargets(chain);
                cur = runGopdDynSync(cur.di + 1);
              }
              return finishGopdDyn();
            })();
          }
          return finishGopdDyn();
        }
        case 'getOwnPropertyDescriptors': {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (nullishKind === 'may') state = markMayThrow(state);
          const variants = arg ? D.disjunctVariants(arg).filter(v => !isDefNullish(v)) : [];
          const cid = (variants.length === 1 && variants[0].kind === D.V.OBJECT && variants[0].objId)
            ? variants[0].objId
            : ((variants.length === 1 && variants[0].kind === D.V.CLOSURE && variants[0].fnCell)
              ? variants[0].fnCell : null);
          if (cid) {
            let c = D.overlayGet(state.heap, cid);
            if (c && c.kind === 'Proxy') {
              return (async () => {
              const origProxy = variants[0];
              const ownChain = resolveProxyChain(state, origProxy, 'ownKeys');
              if (ownChain.revoked && ownChain.traps.length === 0 && ownChain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (ownChain.revoked) state = markMayThrow(state);
              const descChain = resolveProxyChain(state, origProxy, 'getOwnPropertyDescriptor');
              const outFields = Object.create(null);
              let outSymbols = null;
              let dIdx = 0;
              const seenKeys = new Set();
              const addDescForKey = async (kStr, isSym, rawKeyVal) => {
                if (seenKeys.has((isSym ? 'S:' : 'P:') + kStr)) return;
                seenKeys.add((isSym ? 'S:' : 'P:') + kStr);
                let dVal = null;
                for (const tr of descChain.traps) {
                  const trapKey = rawKeyVal || (isSym
                    ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: kStr }))
                    : D.concrete(kStr, 'string', loc));
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
                  state = r.state;
                  dVal = dVal ? D.join(dVal, r.value, ctx.typeDB) : r.value;
                }
                for (const pt of descChain.targets) {
                  const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
                  if (ptc) {
                    const bd = buildDescriptorObj(ctx, state, instr, ptc, kStr, 'gpd' + (dIdx++), loc, isSym);
                    state = bd.state;
                    dVal = dVal ? D.join(dVal, bd.value, ctx.typeDB) : bd.value;
                  }
                }
                if (dVal && !(dVal.kind === D.V.CONCRETE && dVal.value === undefined)) {
                  if (isSym) {
                    if (!outSymbols) outSymbols = Object.create(null);
                    outSymbols[kStr] = dVal;
                  } else {
                    outFields[kStr] = dVal;
                  }
                }
              };
              if (ownChain.traps.length > 0 && ownChain.targets.length === 0) {
                for (const tr of ownChain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                  state = r.state;
                  for (const kv of D.disjunctVariants(r.value)) {
                    if (kv && kv.kind === D.V.OBJECT && kv.objId) {
                      const kc = D.overlayGet(state.heap, kv.objId);
                      if (kc && isArrayCell(kv, kc)) {
                        const info = inspectArrayCell(kc);
                        const len = info.exactLen !== null ? info.exactLen : info.numKeys.length;
                        for (let ki = 0; ki < len; ki++) {
                          const el = info.fields[String(ki)];
                          if (!el) continue;
                          if (el.kind === D.V.OPAQUE && el.typeName === 'Symbol') {
                            await addDescForKey(el.symbolName || 'any', true, el);
                          } else {
                            for (const ks of extractStringCandidates(el)) {
                              await addDescForKey(ks, false, el);
                            }
                          }
                        }
                      }
                    }
                  }
                }
              } else {
                for (const pt of ownChain.targets) {
                  const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
                  if (!ptc) continue;
                  for (const mp of [ptc.fields, ptc.getters, ptc.setters]) {
                    if (mp) for (const k in mp) await addDescForKey(k, false, null);
                  }
                  for (const mp of [ptc.symbols, ptc.symbolGetters, ptc.symbolSetters]) {
                    if (mp) for (const k in mp) await addDescForKey(k, true, null);
                  }
                }
              }
              const resId = siteObjId(ctx, state, instr, 'gpds');
              const resCellObj = {
                kind: 'Object',
                fields: Object.freeze(outFields),
                typeName: 'Object',
                origin: loc,
              };
              if (outSymbols) resCellObj.symbols = Object.freeze(outSymbols);
              state = replaceHeapCell(state, resId, Object.freeze(resCellObj), false);
              return { state, value: D.objectRef(resId, 'Object', loc) };
              })();
            }
            if (c) {
              const outFields = Object.create(null);
              let outSymbols = null;
              let dIdx = 0;
              const seenKeys = new Set();
              const addStringKeys = (mp) => {
                if (!mp) return;
                for (const k in mp) {
                  if (seenKeys.has(k)) continue;
                  seenKeys.add(k);
                  const bd = buildDescriptorObj(ctx, state, instr, c, k, 'gpd' + (dIdx++), loc, false);
                  state = bd.state;
                  outFields[k] = bd.value;
                }
              };
              addStringKeys(c.fields);
              addStringKeys(c.getters);
              addStringKeys(c.setters);
              const seenSyms = new Set();
              const addSymKeys = (mp) => {
                if (!mp) return;
                for (const k in mp) {
                  if (seenSyms.has(k)) continue;
                  seenSyms.add(k);
                  const bd = buildDescriptorObj(ctx, state, instr, c, k, 'gpd' + (dIdx++), loc, true);
                  state = bd.state;
                  if (!outSymbols) outSymbols = Object.create(null);
                  outSymbols[k] = bd.value;
                }
              };
              addSymKeys(c.symbols);
              addSymKeys(c.symbolGetters);
              addSymKeys(c.symbolSetters);
              const cCw = D.cellMeta(c, 'computedWrite');
              const cAny = D.cellMeta(c, 'any');
              const cOs = D.cellMeta(c, 'opaqueSource');
              const isBuiltinProtoCell = typeof cid === 'string' && cid.startsWith('builtin:');
              let dynVal = null;
              if (cCw && cCw.kind !== D.V.BOTTOM) dynVal = cCw;
              if (cAny && cAny.kind !== D.V.BOTTOM) dynVal = dynVal ? D.join(dynVal, cAny, ctx.typeDB) : cAny;
              if (cOs && cOs.kind !== D.V.BOTTOM) {
                const osV = D.opaque(cOs.assumptionIds ? cOs.assumptionIds.slice() : [], null, loc, cOs.labels);
                dynVal = dynVal ? D.join(dynVal, osV, ctx.typeDB) : osV;
              }
              if (isBuiltinProtoCell) {
                const bpFn = Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true }));
                dynVal = dynVal ? D.join(dynVal, bpFn, ctx.typeDB) : bpFn;
              }
              if (cid === 'builtin:Object.prototype' && !hasOwn(outFields, '__proto__')) {
                const protoDescId = siteObjId(ctx, state, instr, 'gpds_p');
                const pf = Object.create(null);
                pf.get = D.boundMethod('Object', '__getProto__', loc);
                pf.set = D.boundMethod('Object', '__setProto__', loc);
                pf.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                pf.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                state = replaceHeapCell(state, protoDescId, Object.freeze({
                  kind: 'Object', fields: Object.freeze(pf), typeName: 'Object', origin: loc,
                }), false);
                outFields.__proto__ = D.objectRef(protoDescId, 'Object', loc);
              }
              const resId = siteObjId(ctx, state, instr, 'gpds');
              const resCellObj = {
                kind: 'Object',
                fields: Object.freeze(outFields),
                typeName: 'Object',
                origin: loc,
              };
              if (outSymbols) resCellObj.symbols = Object.freeze(outSymbols);
              if (dynVal) {
                const dynDescId = siteObjId(ctx, state, instr, 'gpds_d');
                const df = Object.create(null);
                df.value = dynVal;
                df.writable = D.opaque([], 'Boolean', loc);
                df.enumerable = D.opaque([], 'Boolean', loc);
                df.configurable = D.opaque([], 'Boolean', loc);
                if (D.cellMeta(c, 'hasAccessor')) {
                  df.get = D.join(D.opaque([], 'Function', loc), D.concrete(undefined, undefined, loc), ctx.typeDB);
                  df.set = D.join(D.opaque([], 'Function', loc), D.concrete(undefined, undefined, loc), ctx.typeDB);
                }
                state = replaceHeapCell(state, dynDescId, Object.freeze({
                  kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                }), false);
                resCellObj.meta = Object.freeze({ any: D.objectRef(dynDescId, 'Object', loc) });
              }
              const resCell = Object.freeze(resCellObj);
              state = replaceHeapCell(state, resId, resCell, false);
              return { state, value: D.objectRef(resId, 'Object', loc) };
            }
          }
          // ECMA-262 §20.1.2.9: `Object.getOwnPropertyDescriptors(O)` ALWAYS
          // returns a freshly allocated ordinary object mapping keys of `O` to
          // freshly allocated property descriptor objects. Returning a fresh
          // heap cell (rather than `Opaque('Object')`) ensures subsequent
          // mutations to the returned descriptor map or descriptors cannot
          // alias `O` or invalidate opaque/JSON immutability invariants.
          const STD_BP_CTOR = {
            'builtin:Object.prototype': 'GlobalObjectCtor',
            'builtin:Array.prototype': 'GlobalArrayCtor',
            'builtin:Function.prototype': 'GlobalFunctionCtor',
            'builtin:String.prototype': 'GlobalStringCtor',
            'builtin:Number.prototype': 'GlobalNumber',
            'builtin:Boolean.prototype': 'GlobalBoolean',
          };
          let gpdsValJoin = null;
          let gpdsGetJoin = null;
          let gpdsSetJoin = null;
          let gpdsAllJsonData = variants.length > 0;
          let gpdsMayAccessor = false;
          let gpdsHasUnknownAccessor = false;
          let gpdsMayProtoAccessor = false;
          let gpdsMayOwnProtoData = false;
          const gpdsJpFn = Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), { jsonOrProto: true }));
          const isOnlyProtoGetter = (gv) => !!(gv && gv.kind !== D.V.BOTTOM &&
            D.disjunctVariants(gv).every(v => !v || v.kind === D.V.BOTTOM ||
              (v.kind === D.V.CONCRETE && v.value === undefined) ||
              (v.kind === D.V.BOUND_METHOD && v.ownerType === 'Object' && v.methodName === '__getProto__')));
          const isOnlyProtoSetter = (sv) => !!(sv && sv.kind !== D.V.BOTTOM &&
            D.disjunctVariants(sv).every(v => !v || v.kind === D.V.BOTTOM ||
              (v.kind === D.V.CONCRETE && v.value === undefined) ||
              (v.kind === D.V.BOUND_METHOD && v.ownerType === 'Object' && v.methodName === '__setProto__')));
          const gpdsVars = [];
          for (let vi = 0; vi < variants.length; vi++) {
            const rv = variants[vi];
            if (rv && rv.kind === D.V.OPAQUE && rv.typeNames && rv.typeNames.size > 1) {
              for (const tn of rv.typeNames) {
                const copy = Object.assign({}, rv);
                copy.typeName = tn;
                delete copy.typeNames;
                gpdsVars.push(Object.freeze(copy));
              }
            } else {
              gpdsVars.push(rv);
            }
          }
          for (let vi = 0; vi < gpdsVars.length; vi++) {
            const dv = gpdsVars[vi];
            if (!dv || dv.kind === D.V.BOTTOM) continue;
            if (dv.kind === D.V.INTERVAL ||
                (dv.kind === D.V.CONCRETE && typeof dv.value !== 'string' && typeof dv.value !== 'object' && typeof dv.value !== 'function') ||
                (dv.kind === D.V.OPAQUE && !(dv.typeNames && dv.typeNames.size > 1) &&
                  (dv.typeName === 'Number' || dv.typeName === 'Boolean' || dv.typeName === 'Symbol' || dv.typeName === 'BigInt'))) {
              gpdsAllJsonData = false;
              continue;
            }
            if (dv.kind === D.V.STR_PATTERN ||
                (dv.kind === D.V.CONCRETE && typeof dv.value === 'string') ||
                (dv.kind === D.V.OPAQUE && !(dv.typeNames && dv.typeNames.size > 1) && dv.typeName === 'String')) {
              gpdsAllJsonData = false;
              const sv = D.join(D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], 'String', loc, dv.labels),
                D.interval(0, Infinity, loc, dv.labels, true), ctx.typeDB);
              gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, sv, ctx.typeDB) : sv;
              continue;
            }
            if (dv.kind === D.V.BOUND_METHOD) {
              gpdsAllJsonData = false;
              const fv = D.join(D.opaque([], 'String', loc), D.interval(0, Infinity, loc, undefined, true), ctx.typeDB);
              gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, fv, ctx.typeDB) : fv;
              continue;
            }
            if (dv.kind === D.V.OPAQUE && dv.jsonDecoded && !ctx.opaque.metaMutated &&
                (!ctx.opaque.jsonPropMutated || !ctx.opaque.jsonOrProtoMutated)) {
              const jv = Object.freeze(Object.assign(
                {}, D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels),
                !ctx.opaque.jsonPropMutated ? { jsonDecoded: true } : { jsonOrProto: true }
              ));
              gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, jv, ctx.typeDB) : jv;
              gpdsMayOwnProtoData = true;
              continue;
            }
            gpdsAllJsonData = false;
            if (dv.kind === D.V.OPAQUE && dv.jsonOrProto && !ctx.opaque.metaMutated && !ctx.opaque.jsonOrProtoMutated) {
              if (dv.typeName === 'Function' && !(dv.typeNames && dv.typeNames.size > 1)) {
                const fv = D.join(D.opaque([], 'String', loc), D.interval(0, Infinity, loc, undefined, true), ctx.typeDB);
                gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, fv, ctx.typeDB) : fv;
                continue;
              }
              const jv = Object.freeze(Object.assign(
                {}, D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels), { jsonOrProto: true }
              ));
              gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, jv, ctx.typeDB) : jv;
              gpdsMayOwnProtoData = true;
              if (dv.typeName !== 'Array' && dv.typeName !== 'Function') gpdsMayProtoAccessor = true;
              continue;
            }
            if (dv.kind === D.V.OPAQUE && dv.typeName && !(dv.typeNames && dv.typeNames.size > 1) && !dv.domCell &&
                (dv.typeName === 'GlobalObjectCtor' || dv.typeName === 'GlobalArrayCtor' ||
                 dv.typeName === 'GlobalFunctionCtor' || dv.typeName === 'GlobalStringCtor' ||
                 dv.typeName === 'GlobalNumber' || dv.typeName === 'GlobalBoolean')) {
              const gMap = {
                GlobalObjectCtor:   { name: 'Object',   proto: 'builtin:Object.prototype',   inst: 'Object',   numConsts: false },
                GlobalArrayCtor:    { name: 'Array',    proto: 'builtin:Array.prototype',    inst: 'Array',    numConsts: false },
                GlobalFunctionCtor: { name: 'Function', proto: 'builtin:Function.prototype', inst: 'Function', numConsts: false },
                GlobalStringCtor:   { name: 'String',   proto: 'builtin:String.prototype',   inst: 'String',   numConsts: false },
                GlobalNumber:       { name: 'Number',   proto: 'builtin:Number.prototype',   inst: 'Number',   numConsts: true  },
                GlobalBoolean:      { name: 'Boolean',  proto: 'builtin:Boolean.prototype',  inst: 'Boolean',  numConsts: false },
              }[dv.typeName];
              const gc = state && state.heap ? D.overlayGet(state.heap, 'dom:global:' + gMap.name) : null;
              const gcBad = !!(gc && (D.cellMeta(gc, 'hasAccessor') || D.cellMeta(gc, 'opaqueSource') ||
                (gc.getters && Object.keys(gc.getters).length > 0) ||
                (gc.setters && Object.keys(gc.setters).length > 0)));
              if (!gcBad && !(ctx && ctx.opaque.metaMutated)) {
                const gParts = [
                  gpdsJpFn,
                  D.concrete(gMap.name, 'string', loc),
                  gMap.numConsts ? D.opaque([], 'Number', loc) : D.interval(0, Infinity, loc, undefined, true),
                  D.objectRef(gMap.proto, gMap.inst, loc),
                ];
                if (gc && gc.fields) {
                  for (const fk in gc.fields) {
                    const fv = gc.fields[fk];
                    if (fv && fv.kind !== D.V.BOTTOM) gParts.push(fv);
                  }
                }
                const gCw = gc ? D.cellMeta(gc, 'computedWrite') : null;
                if (gCw && gCw.kind !== D.V.BOTTOM) gParts.push(gCw);
                const gJoin = D.joinMany(gParts, ctx.typeDB);
                gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, gJoin, ctx.typeDB) : gJoin;
                continue;
              }
            }
            if (dv.kind === D.V.OBJECT && dv.objId) {
              const dc = D.overlayGet(state.heap, dv.objId);
              if (hasOwn(STD_BP_CTOR, dv.objId)) {
                gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, gpdsJpFn, ctx.typeDB) : gpdsJpFn;
                const ctorV = D.opaque([], STD_BP_CTOR[dv.objId], loc);
                gpdsValJoin = D.join(gpdsValJoin, ctorV, ctx.typeDB);
                if (dv.objId === 'builtin:Object.prototype') gpdsMayProtoAccessor = true;
              }
              if (dc) {
                if (dc.fields) {
                  for (const fk in dc.fields) {
                    const fv = dc.fields[fk];
                    if (fv && fv.kind !== D.V.BOTTOM) {
                      gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, fv, ctx.typeDB) : fv;
                      if (fk === '__proto__') gpdsMayOwnProtoData = true;
                    }
                  }
                }
                const cw = D.cellMeta(dc, 'computedWrite');
                if (cw && cw.kind !== D.V.BOTTOM) {
                  gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, cw, ctx.typeDB) : cw;
                  if (D.cellMeta(dc, 'definedOwnProto') || dv.objId !== 'builtin:Object.prototype') {
                    gpdsMayOwnProtoData = true;
                  }
                }
                const anyV = D.cellMeta(dc, 'any');
                if (anyV && anyV.kind !== D.V.BOTTOM) {
                  gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, anyV, ctx.typeDB) : anyV;
                  if (dv.objId !== 'builtin:Object.prototype') gpdsMayOwnProtoData = true;
                }
                const os = D.cellMeta(dc, 'opaqueSource');
                if (os && os.kind !== D.V.BOTTOM) {
                  const osV = D.opaque(os.assumptionIds ? os.assumptionIds.slice() : [], null, loc, os.labels);
                  gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, osV, ctx.typeDB) : osV;
                  gpdsMayAccessor = true;
                  gpdsHasUnknownAccessor = true;
                  gpdsMayOwnProtoData = true;
                }
                if (dc.getters) {
                  for (const gk in dc.getters) {
                    if (gk === '__proto__' && isOnlyProtoGetter(dc.getters[gk])) {
                      gpdsMayProtoAccessor = true;
                      continue;
                    }
                    gpdsMayAccessor = true;
                    gpdsGetJoin = gpdsGetJoin ? D.join(gpdsGetJoin, dc.getters[gk], ctx.typeDB) : dc.getters[gk];
                  }
                }
                if (dc.setters) {
                  for (const sk in dc.setters) {
                    if (sk === '__proto__' && isOnlyProtoSetter(dc.setters[sk])) {
                      gpdsMayProtoAccessor = true;
                      continue;
                    }
                    gpdsMayAccessor = true;
                    gpdsSetJoin = gpdsSetJoin ? D.join(gpdsSetJoin, dc.setters[sk], ctx.typeDB) : dc.setters[sk];
                  }
                }
                if (D.cellMeta(dc, 'hasAccessor')) {
                  gpdsMayAccessor = true;
                  gpdsHasUnknownAccessor = true;
                }
              } else if (!hasOwn(STD_BP_CTOR, dv.objId)) {
                const ov = D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels);
                gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, ov, ctx.typeDB) : ov;
                gpdsMayAccessor = true;
                gpdsHasUnknownAccessor = true;
                gpdsMayOwnProtoData = true;
              }
              continue;
            }
            const reached = collectReachableHeapTaint(state, [dv]);
            const ov = D.opaque(reached.chainIds, null, loc, reached.labels);
            gpdsValJoin = gpdsValJoin ? D.join(gpdsValJoin, ov, ctx.typeDB) : ov;
            gpdsMayAccessor = true;
            gpdsHasUnknownAccessor = true;
            gpdsMayOwnProtoData = true;
          }
          const resId = siteObjId(ctx, state, instr, 'gpds');
          const resFields = Object.create(null);
          let dataDescRef = null;
          if (gpdsValJoin || gpdsMayAccessor) {
            const descId = siteObjId(ctx, state, instr, 'gpds_d');
            const df = Object.create(null);
            if (gpdsAllJsonData) {
              df.value = gpdsValJoin;
              const intMut = !!(ctx && ctx.opaque.integrityMutated);
              df.writable = intMut ? D.opaque([], 'Boolean', loc) : D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              df.enumerable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              df.configurable = intMut ? D.opaque([], 'Boolean', loc) : D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
            } else {
              if (gpdsValJoin) {
                df.value = gpdsMayAccessor
                  ? D.join(gpdsValJoin, D.concrete(undefined, undefined, loc), ctx.typeDB)
                  : gpdsValJoin;
                df.writable = D.opaque([], 'Boolean', loc);
              }
              if (gpdsMayAccessor) {
                const unkFn = gpdsHasUnknownAccessor ? D.opaque([], 'Function', loc) : null;
                const getBase = gpdsGetJoin && unkFn ? D.join(gpdsGetJoin, unkFn, ctx.typeDB) : (gpdsGetJoin || unkFn);
                const setBase = gpdsSetJoin && unkFn ? D.join(gpdsSetJoin, unkFn, ctx.typeDB) : (gpdsSetJoin || unkFn);
                if (getBase) df.get = D.join(getBase, D.concrete(undefined, undefined, loc), ctx.typeDB);
                if (setBase) df.set = D.join(setBase, D.concrete(undefined, undefined, loc), ctx.typeDB);
              }
              df.enumerable = D.opaque([], 'Boolean', loc);
              df.configurable = D.opaque([], 'Boolean', loc);
            }
            state = replaceHeapCell(state, descId, Object.freeze({
              kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
            }), false);
            dataDescRef = D.objectRef(descId, 'Object', loc);
          }
          if (gpdsMayProtoAccessor && !gpdsMayAccessor) {
            // ECMA-262 §6.2.5.5: keep the Annex B `Object.prototype.__proto__`
            // accessor descriptor as a pure accessor object (never mixed with
            // `value`/`writable` on the same descriptor cell, which would
            // violate `ToPropertyDescriptor` and falsely throw `TypeError`).
            // When another variant may also have an own data `__proto__`,
            // represent `fields.__proto__` as a disjunction of valid descriptors.
            const protoDescId = siteObjId(ctx, state, instr, 'gpds_p');
            const pf = Object.create(null);
            pf.get = D.boundMethod('Object', '__getProto__', loc);
            pf.set = D.boundMethod('Object', '__setProto__', loc);
            pf.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
            pf.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
            state = replaceHeapCell(state, protoDescId, Object.freeze({
              kind: 'Object', fields: Object.freeze(pf), typeName: 'Object', origin: loc,
            }), false);
            const protoDescRef = D.objectRef(protoDescId, 'Object', loc);
            resFields.__proto__ = (gpdsMayOwnProtoData && dataDescRef)
              ? D.disjunct([protoDescRef, dataDescRef], loc)
              : protoDescRef;
          }
          const resCellObj = {
            kind: 'Object',
            fields: Object.freeze(resFields),
            typeName: 'Object',
            origin: loc,
          };
          if (dataDescRef) {
            resCellObj.meta = Object.freeze({ any: dataDescRef });
          }
          state = replaceHeapCell(state, resId, Object.freeze(resCellObj), false);
          return { state, value: D.objectRef(resId, 'Object', loc) };
        }
        case 'defineProperty': return (async () => {
          const target = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const keyVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const descVal = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : D.concrete(undefined, undefined, loc);
          const tgtNonObj = classifyNonObjectThrow(target);
          if (tgtNonObj === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const descNonObj = classifyNonObjectThrow(descVal);
          if (descNonObj === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = (tgtNonObj === 'may' || descNonObj === 'may');
          if (anyMayThrow) state = markMayThrow(state);
          const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
          const keyCands = isSymKey
            ? [keyVal.symbolName || 'any']
            : extractStringCandidates(keyVal);
          const hasDynamicKey = !isSymKey && (keyCands.length === 0 ||
            D.disjunctVariants(keyVal).some(v => v && v.kind !== D.V.BOTTOM && extractStringCandidates(v).length === 0));
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
          if (targetVariants.length > 0 && keyCands.length > 0) {
            const w = hasDynamicKey || targetVariants.length > 1 || keyCands.length > 1;
            for (const ks of keyCands) {
              for (const tgt of targetVariants) {
                state = await definePropertyOnTarget(ctx, state, instr, tgt, ks, descVal, loc, w, isSymKey);
                if (D.isDefiniteThrow(state)) {
                  return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                }
              }
            }
          }
          if (hasDynamicKey && targetVariants.length > 0) {
            state = await defineDynamicPropOnTargets(ctx, state, instr, targetVariants, keyVal, descVal, loc);
          }
          const outTgt = targetVariants.length === 1 ? targetVariants[0] : (targetVariants.length > 1 ? D.disjunct(targetVariants, loc) : target);
          return { state, value: outTgt, mayThrow: anyMayThrow };
        })();
        case 'defineProperties': return (async () => {
          const target = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const propsObj = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const tgtNonObj = classifyNonObjectThrow(target);
          if (tgtNonObj === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const propsNullish = classifyNullishThrow(propsObj);
          if (propsNullish === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = (tgtNonObj === 'may' || propsNullish === 'may');
          if (anyMayThrow) state = markMayThrow(state);
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
          if (propsObj && propsObj.kind === D.V.OBJECT && propsObj.objId) {
            const pc = D.overlayGet(state.heap, propsObj.objId);
            const w = targetVariants.length > 1;
            if (pc) {
              const ownRes = await enumerableOwnEntries(ctx, state, propsObj, pc, loc, { includeSymbols: true });
              state = ownRes.state;
              if (ownRes.revoked) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              for (let ei = 0; ei < ownRes.entries.length; ei++) {
                const ent = ownRes.entries[ei];
                const descVal = unwrapPromiseValue(ent.value);
                for (const tgt of targetVariants) {
                  state = await definePropertyOnTarget(ctx, state, instr, tgt, ent.key, descVal, loc, w, !!ent.isSymbol);
                  if (D.isDefiniteThrow(state)) {
                    return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                  }
                }
              }
              const pcAny = D.cellMeta(pc, 'any');
              const pcCw = D.cellMeta(pc, 'computedWrite');
              let dynDesc = null;
              if (pcAny && pcAny.kind !== D.V.BOTTOM) dynDesc = pcAny;
              if (pcCw && pcCw.kind !== D.V.BOTTOM) dynDesc = dynDesc ? D.join(dynDesc, pcCw, ctx.typeDB) : pcCw;
              if (dynDesc && targetVariants.length > 0) {
                const dynInstr = instr ? Object.assign({}, instr, { args: null }) : instr;
                state = await defineDynamicPropOnTargets(ctx, state, dynInstr, targetVariants, D.opaque([], 'String', loc), dynDesc, loc);
              }
            }
          }
          const outTgt = targetVariants.length === 1 ? targetVariants[0] : (targetVariants.length > 1 ? D.disjunct(targetVariants, loc) : target);
          return { state, value: outTgt, mayThrow: anyMayThrow };
        })();
      default:
        return null;
    }
  }

  return { handle };
}

module.exports = { createObjectProtoMeta };
