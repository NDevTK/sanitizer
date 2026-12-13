// transfer/construct.js — `new` / constructor transfer semantics & Web-API
// constructors (URL, URLSearchParams, Headers, FormData, Blob, File, Request,
// RegExp, Map, Set, Error, Proxy, DOMParser, user classes/constructors).
// Wired via dependency injection from src/transfer.js (zero circular requires).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const SMT = require('../smt.js');
const TDB = require('../typedb.js');
const { REASONS } = require('../assumptions.js');
const { pushFrameEnv, popFrameEnv } = require('./frame-env.js');

function createConstruct(deps) {
  const {
    ERROR_CTORS, hasOwn, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, extractValueFormula, instrLoc,
    getAnalyseFunction, buildArgsFingerprint, resolveUserFunctionByName,
    resolveCaptureValue, buildMergedLiveSlots,
    recordCallSite, recordStringLiteralArgs, maybeEmitSinkFlowForCall,
    resolveCallReturnViaDB, applyCallWrites, invokeCalleeValue, unwrapBoundCall,
    buildConcreteRegExpValue, constructLiveUrl,
    isArrayCell, isMapCell, isSetCell, isGeneratorCell, mapKeyForValue, weakKeyForValue,
    collectSetElements, collectMapEntries, collectWebPairEntries,
    dedupPushSetItem, computeSetSize, computeMapSize,
    inspectArrayCell, allocArrayFromValues,
    siteObjId, markMayThrow, markDefiniteThrow, resolveProxyChain,
    promiseBoxFor, promiseResolverValues, withPromiseBox, settlePromiseBox,
    recordCallTaintEscapes, unresolvedCalleeReason, replaceHeapCell,
    writeHeapCell, initHeapCell, noteCodeFromData, materializeCustomIterable,
  } = deps;

  const TYPED_ARRAY_BPE = Object.freeze({
    Int8Array: 1, Uint8Array: 1, Uint8ClampedArray: 1,
    Int16Array: 2, Uint16Array: 2,
    Int32Array: 4, Uint32Array: 4, Float32Array: 4,
    Float64Array: 8, BigInt64Array: 8, BigUint64Array: 8,
  });

  function buildErrorObject(ctx, state, instr, ctorName, args, loc) {
    const isAgg = ctorName === 'AggregateError';
    const errorsArg = isAgg ? args[0] : null;
    const msgArg = isAgg ? args[1] : args[0];
    const optArg = isAgg ? args[2] : args[1];
  
    const fields = Object.create(null);
    fields.name = D.concrete(ctorName, 'string', loc);
    if (msgArg && msgArg.kind !== D.V.BOTTOM &&
        !(msgArg.kind === D.V.CONCRETE && msgArg.value === undefined)) {
      if (msgArg.kind === D.V.CONCRETE) {
        let mv = D.concrete(String(msgArg.value), 'string', loc, msgArg.labels);
        if (msgArg.assumptionIds) mv = D.withAssumptionIds(mv, msgArg.assumptionIds);
        if (msgArg.sanitizedFor) mv = D.withSanitizedFor(mv, msgArg.sanitizedFor);
        if (msgArg.formula) mv = D.withFormula(mv, msgArg.formula);
        fields.message = mv;
      } else {
        fields.message = msgArg;
      }
    } else {
      fields.message = D.concrete('', 'string', loc);
    }
    fields.stack = D.opaque([], 'String', loc);
    if (isAgg && errorsArg) {
      fields.errors = errorsArg;
    }
    if (optArg && optArg.kind !== D.V.BOTTOM) {
      let causeVal = null;
      for (const ov of D.disjunctVariants(unwrapPromiseValue(optArg))) {
        if (ov && ov.kind === D.V.OBJECT && ov.objId) {
          const oc = D.overlayGet(state.heap, ov.objId);
          if (oc && oc.fields && oc.fields.cause !== undefined) {
            causeVal = causeVal ? D.join(causeVal, oc.fields.cause) : oc.fields.cause;
          }
        }
      }
      if (causeVal) fields.cause = causeVal;
    }
  
    const objId = siteObjId(ctx, state, instr, 'err');
    const cell = Object.freeze({
      kind: 'Object',
      fields: Object.freeze(fields),
      typeName: ctorName,
      origin: loc,
    });
    state = writeHeapCell(state, objId, cell);
    let ref = D.objectRef(objId, ctorName, loc);
    const reached = collectReachableHeapTaint(state, args);
    if (reached.labels.size > 0) {
      ref = D.withLabels(ref, reached.labels);
      if (reached.chainIds.length > 0) ref = D.withAssumptionIds(ref, reached.chainIds);
    }
    return { state, value: ref };
  }

  async function applyNew(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const ctorValue = unwrapPromiseValue(D.getReg(state, instr.ctor));
    const rawArgValues = instr.args.map(r => D.getReg(state, r));
    const spreadRes = await expandSpreadArgs(ctx, state, instr, rawArgValues, instr.spreadAt, loc);
    state = spreadRes.state;
    const effectiveArgs = spreadRes.args;
    return await applyConstructCore(ctx, state, instr, ctorValue, effectiveArgs, loc);
  }

  async function applyConstructCore(ctx, state, instr, ctorValue, effectiveArgs, loc, newTargetVal) {
    const origCtorValue = ctorValue;
    // Bound function constructor (`new (C.bind(thisArg, ...boundArgs))(...args)`):
    // per ECMA-262 §10.4.1.2 `[[Construct]]`, bound `thisArg` is ignored, bound
    // arguments are prepended, and `newTarget` becomes the unwrapped target
    // unless a distinct `newTargetVal` was supplied (e.g. via `Reflect.construct`).
    if (ctorValue && ctorValue.boundCall) {
      const ub = unwrapBoundCall(ctorValue, null, effectiveArgs);
      if (ub.callee && ub.callee !== ctorValue) {
        const nextNewTarget = (newTargetVal && newTargetVal !== origCtorValue) ? newTargetVal : ub.callee;
        return await applyConstructCore(ctx, state, instr, ub.callee, ub.args, loc, nextNewTarget);
      }
    }
    if (ctorValue && ctorValue.kind === D.V.DISJUNCT && Array.isArray(ctorValue.variants) &&
        ctorValue.variants.some(v => v && v.boundCall)) {
      let outState = null;
      let outVal = null;
      for (let vi = 0; vi < ctorValue.variants.length; vi++) {
        const cv = ctorValue.variants[vi];
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        const st2 = await applyConstructCore(ctx, state, instr, cv, effectiveArgs, loc, newTargetVal);
        const v2 = D.getReg(st2, instr.dest);
        outState = outState ? D.joinStates(outState, st2, ctx.typeDB) : st2;
        outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
      }
      if (outState) {
        return D.setReg(outState, instr.dest, outVal || D.opaque([], 'Object', loc));
      }
      return D.setReg(state, instr.dest, D.opaque([], 'Object', loc));
    }
    const effectiveNewTarget = newTargetVal || origCtorValue;
    // Wave 12b: record every `new X(...)` as a call site too.
    // Consumers (fetch-trace, csp-derive) filter trace.calls
    // by callee name — `new WebSocket(...)`, `new Function(...)`,
    // etc. need to appear there alongside plain calls.
    // Synthesize a minimal instr shape so recordCallSite
    // produces a consistent record: the ctor's name goes into
    // `calleeName` (matching the legacy engine's flat-callable
    // view).
    const ctorBuiltin = TDB.builtinNameOf(ctx.typeDB, ctorValue);
    const newInstr = {
      _id: instr._id,
      calleeName: (instr.op === OP.NEW && instr.calleeName) ? instr.calleeName : ctorBuiltin,
      methodName: null,
      thisArg: null,
      args: instr.args,
      spreadAt: instr.spreadAt,
    };
    recordCallSite(ctx, newInstr, ctorValue, null, effectiveArgs, loc, state, true);
    recordStringLiteralArgs(ctx, newInstr, ctorValue, null, effectiveArgs, loc);
    // `new Function(…, body)` with a body that was not a literal.
    noteCodeFromData(ctx, ctorValue, effectiveArgs, loc);
  
    // Classify constructor sinks (`new Function("a", h)`, `new Worker(h)`, etc.).
    maybeEmitSinkFlowForCall(ctx, newInstr, null, effectiveArgs, loc, ctorValue, true);
  
    // Proxy `construct` trap (`new proxy(...args)`):
    if (ctorValue && ctorValue.kind === D.V.OBJECT && ctorValue.objId) {
      const pCell = D.overlayGet(state.heap, ctorValue.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, ctorValue, 'construct');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return D.setReg(state, instr.dest, D.bottom());
        }
        if (chain.revoked) state = markMayThrow(state);
        let outState = null;
        let outVal = null;
        for (const tr of chain.traps) {
          const argArr = allocArrayFromValues(ctx, state, instr, 'pc', effectiveArgs, effectiveArgs.length, loc);
          const r = await invokeCalleeValue(
            ctx, argArr.state, instr, tr.trap, tr.handler,
            [tr.target, argArr.ref, effectiveNewTarget], loc
          );
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
        for (const tgt of chain.targets) {
          const st2 = await applyConstructCore(ctx, state, instr, tgt, effectiveArgs, loc, effectiveNewTarget);
          const v2 = D.getReg(st2, instr.dest);
          outState = outState ? D.joinStates(outState, st2, ctx.typeDB) : st2;
          outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
        }
        if (outState) {
          return D.setReg(outState, instr.dest, outVal || D.opaque([], 'Object', loc));
        }
        return D.setReg(state, instr.dest, D.opaque([], 'Object', loc));
      }
    }

    // Builtin `new ArrayBuffer(byteLength)` / `new SharedArrayBuffer(byteLength)`.
    if (ctorBuiltin === 'ArrayBuffer' || ctorBuiltin === 'SharedArrayBuffer') {
      const lenArg = unwrapPromiseValue(effectiveArgs[0]);
      const byteLenVal = (lenArg && lenArg.kind === D.V.CONCRETE && typeof lenArg.value === 'number' && lenArg.value >= 0)
        ? D.withFormula(D.concrete(Math.trunc(lenArg.value), 'number', loc), SMT.mkConst(Math.trunc(lenArg.value)))
        : D.opaque([], 'Number', loc);
      const abId = siteObjId(ctx, state, instr, 'ab');
      const abCell = Object.freeze({
        kind: 'ArrayBuffer',
        fields: Object.freeze({ byteLength: byteLenVal }),
        typeName: ctorBuiltin,
        origin: loc,
      });
      state = writeHeapCell(state, abId, abCell);
      return D.setReg(state, instr.dest, D.objectRef(abId, ctorBuiltin, loc));
    }

    // Builtin TypedArrays (`new Uint8Array(...)`, `new Int32Array(...)`, etc.).
    if (ctorBuiltin && hasOwn(TYPED_ARRAY_BPE, ctorBuiltin)) {
      const bpe = TYPED_ARRAY_BPE[ctorBuiltin];
      const arg0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const taId = siteObjId(ctx, state, instr, 'ta');
      const fields = Object.create(null);
      const taMeta = Object.create(null);
      fields.BYTES_PER_ELEMENT = D.concrete(bpe, 'number', loc);
      let elemLen = null;
      let bufRef = null;
      let byteOffset = D.concrete(0, 'number', loc);
      let taLabels = D.EMPTY_LABELS;
      let taIds = [];
      if (!arg0 || (arg0.kind === D.V.CONCRETE && arg0.value === undefined)) {
        elemLen = 0;
      } else if (arg0.kind === D.V.CONCRETE && typeof arg0.value === 'number' &&
                 Number.isInteger(arg0.value) && arg0.value >= 0) {
        elemLen = arg0.value;
        taMeta.any = D.concrete(0, 'number', loc);
      } else if (arg0.kind === D.V.OBJECT && arg0.objId) {
        const ac = D.overlayGet(state.heap, arg0.objId);
        if (ac && (ac.kind === 'ArrayBuffer' || arg0.typeName === 'ArrayBuffer' || arg0.typeName === 'SharedArrayBuffer')) {
          bufRef = arg0;
          const offArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
          const lenArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
          const offNum = (offArg && offArg.kind === D.V.CONCRETE && typeof offArg.value === 'number') ? Math.trunc(offArg.value) : 0;
          byteOffset = D.concrete(offNum, 'number', loc);
          if (lenArg && lenArg.kind === D.V.CONCRETE && typeof lenArg.value === 'number') {
            elemLen = Math.trunc(lenArg.value);
          } else if (ac.fields && ac.fields.byteLength && ac.fields.byteLength.kind === D.V.CONCRETE && typeof ac.fields.byteLength.value === 'number') {
            elemLen = Math.max(0, Math.floor((ac.fields.byteLength.value - offNum) / bpe));
          }
          const acAny = D.cellMeta(ac, 'any');
          if (acAny) taMeta.any = acAny;
        } else if (ac && (isArrayCell(arg0, ac) || ac.kind === 'TypedArray')) {
          const info = inspectArrayCell(ac);
          let srcBackingAny = null;
          if (ac.kind === 'TypedArray' && ac.fields && ac.fields.buffer &&
              ac.fields.buffer.kind === D.V.OBJECT && ac.fields.buffer.objId) {
            const sbc = D.overlayGet(state.heap, ac.fields.buffer.objId);
            if (sbc && sbc.kind === 'ArrayBuffer') srcBackingAny = D.cellMeta(sbc, 'any') || null;
          }
          if (info.exactLen !== null) {
            elemLen = info.exactLen;
            for (let i = 0; i < info.exactLen; i++) {
              const ev = hasOwn(info.fields, String(i)) ? unwrapPromiseValue(info.fields[String(i)]) : D.concrete(0, 'number', loc);
              fields[String(i)] = (ev && ev.kind === D.V.CONCRETE && typeof ev.value === 'number')
                ? ev
                : (ev && ev.kind === D.V.CONCRETE ? D.concrete(Number(ev.value) || 0, 'number', loc, ev.labels) : (ev || D.concrete(0, 'number', loc)));
            }
          } else if (info.joinedElems) {
            taMeta.any = info.joinedElems;
          }
          if (srcBackingAny) {
            taMeta.any = taMeta.any ? D.join(taMeta.any, srcBackingAny) : srcBackingAny;
          }
          if (arg0.labels && arg0.labels.size > 0) taLabels = mergeLabelSets(taLabels, arg0.labels);
        }
      } else if (arg0.labels && arg0.labels.size > 0) {
        taLabels = mergeLabelSets(taLabels, arg0.labels);
        if (arg0.assumptionIds) taIds = arg0.assumptionIds.slice();
        taMeta.any = D.opaque(taIds, 'Number', loc, taLabels);
      }
      const lenVal = elemLen !== null
        ? D.withFormula(D.concrete(elemLen, 'number', loc), SMT.mkConst(elemLen))
        : D.opaque([], 'Number', loc);
      const byteLenVal = elemLen !== null
        ? D.withFormula(D.concrete(elemLen * bpe, 'number', loc), SMT.mkConst(elemLen * bpe))
        : D.opaque([], 'Number', loc);
      if (!bufRef) {
        let abAny = taMeta.any || null;
        for (const fk in fields) {
          if (!/^\d+$/.test(fk)) continue;
          const fv = fields[fk];
          if (fv && fv.labels && fv.labels.size > 0) {
            abAny = abAny ? D.join(abAny, fv) : fv;
          }
        }
        const abId = siteObjId(ctx, state, instr, 'tab');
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
        bufRef = D.objectRef(abId, 'ArrayBuffer', loc, taLabels);
      }
      fields.length = lenVal;
      fields.byteLength = byteLenVal;
      fields.byteOffset = byteOffset;
      fields.buffer = bufRef;
      const taCellObj = {
        kind: 'TypedArray',
        fields: Object.freeze(fields),
        typeName: ctorBuiltin,
        origin: loc,
      };
      if (Object.keys(taMeta).length > 0) taCellObj.meta = Object.freeze(taMeta);
      const taCell = Object.freeze(taCellObj);
      state = writeHeapCell(state, taId, taCell);
      let taRef = D.objectRef(taId, ctorBuiltin, loc, taLabels);
      if (taIds.length > 0) taRef = D.withAssumptionIds(taRef, taIds);
      return D.setReg(state, instr.dest, taRef);
    }

    // Builtin `new DataView(buffer, byteOffset?, byteLength?)`.
    if (ctorBuiltin === 'DataView') {
      const bufArg = unwrapPromiseValue(effectiveArgs[0]);
      const offArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const lenArg = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
      const offNum = (offArg && offArg.kind === D.V.CONCRETE && typeof offArg.value === 'number') ? Math.trunc(offArg.value) : 0;
      let byteLenVal = D.opaque([], 'Number', loc);
      if (lenArg && lenArg.kind === D.V.CONCRETE && typeof lenArg.value === 'number') {
        byteLenVal = D.concrete(Math.trunc(lenArg.value), 'number', loc);
      } else if (bufArg && bufArg.kind === D.V.OBJECT && bufArg.objId) {
        const bc = D.overlayGet(state.heap, bufArg.objId);
        if (bc && bc.fields && bc.fields.byteLength && bc.fields.byteLength.kind === D.V.CONCRETE) {
          byteLenVal = D.concrete(Math.max(0, bc.fields.byteLength.value - offNum), 'number', loc);
        }
      }
      const dvId = siteObjId(ctx, state, instr, 'dv');
      const dvCell = Object.freeze({
        kind: 'DataView',
        fields: Object.freeze({
          buffer: bufArg || D.opaque([], 'ArrayBuffer', loc),
          byteOffset: D.concrete(offNum, 'number', loc),
          byteLength: byteLenVal,
        }),
        typeName: 'DataView',
        origin: loc,
      });
      state = writeHeapCell(state, dvId, dvCell);
      return D.setReg(state, instr.dest, D.objectRef(dvId, 'DataView', loc, bufArg && bufArg.labels));
    }

    // Builtin `new Array(...)`.
    if (ctorBuiltin === 'Array') {
      if (effectiveArgs.length === 1 &&
          effectiveArgs[0] && effectiveArgs[0].kind === D.V.CONCRETE &&
          typeof effectiveArgs[0].value === 'number' &&
          Number.isInteger(effectiveArgs[0].value) && effectiveArgs[0].value >= 0) {
        const res = allocArrayFromValues(ctx, state, instr, 'na', [], effectiveArgs[0].value, loc);
        return D.setReg(res.state, instr.dest, res.ref);
      }
      const res = allocArrayFromValues(ctx, state, instr, 'na', effectiveArgs, effectiveArgs.length, loc);
      return D.setReg(res.state, instr.dest, res.ref);
    }
  
    // Builtin `new Map(entries?)` / `new WeakMap(entries?)`.
    if (ctorBuiltin === 'Map' || ctorBuiltin === 'WeakMap') {
      const kind = ctorBuiltin;
      const objId = siteObjId(ctx, state, instr, kind === 'Map' ? 'nm' : 'nwm');
      const entries = Object.create(null);
      const meta = Object.create(null);
      let maybeAbsent = null;
      const addEntry = (ek, ev, isMaybe) => {
        const slot = mapKeyForValue(ek);
        if (slot) {
          if (isMaybe) {
            entries[slot] = entries[slot] ? D.join(entries[slot], ev) : ev;
            if (!maybeAbsent) maybeAbsent = new Set();
            maybeAbsent.add(slot);
          } else {
            entries[slot] = ev;
            if (maybeAbsent) maybeAbsent.delete(slot);
          }
        } else {
          meta.any = meta.any ? D.join(meta.any, ev) : ev;
        }
        if (ek) meta.keys = meta.keys ? D.join(meta.keys, ek) : ek;
      };
      const absorbPairValue = (entry, isMaybe) => {
        if (!entry || entry.kind === D.V.BOTTOM) return;
        const pVars = D.disjunctVariants(entry);
        const multiP = isMaybe || pVars.length > 1;
        for (let pi = 0; pi < pVars.length; pi++) {
          let pv = pVars[pi];
          if (!pv || pv.kind !== D.V.OBJECT || !pv.objId) {
            const reached = collectReachableHeapTaint(state, [pv]);
            if (reached.labels.size > 0 || (pv && pv.kind !== D.V.CONCRETE)) {
              const unk = D.opaque(reached.chainIds, null, loc, reached.labels);
              meta.any = meta.any ? D.join(meta.any, unk) : unk;
            }
            continue;
          }
          let ec = D.overlayGet(state.heap, pv.objId);
          if (ec && ec.kind === 'Proxy') {
            const ch = resolveProxyChain(state, pv, null);
            if (ch.revoked) state = markMayThrow(state);
            const tMulti = multiP || ch.targets.length > 1;
            for (let ti = 0; ti < ch.targets.length; ti++) {
              const pt = ch.targets[ti];
              const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
              if (ptc && ptc.fields) {
                addEntry(ptc.fields['0'], ptc.fields['1'] || D.concrete(undefined, undefined, loc), tMulti);
              }
            }
            continue;
          }
          if (ec && ec.fields) {
            addEntry(ec.fields['0'], ec.fields['1'] || D.concrete(undefined, undefined, loc), multiP);
          }
        }
      };
      const initArg = unwrapPromiseValue(effectiveArgs[0]);
      const initVars = initArg ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      for (let vi = 0; vi < initVars.length; vi++) {
        const iv = initVars[vi];
        if (!iv || iv.kind === D.V.BOTTOM || (iv.kind === D.V.CONCRETE && iv.value == null)) continue;
        const web = collectWebPairEntries(ctx, state, iv, loc);
        if (web) {
          const wc = (iv.kind === D.V.OBJECT && iv.objId) ? D.overlayGet(state.heap, iv.objId) : null;
          for (let wi = 0; wi < web.entries.length; wi++) {
            const ent = web.entries[wi];
            const kName = (ent.key && ent.key.kind === D.V.CONCRETE && typeof ent.key.value === 'string') ? ent.key.value : null;
            const entMaybe = multiInit || !!(wc && kName && wc.maybeAbsentEntries && wc.maybeAbsentEntries.has(kName));
            addEntry(ent.key, ent.val, entMaybe);
          }
          if (web.hasTainted) {
            const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
            meta.any = meta.any ? D.join(meta.any, tv) : tv;
            meta.keys = meta.keys ? D.join(meta.keys, tv) : tv;
          }
          const wcAny = wc ? D.cellMeta(wc, 'any') : null;
          if (wcAny) meta.any = meta.any ? D.join(meta.any, wcAny) : wcAny;
          continue;
        }
        if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && ic.kind === 'Map') {
            if (ic.entries) {
              for (const k in ic.entries) {
                entries[k] = entries[k] ? D.join(entries[k], ic.entries[k]) : ic.entries[k];
                if (multiInit || (ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k))) {
                  if (!maybeAbsent) maybeAbsent = new Set();
                  maybeAbsent.add(k);
                }
              }
            }
            const icAny = D.cellMeta(ic, 'any');
            const icKeys = D.cellMeta(ic, 'keys');
            if (icAny) meta.any = meta.any ? D.join(meta.any, icAny) : icAny;
            if (icKeys) meta.keys = meta.keys ? D.join(meta.keys, icKeys) : icKeys;
          } else if (ic && isArrayCell(iv, ic) && ic.fields) {
            for (const k in ic.fields) {
              if (k === 'length' && ic.kind === 'Array') continue;
              const isMaybe = multiInit || !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
              absorbPairValue(ic.fields[k], isMaybe);
            }
            const arrAny = D.cellMeta(ic, 'any');
            if (arrAny) absorbPairValue(arrAny, true);
            if (D.cellMeta(ic, 'widened') || inspectArrayCell(ic).exactLen === null) {
              if (!meta.any) meta.any = D.opaque([], null, loc);
            }
          } else if (ic && (isSetCell(iv, ic) || isGeneratorCell(iv, ic))) {
            const se = collectSetElements(ic);
            for (let si = 0; si < se.items.length; si++) {
              absorbPairValue(se.items[si], multiInit || !se.exact);
            }
            if (!se.exact && !meta.any) meta.any = D.opaque([], null, loc);
          } else if (ic) {
            const customIt = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (customIt) {
              state = customIt.state;
              for (let ci = 0; ci < customIt.items.length; ci++) {
                absorbPairValue(customIt.items[ci], multiInit || !customIt.exact);
              }
              if (!customIt.exact && !meta.any) meta.any = D.opaque([], null, loc);
            } else if (ic.fields) {
              for (const k in ic.fields) {
                absorbPairValue(ic.fields[k], multiInit);
              }
            }
          }
        } else {
          const reached = collectReachableHeapTaint(state, [iv]);
          const unk = D.opaque(reached.chainIds, null, loc, reached.labels);
          meta.any = meta.any ? D.join(meta.any, unk) : unk;
        }
      }
      const fields = Object.create(null);
      if (kind === 'Map') {
        fields.size = computeMapSize(entries, meta.any || null, maybeAbsent, loc);
      }
      const cellObj = {
        kind, fields: Object.freeze(fields), typeName: kind, origin: loc,
      };
      if (Object.keys(entries).length > 0) cellObj.entries = Object.freeze(entries);
      if (Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
      if (maybeAbsent && maybeAbsent.size > 0) cellObj.maybeAbsentEntries = D.freezeSet(maybeAbsent);
      state = writeHeapCell(state, objId, Object.freeze(cellObj));
      return D.setReg(state, instr.dest, D.objectRef(objId, kind, loc));
    }
  
    // Builtin `new RegExp(pattern, flags?)` — fold concrete patterns/flags into a
    // concrete RegExp lattice value so `.test()`, `.exec()`, `.match()`, `.matchAll()`,
    // `.replace()`, and anchored validation/protocol guards work identically to literals.
    if (ctorBuiltin === 'RegExp') {
      const reVal = buildConcreteRegExpValue(effectiveArgs[0], effectiveArgs[1], loc);
      if (reVal) return D.setReg(state, instr.dest, reVal);
      const patArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete('(?:)', 'string', loc);
      const flgArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete('', 'string', loc);
      const reId = siteObjId(ctx, state, instr, 'nre');
      const reFields = Object.create(null);
      reFields.source = (patArg && patArg.kind !== D.V.BOTTOM &&
          !(patArg.kind === D.V.CONCRETE && patArg.value === undefined))
        ? patArg
        : D.concrete('(?:)', 'string', loc);
      const hasConcFlags = !flgArg || (flgArg.kind === D.V.CONCRETE && (flgArg.value === undefined || typeof flgArg.value === 'string'));
      const flgStr = hasConcFlags && flgArg && typeof flgArg.value === 'string' ? flgArg.value : '';
      reFields.flags = (flgArg && flgArg.kind !== D.V.BOTTOM &&
          !(flgArg.kind === D.V.CONCRETE && flgArg.value === undefined))
        ? flgArg
        : D.concrete('', 'string', loc);
      if (hasConcFlags) {
        reFields.global = D.concrete(flgStr.indexOf('g') !== -1, 'boolean', loc);
        reFields.ignoreCase = D.concrete(flgStr.indexOf('i') !== -1, 'boolean', loc);
        reFields.multiline = D.concrete(flgStr.indexOf('m') !== -1, 'boolean', loc);
        reFields.dotAll = D.concrete(flgStr.indexOf('s') !== -1, 'boolean', loc);
        reFields.unicode = D.concrete(flgStr.indexOf('u') !== -1, 'boolean', loc);
        reFields.unicodeSets = D.concrete(flgStr.indexOf('v') !== -1, 'boolean', loc);
        reFields.sticky = D.concrete(flgStr.indexOf('y') !== -1, 'boolean', loc);
        reFields.hasIndices = D.concrete(flgStr.indexOf('d') !== -1, 'boolean', loc);
      }
      reFields.lastIndex = D.concrete(0, 'number', loc);
      state = writeHeapCell(state, reId, Object.freeze({
        kind: 'RegExp',
        fields: Object.freeze(reFields),
        typeName: 'RegExp',
        origin: loc,
      }));
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      let reRef = D.objectRef(reId, 'RegExp', loc);
      if (reached.labels.size > 0) {
        reRef = D.withLabels(reRef, reached.labels);
        if (reached.chainIds.length > 0) reRef = D.withAssumptionIds(reRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, reRef);
    }
  
    // Builtin `new Set(iterable?)`.
    if (ctorBuiltin === 'Set') {
      const objId = siteObjId(ctx, state, instr, 'ns');
      const fields = Object.create(null);
      const entries = Object.create(null);
      const meta = Object.create(null);
      const initArg = unwrapPromiseValue(effectiveArgs[0]);
      let exact = true;
      const items = [];
      const web = collectWebPairEntries(ctx, state, initArg, loc);
      if (web) {
        for (let i = 0; i < web.entries.length; i++) {
          const pair = allocArrayFromValues(
            ctx, state, instr, 'swp' + i, [web.entries[i].key, web.entries[i].val], 2, loc
          );
          state = pair.state;
          items.push(pair.ref);
        }
        if (web.hasTainted) {
          exact = false;
          const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
          const pair = allocArrayFromValues(ctx, state, instr, 'swpt', [tv, tv], 2, loc);
          state = pair.state;
          meta.any = pair.ref;
        }
        const wc = (initArg && initArg.kind === D.V.OBJECT && initArg.objId)
          ? D.overlayGet(state.heap, initArg.objId) : null;
        if (wc && ((wc.maybeAbsentEntries && wc.maybeAbsentEntries.size > 0) || D.cellMeta(wc, 'any'))) {
          exact = false;
        }
      } else if (initArg && initArg.kind === D.V.OBJECT && initArg.objId) {
        const ic = D.overlayGet(state.heap, initArg.objId);
        if (isArrayCell(initArg, ic)) {
          const info = inspectArrayCell(ic);
          if (info.exactLen !== null && !(ic.maybeAbsentFields && ic.maybeAbsentFields.size > 0)) {
            for (let i = 0; i < info.exactLen; i++) {
              const el = hasOwn(info.fields, String(i))
                ? info.fields[String(i)]
                : D.concrete(undefined, undefined, loc);
              dedupPushSetItem(items, el, loc);
            }
          } else {
            exact = false;
            if (info.joinedElems) meta.any = info.joinedElems;
          }
        } else if (isSetCell(initArg, ic) || isGeneratorCell(initArg, ic)) {
          const se = collectSetElements(ic);
          exact = se.exact;
          for (let i = 0; i < se.items.length; i++) dedupPushSetItem(items, se.items[i], loc);
        } else if (isMapCell(initArg, ic)) {
          const me = collectMapEntries(ic, loc);
          if (me.hasDynamic || (ic.maybeAbsentEntries && ic.maybeAbsentEntries.size > 0)) exact = false;
          for (let i = 0; i < me.entries.length; i++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'smp' + i, [me.entries[i].key, me.entries[i].val], 2, loc
            );
            state = pair.state;
            items.push(pair.ref);
          }
        } else {
          const customIt = await materializeCustomIterable(ctx, state, instr, initArg, false, loc);
          if (customIt) {
            state = customIt.state;
            exact = customIt.exact;
            for (let i = 0; i < customIt.items.length; i++) dedupPushSetItem(items, customIt.items[i], loc);
          } else {
            exact = false;
            const reached = collectReachableHeapTaint(state, [initArg]);
            if (reached.labels.size > 0) {
              meta.any = D.opaque(reached.chainIds, null, loc, reached.labels);
            }
          }
        }
      } else if (initArg && initArg.kind === D.V.CONCRETE && typeof initArg.value === 'string') {
        for (const chStr of Array.from(initArg.value)) {
          let ch = D.concrete(chStr, 'string', loc, initArg.labels);
          if (initArg.assumptionIds) ch = D.withAssumptionIds(ch, initArg.assumptionIds);
          dedupPushSetItem(items, ch, loc);
        }
      } else if (initArg && initArg.kind !== D.V.BOTTOM && !(initArg.kind === D.V.CONCRETE && initArg.value == null)) {
        exact = false;
        const reached = collectReachableHeapTaint(state, [initArg]);
        if (reached.labels.size > 0) {
          meta.any = D.opaque(reached.chainIds, null, loc, reached.labels);
        }
      }
      for (let i = 0; i < items.length; i++) entries[String(i)] = items[i];
      if (!exact) meta.widened = D.concrete(true, 'boolean', loc);
      fields.size = computeSetSize(items, exact, loc);
      const cellObj = {
        kind: 'Set', fields: Object.freeze(fields), typeName: 'Set', origin: loc,
      };
      if (Object.keys(entries).length > 0) cellObj.entries = Object.freeze(entries);
      if (Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
      state = writeHeapCell(state, objId, Object.freeze(cellObj));
      return D.setReg(state, instr.dest, D.objectRef(objId, 'Set', loc));
    }

    // Builtin `new WeakSet(iterable?)`.
    if (ctorBuiltin === 'WeakSet') {
      const objId = siteObjId(ctx, state, instr, 'nws');
      const entries = Object.create(null);
      const meta = Object.create(null);
      let maybeAbsent = null;
      const isPrimWeakItem = (v) => !!(v && (
        v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
        (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) ||
        (v.kind === D.V.OPAQUE && (
          v.typeName === 'String' || v.typeName === 'Number' ||
          v.typeName === 'Boolean' || v.typeName === 'BigInt' ||
          (v.typeName === 'Symbol' && v.symbolName && v.symbolName.startsWith('for:'))
        ))
      ));
      let definiteThrow = false;
      const absorbWeakItem = (rawItem, isMaybe) => {
        const item = unwrapPromiseValue(rawItem);
        if (!item || item.kind === D.V.BOTTOM) return;
        const vars = D.disjunctVariants(item);
        const multiV = isMaybe || vars.length > 1;
        let allInvalid = vars.length > 0;
        for (let i = 0; i < vars.length; i++) {
          const v = vars[i];
          if (isPrimWeakItem(v)) {
            state = markMayThrow(state);
            continue;
          }
          allInvalid = false;
          const slot = weakKeyForValue(v);
          if (slot) {
            entries[slot] = D.concrete(true, 'boolean', loc);
            if (multiV) {
              if (!maybeAbsent) maybeAbsent = new Set();
              maybeAbsent.add(slot);
            }
          } else {
            meta.any = D.concrete(true, 'boolean', loc);
          }
        }
        if (allInvalid && !isMaybe) definiteThrow = true;
      };
      const initArg = unwrapPromiseValue(effectiveArgs[0]);
      if (initArg && initArg.kind === D.V.OBJECT && initArg.objId) {
        const ic = D.overlayGet(state.heap, initArg.objId);
        if (ic && isArrayCell(initArg, ic)) {
          const info = inspectArrayCell(ic);
          if (info.exactLen !== null) {
            for (let i = 0; i < info.exactLen; i++) {
              const k = String(i);
              const isMaybe = !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
              const ev = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
              absorbWeakItem(ev, isMaybe);
            }
          } else {
            meta.any = D.concrete(true, 'boolean', loc);
          }
        } else if (ic && (isSetCell(initArg, ic) || isGeneratorCell(initArg, ic))) {
          const se = collectSetElements(ic);
          for (let i = 0; i < se.items.length; i++) absorbWeakItem(se.items[i], !se.exact);
          if (!se.exact) meta.any = D.concrete(true, 'boolean', loc);
        } else if (ic) {
          const customIt = await materializeCustomIterable(ctx, state, instr, initArg, false, loc);
          if (customIt) {
            state = customIt.state;
            for (let i = 0; i < customIt.items.length; i++) absorbWeakItem(customIt.items[i], !customIt.exact);
            if (!customIt.exact) meta.any = D.concrete(true, 'boolean', loc);
          } else {
            meta.any = D.concrete(true, 'boolean', loc);
          }
        }
      } else if (initArg && initArg.kind !== D.V.BOTTOM && !(initArg.kind === D.V.CONCRETE && initArg.value == null)) {
        if (initArg.kind === D.V.CONCRETE && typeof initArg.value === 'string' && initArg.value.length > 0) {
          definiteThrow = true;
        } else {
          meta.any = D.concrete(true, 'boolean', loc);
        }
      }
      if (definiteThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      const cellObj = {
        kind: 'WeakSet', fields: Object.freeze(Object.create(null)), typeName: 'WeakSet', origin: loc,
      };
      if (Object.keys(entries).length > 0) cellObj.entries = Object.freeze(entries);
      if (Object.keys(meta).length > 0) cellObj.meta = Object.freeze(meta);
      if (maybeAbsent && maybeAbsent.size > 0) cellObj.maybeAbsentEntries = D.freezeSet(maybeAbsent);
      state = writeHeapCell(state, objId, Object.freeze(cellObj));
      return D.setReg(state, instr.dest, D.objectRef(objId, 'WeakSet', loc));
    }
  
    // Builtin `new Promise((resolve, reject) => ...)`.
    if (ctorBuiltin === 'Promise') {
      const execFn = effectiveArgs[0];
      // One box per allocation site (see "Promise boxes" in transfer.js):
      // the resolver functions are first-class and may be called long
      // after the executor returns, from any callback.
      const box = promiseBoxFor(ctx, siteObjId(ctx, state, instr, 'prom'));
      const { resolveFn, rejectFn } = promiseResolverValues(box, loc);
      if (execFn && execFn.kind !== D.V.BOTTOM) {
        const prevThrows = D.getThrows(state);
        const prevFlag = ctx._instrThrew;
        const callSt = D.clearThrows(state);
        ctx._instrThrew = false;
        const r = await invokeCalleeValue(
          ctx, callSt, instr, execFn,
          D.concrete(undefined, undefined, loc),
          [resolveFn, rejectFn], loc
        );
        const thrown = D.pendingThrown(r.state);
        ctx._instrThrew = prevFlag;
        state = D.withThrows(r.state, prevThrows);
        if (thrown && !box.value) {
          // An executor that throws rejects the promise.
          state = await settlePromiseBox(ctx, state, instr, box, true, thrown, loc);
        }
      }
      // The promise value points at the box, so a resolution that
      // happens later (timer, XHR handler, stored resolver) is seen by
      // every read of the promise. What is already known is also kept
      // on the value itself for the purely synchronous case.
      const known = (box.value || box.rejected)
        ? wrapPromiseValue(box.value, loc, box.rejected)
        : D.opaque([], 'Promise', loc);
      return D.setReg(state, instr.dest, withPromiseBox(known, box, loc));
    }
  
    // Builtin `new Blob(parts, options?)` / `new File(parts, name, options?)` —
    // track MIME type and concatenated content formula so `URL.createObjectURL(blob)`
    // suppresses false positives on inert downloads (`text/plain`, `text/csv`,
    // `application/json`, raster images) and synthesizes real HTML/JS payloads for
    // active `text/html` / `image/svg+xml` / `text/javascript` Blob XSS.
    if (ctorValue && (
        ctorValue.typeName === 'GlobalBlobCtor' || ctorValue.globalName === 'Blob' ||
        ctorValue.typeName === 'GlobalFileCtor' || ctorValue.globalName === 'File')) {
      const isFile = ctorValue.typeName === 'GlobalFileCtor' || ctorValue.globalName === 'File';
      const partsArg = unwrapPromiseValue(effectiveArgs[0]);
      const nameArg = isFile ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const optsArg = unwrapPromiseValue(effectiveArgs[isFile ? 2 : 1]);
      let mimeVal = D.concrete('', 'string', loc);
      let mimeKnown = true;
      if (optsArg && !(optsArg.kind === D.V.CONCRETE && optsArg.value == null)) {
        if (optsArg.kind === D.V.OBJECT && optsArg.objId) {
          const oc = D.overlayGet(state.heap, optsArg.objId);
          if (oc && oc.fields && oc.fields.type !== undefined) {
            const tvType = unwrapPromiseValue(oc.fields.type);
            if (tvType && tvType.kind === D.V.CONCRETE && tvType.value != null) {
              mimeVal = D.concrete(String(tvType.value).toLowerCase(), 'string', loc);
            } else if (tvType && tvType.kind === D.V.CONCRETE && tvType.value === undefined) {
              mimeVal = D.concrete('', 'string', loc);
            } else if (tvType && tvType.kind === D.V.ONE_OF && Array.isArray(tvType.values) && tvType.values.length > 0) {
              const norms = tvType.values.map(v => v == null ? '' : String(v).toLowerCase());
              mimeVal = D.oneOf(norms, 'string', loc);
            } else {
              mimeKnown = false;
            }
          }
        } else {
          mimeKnown = false;
        }
      }
      let contentVal = D.concrete('', 'string', loc);
      if (partsArg) {
        let builtFromArray = false;
        if (partsArg.kind === D.V.OBJECT && partsArg.objId) {
          const pc = D.overlayGet(state.heap, partsArg.objId);
          let partItems = null;
          let partsExact = false;
          if (pc && isArrayCell(partsArg, pc)) {
            const info = inspectArrayCell(pc);
            if (info.exactLen !== null && info.numKeys.length === info.exactLen) {
              partItems = [];
              for (let i = 0; i < info.exactLen; i++) partItems.push(info.fields[String(i)]);
              partsExact = true;
            }
          } else if (pc && (isSetCell(partsArg, pc) || isGeneratorCell(partsArg, pc))) {
            const se = collectSetElements(pc);
            partItems = se.items.slice();
            partsExact = se.exact;
          } else if (pc) {
            const customIt = await materializeCustomIterable(ctx, state, instr, partsArg, false, loc);
            if (customIt) {
              state = customIt.state;
              partItems = customIt.items.slice();
              partsExact = customIt.exact;
            }
          }
          if (partItems !== null) {
            let labels = D.EMPTY_LABELS;
            const chainIds = [];
            let curF = null;
            let allFormulas = partsExact;
            let allConcrete = partsExact;
            const cParts = [];
            for (let i = 0; i < partItems.length; i++) {
              let ev = unwrapPromiseValue(partItems[i]);
              if (!ev) continue;
              if (ev.kind === D.V.OBJECT && ev.objId) {
                const subBlob = D.overlayGet(state.heap, ev.objId);
                const subContent = subBlob && subBlob.kind === 'Blob' ? D.cellMeta(subBlob, 'blobContent') : null;
                if (subContent) {
                  ev = subContent;
                } else {
                  const subReached = collectReachableHeapTaint(state, [ev]);
                  if (subReached.labels.size > 0) labels = mergeLabelSets(labels, subReached.labels);
                  for (const id of subReached.chainIds) {
                    if (chainIds.indexOf(id) < 0) chainIds.push(id);
                  }
                }
              }
              if (ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
              if (ev.assumptionIds) {
                for (const id of ev.assumptionIds) {
                  if (chainIds.indexOf(id) < 0) chainIds.push(id);
                }
              }
              if (ev.kind === D.V.CONCRETE) {
                const s = String(ev.value);
                cParts.push(s);
                if (allFormulas) {
                  const sf = SMT.mkConst(s);
                  curF = curF ? SMT.mkConcat(curF, sf) : sf;
                }
              } else {
                allConcrete = false;
                const ef = extractValueFormula(ev);
                if (ef && ef.stringResult) {
                  curF = curF ? SMT.mkConcat(curF, ef) : ef;
                } else {
                  allFormulas = false;
                }
              }
            }
            if (allConcrete) {
              contentVal = D.concrete(cParts.join(''), 'string', loc, labels);
              if (chainIds.length > 0) contentVal = D.withAssumptionIds(contentVal, chainIds);
            } else {
              contentVal = D.opaque(chainIds, 'String', loc, labels);
              if (allFormulas && curF) contentVal = D.withFormula(contentVal, curF);
            }
            builtFromArray = true;
          }
        }
        if (!builtFromArray) {
          const reached = collectReachableHeapTaint(state, [partsArg]);
          contentVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        }
      }
      const blobId = siteObjId(ctx, state, instr, isFile ? 'nfile' : 'nblob');
      const bFields = Object.create(null);
      bFields.type = mimeKnown ? mimeVal : D.opaque([], 'String', loc);
      if (isFile && nameArg) bFields.name = nameArg;
      const bMeta = Object.freeze({
        blobContent: contentVal,
        blobMimeKnown: D.concrete(mimeKnown, 'boolean', loc),
      });
      state = writeHeapCell(state, blobId, Object.freeze({
        kind: 'Blob',
        fields: Object.freeze(bFields),
        meta: bMeta,
        typeName: isFile ? 'File' : 'Blob',
        origin: loc,
      }));
      let ref = D.objectRef(blobId, isFile ? 'File' : 'Blob', loc);
      if (contentVal.labels && contentVal.labels.size > 0) ref = D.withLabels(ref, contentVal.labels);
      if (contentVal.assumptionIds && contentVal.assumptionIds.length > 0) {
        ref = D.withAssumptionIds(ref, contentVal.assumptionIds);
      }
      return D.setReg(state, instr.dest, ref);
    }
  
    // Builtin `new URL(input, base?)` — live URL cell linked to its `searchParams`
    // cell so `u.searchParams.set('q', tainted)` propagates taint back to `u.href`,
    // `u.search`, and `u.toString()` without introducing false positives on safe URLs.
    if (ctorValue && (ctorValue.typeName === 'GlobalURLCtor' || ctorValue.globalName === 'URL')) {
      const urlArg = unwrapPromiseValue(effectiveArgs[0]);
      const baseArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const built = constructLiveUrl(ctx, state, instr, urlArg, baseArg, loc, false);
      return D.setReg(built.state, instr.dest, built.value);
    }
  
    // Builtin `new Request(input, init?)` — live Request cell storing `url`,
    // `method`, `headers`, and `body` so `req.url` works in JS and `fetch(req)`
    // resolves exact origins and metadata in fetch-trace and csp-derive.
    if (ctorValue && (ctorValue.typeName === 'GlobalRequestCtor' || ctorValue.globalName === 'Request')) {
      const inputArg = unwrapPromiseValue(effectiveArgs[0]);
      const initArg = unwrapPromiseValue(effectiveArgs[1]);
      const reqId = siteObjId(ctx, state, instr, 'nreq');
      const reqFields = Object.create(null);
      let baseUrl = null, baseMethod = null, baseHeaders = null, baseBody = null;
      const inputVars = inputArg ? D.disjunctVariants(inputArg) : [];
      for (let vi = 0; vi < inputVars.length; vi++) {
        const iv = inputVars[vi];
        let uv = iv;
        if (iv && iv.kind === D.V.OBJECT && iv.objId) {
          const c = D.overlayGet(state.heap, iv.objId);
          if (c && c.fields && (c.kind === 'Request' || iv.typeName === 'Request')) {
            uv = c.fields.url || D.opaque([], 'String', loc);
            if (c.fields.method) baseMethod = baseMethod ? D.join(baseMethod, c.fields.method) : c.fields.method;
            if (c.fields.headers) baseHeaders = baseHeaders ? D.join(baseHeaders, c.fields.headers) : c.fields.headers;
            if (c.fields.body) baseBody = baseBody ? D.join(baseBody, c.fields.body) : c.fields.body;
          } else if (c && c.fields && (c.kind === 'URL' || iv.typeName === 'URL') && c.fields.href) {
            uv = c.fields.href;
          }
        }
        if (uv && uv.kind !== D.V.BOTTOM) baseUrl = baseUrl ? D.join(baseUrl, uv) : uv;
      }
      reqFields.url = baseUrl || D.opaque([], 'String', loc);
      reqFields.method = baseMethod || D.concrete('GET', 'string', loc);
      if (baseHeaders) reqFields.headers = baseHeaders;
      if (baseBody) reqFields.body = baseBody;
      const isDefVal = (v) => !!(v && v.kind !== D.V.BOTTOM &&
        !(v.kind === D.V.CONCRETE && v.value === undefined));
      if (initArg && initArg.kind !== D.V.BOTTOM) {
        const ivs = D.disjunctVariants(initArg);
        let initMethod = null, initHeaders = null, initBody = null;
        for (let i = 0; i < ivs.length; i++) {
          const iv = ivs[i];
          if (iv && iv.kind === D.V.OBJECT && iv.objId) {
            const ic = D.overlayGet(state.heap, iv.objId);
            if (ic && ic.fields) {
              const mv = isDefVal(ic.fields.method) ? ic.fields.method : reqFields.method;
              initMethod = initMethod ? D.join(initMethod, mv) : mv;
              if (isDefVal(ic.fields.headers)) {
                initHeaders = initHeaders ? D.join(initHeaders, ic.fields.headers) : ic.fields.headers;
              } else if (baseHeaders) {
                initHeaders = initHeaders ? D.join(initHeaders, baseHeaders) : baseHeaders;
              }
              if (isDefVal(ic.fields.body)) {
                initBody = initBody ? D.join(initBody, ic.fields.body) : ic.fields.body;
              } else if (baseBody) {
                initBody = initBody ? D.join(initBody, baseBody) : baseBody;
              }
            }
          }
        }
        if (initMethod) reqFields.method = initMethod;
        if (initHeaders) reqFields.headers = initHeaders;
        if (initBody) reqFields.body = initBody;
      }
      const reqCell = Object.freeze({
        kind: 'Request',
        fields: Object.freeze(reqFields),
        typeName: 'Request',
        origin: loc,
      });
      state = writeHeapCell(state, reqId, reqCell);
      const reached = collectReachableHeapTaint(state, initArg ? [inputArg, initArg] : [inputArg]);
      let reqRef = D.objectRef(reqId, 'Request', loc);
      if (reached.labels.size > 0) {
        reqRef = D.withLabels(reqRef, reached.labels);
        if (reached.chainIds.length > 0) reqRef = D.withAssumptionIds(reqRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, reqRef);
    }

    // Builtin `new Response(body?, init?)` — live Response cell storing `body`,
    // `status`, `statusText`, `ok`, and `headers` so `res.text()/json()/blob()`
    // preserve exact constructor body taint (and avoid spurious `network` taint
    // on constant strings) while `fetch()`'s opaque Response retains `network`.
    if (ctorValue && (ctorValue.typeName === 'GlobalResponseCtor' || ctorValue.globalName === 'Response')) {
      const bodyArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const initArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const resId = siteObjId(ctx, state, instr, 'nres');
      const resFields = Object.create(null);
      const isDefVal = (v) => !!(v && v.kind !== D.V.BOTTOM &&
        !(v.kind === D.V.CONCRETE && (v.value === undefined || v.value === null)));
      if (isDefVal(bodyArg)) resFields.body = bodyArg;
      let statusVal = null;
      let statusTextVal = null;
      let headersVal = null;
      if (initArg && initArg.kind !== D.V.BOTTOM) {
        const ivs = D.disjunctVariants(initArg);
        for (let i = 0; i < ivs.length; i++) {
          const iv = ivs[i];
          if (iv && iv.kind === D.V.OBJECT && iv.objId) {
            const ic = D.overlayGet(state.heap, iv.objId);
            if (ic && ic.fields) {
              const st = isDefVal(ic.fields.status) ? ic.fields.status : D.concrete(200, 'number', loc);
              const stt = isDefVal(ic.fields.statusText) ? ic.fields.statusText : D.concrete('', 'string', loc);
              statusVal = statusVal ? D.join(statusVal, st) : st;
              statusTextVal = statusTextVal ? D.join(statusTextVal, stt) : stt;
              if (isDefVal(ic.fields.headers)) {
                headersVal = headersVal ? D.join(headersVal, ic.fields.headers) : ic.fields.headers;
              }
            }
          }
        }
      }
      resFields.status = statusVal || D.concrete(200, 'number', loc);
      resFields.statusText = statusTextVal || D.concrete('', 'string', loc);
      if (headersVal) resFields.headers = headersVal;
      resFields.ok = (resFields.status.kind === D.V.CONCRETE && typeof resFields.status.value === 'number')
        ? D.withFormula(D.concrete(resFields.status.value >= 200 && resFields.status.value < 300, 'boolean', loc),
            SMT.mkConst(resFields.status.value >= 200 && resFields.status.value < 300))
        : D.opaque([], 'Boolean', loc);
      resFields.redirected = D.concrete(false, 'boolean', loc);
      resFields.bodyUsed = D.concrete(false, 'boolean', loc);
      state = writeHeapCell(state, resId, Object.freeze({
        kind: 'Response',
        fields: Object.freeze(resFields),
        typeName: 'Response',
        origin: loc,
      }));
      const reached = collectReachableHeapTaint(state, initArg ? [bodyArg, initArg] : [bodyArg]);
      let resRef = D.objectRef(resId, 'Response', loc);
      if (reached.labels.size > 0) {
        resRef = D.withLabels(resRef, reached.labels);
        if (reached.chainIds.length > 0) resRef = D.withAssumptionIds(resRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, resRef);
    }

    // Builtin `new AbortController()` — live AbortController paired with its
    // live AbortSignal cell so `ac.abort(reason)` updates `ac.signal.aborted`
    // and `ac.signal.reason`.
    if (ctorValue && (ctorValue.typeName === 'GlobalAbortControllerCtor' || ctorValue.globalName === 'AbortController')) {
      const sigId = siteObjId(ctx, state, instr, 'asig');
      const sigFields = Object.create(null);
      sigFields.aborted = D.concrete(false, 'boolean', loc);
      sigFields.reason = D.concrete(undefined, undefined, loc);
      state = writeHeapCell(state, sigId, Object.freeze({
        kind: 'AbortSignal',
        fields: Object.freeze(sigFields),
        typeName: 'AbortSignal',
        origin: loc,
      }));
      const sigRef = D.objectRef(sigId, 'AbortSignal', loc);
      const acId = siteObjId(ctx, state, instr, 'actl');
      const acFields = Object.create(null);
      acFields.signal = sigRef;
      state = writeHeapCell(state, acId, Object.freeze({
        kind: 'AbortController',
        fields: Object.freeze(acFields),
        typeName: 'AbortController',
        origin: loc,
      }));
      return D.setReg(state, instr.dest, D.objectRef(acId, 'AbortController', loc));
    }
  
    // Builtin `new Proxy(target, handler)` — live Proxy cell forwarding
    // property/index reads and writes through `handler.get`/`handler.set` traps
    // or directly to `target`.
    if (ctorBuiltin === 'Proxy') {
      const pTarget = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
      const pHandler = unwrapPromiseValue(effectiveArgs[1]) || D.concrete(undefined, undefined, loc);
      const proxyId = siteObjId(ctx, state, instr, 'pxy');
      const pMeta = Object.freeze({
        proxyTarget: pTarget,
        proxyHandler: pHandler,
      });
      const pType = (pTarget && pTarget.typeName) || null;
      const pCell = Object.freeze({
        kind: 'Proxy',
        fields: Object.freeze(Object.create(null)),
        meta: pMeta,
        typeName: pType,
        origin: loc,
      });
      state = writeHeapCell(state, proxyId, pCell);
      let pRef = D.objectRef(proxyId, pType, loc);
      if (pTarget && pTarget.labels && pTarget.labels.size > 0) {
        pRef = D.withLabels(pRef, pTarget.labels);
        if (pTarget.assumptionIds) pRef = D.withAssumptionIds(pRef, pTarget.assumptionIds);
      }
      return D.setReg(state, instr.dest, pRef);
    }
  
    // Builtin `new Error(msg, { cause })` / `TypeError` / `AggregateError`.
    if (ctorBuiltin && ERROR_CTORS.has(ctorBuiltin)) {
      const errRes = buildErrorObject(ctx, state, instr, ctorBuiltin, effectiveArgs, loc);
      return D.setReg(errRes.state, instr.dest, errRes.value);
    }
  
    // Builtin `new WeakRef(target)` — live cell exposing `deref() -> target`.
    if (ctorBuiltin === 'WeakRef') {
      const target = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
      const refId = siteObjId(ctx, state, instr, 'wref');
      const wCell = Object.freeze({
        kind: 'WeakRef',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ weakTarget: target }),
        typeName: 'WeakRef',
        origin: loc,
      });
      state = writeHeapCell(state, refId, wCell);
      let wRef = D.objectRef(refId, 'WeakRef', loc);
      const reached = collectReachableHeapTaint(state, [target]);
      if (reached.labels.size > 0) {
        wRef = D.withLabels(wRef, reached.labels);
        if (reached.chainIds.length > 0) wRef = D.withAssumptionIds(wRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, wRef);
    }
  
    // Builtin `new CustomEvent(type, { detail })` / `new Event(type)`.
    if (ctorBuiltin === 'CustomEvent' || ctorBuiltin === 'Event') {
      const evCtorName = ctorBuiltin;
      const typeArg = unwrapPromiseValue(effectiveArgs[0]) || D.concrete('', 'string', loc);
      const initArg = unwrapPromiseValue(effectiveArgs[1]);
      const evFields = Object.create(null);
      evFields.type = typeArg;
      if (evCtorName === 'CustomEvent') {
        let detailVal = null;
        if (initArg && initArg.kind !== D.V.BOTTOM) {
          for (const iv of D.disjunctVariants(initArg)) {
            if (iv && iv.kind === D.V.OBJECT && iv.objId) {
              const ic = D.overlayGet(state.heap, iv.objId);
              if (ic && ic.fields && ic.fields.detail !== undefined) {
                detailVal = detailVal ? D.join(detailVal, ic.fields.detail) : ic.fields.detail;
              }
            }
          }
        }
        evFields.detail = detailVal || D.concrete(null, 'null', loc);
      }
      const evId = siteObjId(ctx, state, instr, 'cev');
      const evCell = Object.freeze({
        kind: 'Event',
        fields: Object.freeze(evFields),
        typeName: evCtorName,
        origin: loc,
      });
      state = writeHeapCell(state, evId, evCell);
      let evRef = D.objectRef(evId, evCtorName, loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        evRef = D.withLabels(evRef, reached.labels);
        if (reached.chainIds.length > 0) evRef = D.withAssumptionIds(evRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, evRef);
    }
  
    // Builtin `new Headers(init?)` — live case-insensitive header store.
    if (ctorValue && (ctorValue.typeName === 'GlobalHeadersCtor' || ctorValue.globalName === 'Headers')) {
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const hId = siteObjId(ctx, state, instr, 'nhdr');
      const hEntries = Object.create(null);
      const lowerToSlot = Object.create(null);
      const hMeta = Object.create(null);
      const hMaybeAbsent = new Set();
      let initTainted = false;
      const initVars = (initArg && initArg.kind !== D.V.BOTTOM &&
          !(initArg.kind === D.V.CONCRETE && (initArg.value === undefined || initArg.value === null)))
        ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      const addHeaderEntry = (rawKey, vVal, isMaybeAbsent) => {
        const lk = rawKey.toLowerCase();
        const existingSlot = lowerToSlot[lk] || null;
        const slot = existingSlot || rawKey;
        if (!existingSlot) lowerToSlot[lk] = slot;
        if (existingSlot && hEntries[existingSlot]) {
          const prev = hEntries[existingSlot];
          if (!multiInit && !isMaybeAbsent && !hMaybeAbsent.has(existingSlot) &&
              prev.kind === D.V.CONCRETE && typeof prev.value === 'string' &&
              vVal && vVal.kind === D.V.CONCRETE && typeof vVal.value === 'string') {
            hEntries[existingSlot] = D.concrete(prev.value + ', ' + vVal.value, 'string', loc,
              mergeLabelSets(prev.labels, vVal.labels));
          } else {
            hEntries[existingSlot] = D.join(prev, vVal);
          }
        } else {
          hEntries[slot] = vVal;
          if (multiInit || isMaybeAbsent) hMaybeAbsent.add(slot);
        }
      };
      const addPairItem = async (entry) => {
        if (!entry || entry.kind !== D.V.OBJECT || !entry.objId) return;
        const ec = D.overlayGet(state.heap, entry.objId);
        let kVal = null;
        let vVal = null;
        if (ec && ec.kind === 'Proxy') {
          const pm = await materializeCustomIterable(ctx, state, instr, entry, false, loc);
          if (pm) {
            state = pm.state;
            if (pm.exact && pm.items.length >= 2) { kVal = pm.items[0]; vVal = pm.items[1]; }
            else if (pm.items.length > 0) { vVal = pm.items[0]; }
          }
        } else if (ec && ec.fields) {
          kVal = ec.fields['0'];
          vVal = ec.fields['1'];
        }
        vVal = vVal || D.concrete('', 'string', loc);
        if (kVal && kVal.kind === D.V.CONCRETE && kVal.value != null) {
          addHeaderEntry(String(kVal.value), vVal, false);
        } else {
          hMeta.any = hMeta.any ? D.join(hMeta.any, vVal) : vVal;
        }
      };
      for (const iv of initVars) {
        if (!iv || iv.kind === D.V.BOTTOM ||
            (iv.kind === D.V.CONCRETE && (iv.value === undefined || iv.value === null))) {
          continue;
        }
        if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && ic.kind === 'Headers') {
            if (D.cellMeta(ic, 'tainted')) initTainted = true;
            const icAny = D.cellMeta(ic, 'any');
            if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
            if (ic.entries) {
              for (const k in ic.entries) {
                const ma = !!(ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k));
                addHeaderEntry(k, ic.entries[k], ma);
              }
            }
          } else if (ic && isArrayCell(iv, ic) && ic.fields) {
            const icAny = D.cellMeta(ic, 'any') || D.cellMeta(ic, 'opaqueSource');
            if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
            for (const idx in ic.fields) {
              if (!/^\d+$/.test(idx)) continue;
              await addPairItem(ic.fields[idx]);
            }
          } else {
            const cust = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (cust) {
              state = cust.state;
              for (let ci = 0; ci < cust.items.length; ci++) {
                await addPairItem(cust.items[ci]);
              }
            } else if (ic && ic.fields) {
              const icAny = D.cellMeta(ic, 'any');
              const icOpaque = D.cellMeta(ic, 'opaqueSource');
              const icComputed = D.cellMeta(ic, 'computedWrite');
              if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
              if (icOpaque) hMeta.any = hMeta.any ? D.join(hMeta.any, icOpaque) : icOpaque;
              if (icComputed) hMeta.any = hMeta.any ? D.join(hMeta.any, icComputed) : icComputed;
              if (D.cellMeta(ic, 'widened') && !hMeta.any) {
                hMeta.any = D.opaque([], 'String', loc);
              }
              for (const k in ic.fields) {
                if (ic.nonEnum && ic.nonEnum.has(k)) continue;
                const ma = !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
                addHeaderEntry(k, ic.fields[k], ma);
              }
            } else {
              initTainted = true;
            }
          }
        } else {
          initTainted = true;
        }
      }
      if (initTainted) {
        hMeta.tainted = D.concrete(true, 'boolean', loc);
      }
      const hCellObj = {
        kind: 'Headers',
        fields: Object.freeze(Object.create(null)),
        typeName: 'Headers',
        origin: loc,
      };
      if (Object.keys(hEntries).length > 0) hCellObj.entries = Object.freeze(hEntries);
      if (Object.keys(hMeta).length > 0) hCellObj.meta = Object.freeze(hMeta);
      if (hMaybeAbsent.size > 0) hCellObj.maybeAbsentEntries = D.freezeSet(hMaybeAbsent);
      state = writeHeapCell(state, hId, Object.freeze(hCellObj));
      let hRef = D.objectRef(hId, 'Headers', loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        hRef = D.withLabels(hRef, reached.labels);
        if (reached.chainIds.length > 0) hRef = D.withAssumptionIds(hRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, hRef);
    }
  
    // Builtin `new FormData(form?)` — empty safe store for 0-arg `new FormData()`,
    // form-tainted store when initialized from a DOM `<form>` element.
    if (ctorValue && (ctorValue.typeName === 'GlobalFormDataCtor' || ctorValue.globalName === 'FormData')) {
      const formArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const fdId = siteObjId(ctx, state, instr, 'nfd');
      const hasFormArg = !!(formArg && formArg.kind !== D.V.BOTTOM &&
        !(formArg.kind === D.V.CONCRETE && (formArg.value === undefined || formArg.value === null)));
      const fdCellObj = {
        kind: 'FormData',
        fields: Object.freeze(Object.create(null)),
        typeName: 'FormData',
        origin: loc,
      };
      if (hasFormArg) {
        fdCellObj.meta = Object.freeze({ tainted: D.concrete(true, 'boolean', loc) });
      }
      state = writeHeapCell(state, fdId, Object.freeze(fdCellObj));
      let fdRef = D.objectRef(fdId, 'FormData', loc);
      if (hasFormArg) {
        const reached = collectReachableHeapTaint(state, [formArg]);
        const labels = mergeLabelSets(reached.labels, D.freezeSet(['postMessage']));
        fdRef = D.withLabels(fdRef, labels);
        if (reached.chainIds.length > 0) fdRef = D.withAssumptionIds(fdRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, fdRef);
    }
  
    // Builtin `new URLSearchParams(init?)` — live heap cell supporting exact
    // concrete string / object / pair-array initialization and `.set()`/`.delete()`
    // overrides alongside tainted `location.search` query-param attribution.
    if (ctorValue && (ctorValue.typeName === 'GlobalURLSearchParamsCtor' || ctorValue.globalName === 'URLSearchParams')) {
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const spId = siteObjId(ctx, state, instr, 'nusp');
      const spEntries = Object.create(null);
      const spMeta = Object.create(null);
      const spMaybeAbsent = new Set();
      let initTainted = false;
      let sizeExact = true;
      let pairCount = 0;
      let hasDupKeys = false;
      const initVars = initArg ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      if (multiInit) sizeExact = false;
      const recordEntry = (slot, vVal, isMaybeAbsent) => {
        pairCount++;
        if (hasOwn(spEntries, slot)) {
          hasDupKeys = true;
          spEntries[slot] = D.join(spEntries[slot], vVal);
        } else {
          spEntries[slot] = vVal;
          if (multiInit || isMaybeAbsent) spMaybeAbsent.add(slot);
        }
      };
      const addSpPairItem = async (entry) => {
        if (!entry || entry.kind !== D.V.OBJECT || !entry.objId) { sizeExact = false; return; }
        const ec = D.overlayGet(state.heap, entry.objId);
        let kVal = null;
        let vVal = null;
        if (ec && ec.kind === 'Proxy') {
          const pm = await materializeCustomIterable(ctx, state, instr, entry, false, loc);
          if (pm) {
            state = pm.state;
            if (pm.exact && pm.items.length >= 2) { kVal = pm.items[0]; vVal = pm.items[1]; }
            else { sizeExact = false; if (pm.items.length > 0) vVal = pm.items[0]; }
          } else {
            sizeExact = false;
          }
        } else if (ec && ec.fields) {
          kVal = ec.fields['0'];
          vVal = ec.fields['1'];
        } else {
          sizeExact = false;
        }
        vVal = vVal || D.concrete('', 'string', loc);
        if (kVal && kVal.kind === D.V.CONCRETE && kVal.value != null) {
          recordEntry(String(kVal.value), vVal, false);
        } else {
          sizeExact = false;
          spMeta.any = spMeta.any ? D.join(spMeta.any, vVal) : vVal;
        }
      };
      for (let ivi = 0; ivi < initVars.length; ivi++) {
        const iv = initVars[ivi];
        if (!iv || iv.kind === D.V.BOTTOM ||
            (iv.kind === D.V.CONCRETE && (iv.value === undefined || iv.value === null))) {
          continue;
        }
        if (iv.kind === D.V.CONCRETE && typeof iv.value === 'string') {
          const parsedSp = new URLSearchParams(iv.value);
          for (const pair of parsedSp) {
            const slot = pair[0];
            let v = D.concrete(pair[1], 'string', loc, iv.labels);
            if (iv.assumptionIds && iv.assumptionIds.length > 0) {
              v = D.withAssumptionIds(v, iv.assumptionIds);
            }
            recordEntry(slot, v, false);
          }
        } else if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && ic.kind === 'URLSearchParams') {
            if (D.cellMeta(ic, 'tainted')) { initTainted = true; sizeExact = false; }
            if (D.cellMeta(ic, 'dupKeys')) hasDupKeys = true;
            const icAny = D.cellMeta(ic, 'any');
            if (icAny) { spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny; sizeExact = false; }
            const icSize = ic.fields && ic.fields.size;
            if (icSize && icSize.kind === D.V.CONCRETE && typeof icSize.value === 'number') {
              pairCount += icSize.value;
            } else {
              sizeExact = false;
            }
            if (ic.entries) {
              for (const k in ic.entries) {
                const ma = !!(ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k));
                if (ma) { spMaybeAbsent.add(k); sizeExact = false; }
                spEntries[k] = spEntries[k] ? D.join(spEntries[k], ic.entries[k]) : ic.entries[k];
                if (multiInit) spMaybeAbsent.add(k);
              }
            }
          } else if (ic && isArrayCell(iv, ic)) {
            const info = inspectArrayCell(ic);
            const icAny = D.cellMeta(ic, 'any') || D.cellMeta(ic, 'opaqueSource');
            if (info.exactLen === null || info.numKeys.length !== info.exactLen || icAny) {
              sizeExact = false;
              if (icAny) spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny;
            }
            for (const k in info.fields) {
              if (k === 'length') continue;
              await addSpPairItem(info.fields[k]);
            }
          } else {
            const cust = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (cust) {
              state = cust.state;
              if (!cust.exact) sizeExact = false;
              for (let ci = 0; ci < cust.items.length; ci++) {
                await addSpPairItem(cust.items[ci]);
              }
            } else if (ic && ic.fields) {
              const icAny = D.cellMeta(ic, 'any');
              const icOpaque = D.cellMeta(ic, 'opaqueSource');
              const icComputed = D.cellMeta(ic, 'computedWrite');
              if (icAny) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny;
              }
              if (icOpaque) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icOpaque) : icOpaque;
              }
              if (icComputed) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icComputed) : icComputed;
              }
              if (D.cellMeta(ic, 'widened')) {
                sizeExact = false;
                if (!spMeta.any) spMeta.any = D.opaque([], 'String', loc);
              }
              for (const k in ic.fields) {
                if (ic.nonEnum && ic.nonEnum.has(k)) continue;
                const ma = !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
                if (ma) sizeExact = false;
                recordEntry(k, ic.fields[k], ma);
              }
            } else {
              initTainted = true;
              sizeExact = false;
            }
          }
        } else {
          initTainted = true;
          sizeExact = false;
        }
      }
      if (initTainted) {
        spMeta.tainted = D.concrete(true, 'boolean', loc);
      }
      if (hasDupKeys) {
        spMeta.dupKeys = D.concrete(true, 'boolean', loc);
      }
      const spFields = Object.create(null);
      spFields.size = sizeExact
        ? D.withFormula(D.concrete(pairCount, 'number', loc), SMT.mkConst(pairCount))
        : D.interval(0, Infinity, loc, undefined, true);
      const spCellObj = {
        kind: 'URLSearchParams',
        fields: Object.freeze(spFields),
        typeName: 'URLSearchParams',
        origin: loc,
      };
      if (Object.keys(spEntries).length > 0) spCellObj.entries = Object.freeze(spEntries);
      if (Object.keys(spMeta).length > 0) spCellObj.meta = Object.freeze(spMeta);
      if (spMaybeAbsent.size > 0) spCellObj.maybeAbsentEntries = D.freezeSet(spMaybeAbsent);
      state = writeHeapCell(state, spId, Object.freeze(spCellObj));
      let spRef = D.objectRef(spId, 'URLSearchParams', loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        spRef = D.withLabels(spRef, reached.labels);
        if (reached.chainIds.length > 0) spRef = D.withAssumptionIds(spRef, reached.chainIds);
      }
      return D.setReg(state, instr.dest, spRef);
    }
  
    // Builtin `new XMLHttpRequest()` — unique live cell so `open`,
    // `setRequestHeader`, and `send` correlate per-instance via `thisArg.objId`.
    if (ctorValue && (ctorValue.typeName === 'GlobalXMLHttpRequestCtor' || ctorValue.globalName === 'XMLHttpRequest')) {
      const xhrId = siteObjId(ctx, state, instr, 'nxhr');
      const xhrCell = Object.freeze({
        kind: 'XMLHttpRequest',
        fields: Object.freeze(Object.create(null)),
        typeName: 'XMLHttpRequest',
        origin: loc,
      });
      state = writeHeapCell(state, xhrId, xhrCell);
      const xhrRef = D.withLabels(
        D.objectRef(xhrId, 'XMLHttpRequest', loc),
        D.freezeSet(['network'])
      );
      return D.setReg(state, instr.dest, xhrRef);
    }
  
    // Builtin `new MessageChannel()` — allocates linked `port1` and `port2` cells
    // so `port1.postMessage(x)` delivers directly to `port2.onmessage` / listeners.
    if (ctorValue && (ctorValue.typeName === 'GlobalMessageChannelCtor' || ctorValue.globalName === 'MessageChannel')) {
      const mcId = siteObjId(ctx, state, instr, 'nmc');
      const p1Id = siteObjId(ctx, state, instr, 'mp1');
      const p2Id = siteObjId(ctx, state, instr, 'mp2');
      const p1Cell = Object.freeze({
        kind: 'MessagePort',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ peerPort: D.concrete(p2Id, 'string', loc) }),
        typeName: 'MessagePort',
        origin: loc,
      });
      const p2Cell = Object.freeze({
        kind: 'MessagePort',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ peerPort: D.concrete(p1Id, 'string', loc) }),
        typeName: 'MessagePort',
        origin: loc,
      });
      state = writeHeapCell(state, p1Id, p1Cell);
      state = writeHeapCell(state, p2Id, p2Cell);
      const mcCell = Object.freeze({
        kind: 'MessageChannel',
        fields: Object.freeze({
          port1: D.objectRef(p1Id, 'MessagePort', loc),
          port2: D.objectRef(p2Id, 'MessagePort', loc),
        }),
        typeName: 'MessageChannel',
        origin: loc,
      });
      state = writeHeapCell(state, mcId, mcCell);
      return D.setReg(state, instr.dest, D.objectRef(mcId, 'MessageChannel', loc));
    }
  
    // Builtin `new BroadcastChannel(name)` — live cell keyed by channel name so
    // `tx.postMessage(x)` delivers to peer `BroadcastChannel(name)` instances.
    if (ctorValue && (ctorValue.typeName === 'GlobalBroadcastChannelCtor' || ctorValue.globalName === 'BroadcastChannel')) {
      const nameArg = unwrapPromiseValue(effectiveArgs[0]) || D.concrete('', 'string', loc);
      const bcId = siteObjId(ctx, state, instr, 'nbc');
      const bcFields = Object.create(null);
      bcFields.name = nameArg;
      const bcCell = Object.freeze({
        kind: 'BroadcastChannel',
        fields: Object.freeze(bcFields),
        meta: Object.freeze({ channelName: nameArg }),
        typeName: 'BroadcastChannel',
        origin: loc,
      });
      state = writeHeapCell(state, bcId, bcCell);
      return D.setReg(state, instr.dest, D.objectRef(bcId, 'BroadcastChannel', loc));
    }
  
    // Class objects: when a class is lowered via ClassDeclaration,
    // the class name is bound to a heap-allocated object with
    // `meta.ctor` pointing at the real constructor closure.
    // If extends is present, the class object also has
    // `meta.parent` pointing at the parent class object.
    //
    // When the ctor value is a class ObjectRef, we collect the
    // ctor chain by walking `meta.parent` from root to leaf so the
    // parent's constructor body runs before the child's (matching
    // JS's `super()` semantics: the parent initialises its
    // instance fields first, then the child overrides/adds its
    // own).
    const classCtorValue = ctorValue;
    const extractClassChain = (clsVal) => {
      if (!clsVal || clsVal.kind !== D.V.OBJECT || !clsVal.objId) return null;
      const cell = D.overlayGet(state.heap, clsVal.objId);
      const cellCtor = D.cellMeta(cell, 'ctor');
      if (!cell || !cellCtor) return null;
      const typeLabel = (clsVal.typeName && clsVal.typeName.startsWith('class:'))
        ? clsVal.typeName.slice('class:'.length) : null;
      const cells = [];
      const ids = [];
      let cur = clsVal;
      const seen = new Set();
      while (cur && cur.kind === D.V.OBJECT && !seen.has(cur.objId)) {
        seen.add(cur.objId);
        const c = D.overlayGet(state.heap, cur.objId);
        if (!c || !D.cellMeta(c, 'ctor')) break;
        cells.unshift(c);
        ids.unshift(cur.objId);
        cur = D.cellMeta(c, 'parent') || null;
      }
      return { cellCtor, typeLabel, cells, ids, baseTail: cur };
    };
    let classTypeName = null;
    let ctorClassChainCells = null; // constructor class cells ordered root-first (private slots & super chain)
    let ctorChain = null;           // ctors to invoke ordered root-first
    let builtinBaseCtor = null;     // built-in the chain's root class extends (`class Q extends Array`)
    let chainHasExplicitSuper = false;
    const ctorClassInfo = extractClassChain(ctorValue);
    if (ctorClassInfo) {
      classTypeName = ctorClassInfo.typeLabel;
      ctorClassChainCells = ctorClassInfo.cells;
      const cur = ctorClassInfo.baseTail;
      if (cur && cur.kind !== D.V.BOTTOM && !(cur.kind === D.V.CONCRETE && cur.value == null) &&
          TDB.builtinNameOf(ctx.typeDB, cur)) {
        builtinBaseCtor = cur;
      }
      // Build ctorChain walking leaf-to-root, stopping as soon as a
      // constructor contains an explicit `super(...)` call (which will
      // invoke its parent constructor directly with the exact args).
      ctorChain = [];
      for (let i = ctorClassChainCells.length - 1; i >= 0; i--) {
        const cv = D.cellMeta(ctorClassChainCells[i], 'ctor');
        ctorChain.unshift(cv);
        const cfn = (cv && cv.kind === D.V.CLOSURE && cv.functionId)
          ? ctx.module.functions.find(f => f.id === cv.functionId)
          : null;
        if (cfn && cfn.hasExplicitSuper) { chainHasExplicitSuper = true; break; }
      }
      ctorValue = ctorClassInfo.cellCtor;
    }
    // ECMA-262 §10.2.2: prototype & classChain (`instanceof`, prototype methods)
    // come from `newTarget` (`Reflect.construct(A, args, B)` -> `B.prototype`),
    // while constructor execution and private fields come from `target` (`A`).
    const protoOwner = effectiveNewTarget || classCtorValue;
    const protoClassInfo = (protoOwner === classCtorValue)
      ? ctorClassInfo
      : extractClassChain(protoOwner);
    const classChainCells = protoClassInfo ? protoClassInfo.cells : null;
    const classChainIds = protoClassInfo ? protoClassInfo.ids : null;
    if (protoOwner !== classCtorValue) {
      classTypeName = protoClassInfo ? protoClassInfo.typeLabel : null;
    }
  
    const chainEntries = [];
    if (ctorChain) {
      for (const cv of ctorChain) {
        let fn = null;
        if (cv && cv.kind === D.V.CLOSURE && cv.functionId) {
          fn = ctx.module.functions.find(f => f.id === cv.functionId);
        }
        if (fn && fn.cfg) chainEntries.push({ fn, closure: cv });
      }
    } else {
      let calleeFn = null;
      if (ctorValue && ctorValue.kind === D.V.CLOSURE && ctorValue.functionId) {
        calleeFn = ctx.module.functions.find(f => f.id === ctorValue.functionId);
      } else if (
        instr.calleeName &&
        (!ctorValue || ctorValue.kind === D.V.BOTTOM ||
         (ctorValue.kind === D.V.OPAQUE && !ctorValue.typeName))
      ) {
        calleeFn = resolveUserFunctionByName(ctx, instr.calleeName);
      }
      if (calleeFn && calleeFn.cfg) chainEntries.push({ fn: calleeFn, closure: ctorValue });
    }
  
    if (chainEntries.length === 0) {
      const ctorVariants = ctorValue ? D.disjunctVariants(ctorValue) : [null];
      const tdbValues = [];
      let tdbState = state;
      for (const cv of ctorVariants) {
        const r = resolveCallReturnViaDB(ctx, tdbState, newInstr, null, effectiveArgs, loc, cv, true);
        if (r) {
          tdbState = applyCallWrites(ctx, tdbState, null, effectiveArgs, r.desc, loc);
          tdbValues.push(r.value);
        }
      }
      if (tdbValues.length > 0) {
        const outVal = tdbValues.length === 1 ? tdbValues[0] : D.disjunct(tdbValues, loc);
        return D.setReg(tdbState, instr.dest, outVal);
      }
    }
  
    let typeName = classTypeName || ctorTypeName(ctx, protoOwner || ctorValue, instr);
    // Avoid colliding a user constructor's inferred name (e.g. `new lib.Request()`)
    // with a built-in Web API TypeDB interface (`Request`, `Response`, `Event`).
    if (chainEntries.length > 0 && !classTypeName && typeName &&
        ctx.typeDB && ctx.typeDB.types && hasOwn(ctx.typeDB.types, typeName)) {
      typeName = 'Object';
    }
    const objId = siteObjId(ctx, state, instr, 'n');
    let thisRef = D.objectRef(objId, typeName, loc);
    // `new X(tainted)` where X is not analysable: the arguments have
    // left the analysed code. The instance keeps their labels, and the
    // hand-off is recorded as a taint escape.
    if (chainEntries.length === 0 && !classTypeName &&
        (!ctorValue || ctorValue.kind === D.V.TOP || ctorValue.kind === D.V.BOTTOM ||
         (ctorValue.kind === D.V.OPAQUE && (!ctorValue.typeName || !hasOwn(ctx.typeDB.types || {}, ctorValue.typeName))))) {
      const reachedArgs = collectReachableHeapTaint(state, effectiveArgs);
      if (reachedArgs.labels.size > 0) {
        const a = ctx.assumptions.raise(
          REASONS.OPAQUE_CALL,
          'construction with an unresolved or unanalysed constructor — the instance conservatively inherits all argument labels',
          loc,
          { chain: reachedArgs.chainIds.length > 0 ? reachedArgs.chainIds : undefined }
        );
        recordCallTaintEscapes(ctx, state, newInstr, loc, ctorValue, null, effectiveArgs,
          unresolvedCalleeReason(ctx, ctorValue), a.id);
        thisRef = D.withAssumptionIds(D.withLabels(thisRef, reachedArgs.labels), reachedArgs.chainIds.concat([a.id]));
      }
    }
    const existedBefore = !!D.overlayGet(state.heap, objId);
    let newState = initHeapCell(state, objId, typeName);

    // Link `[[Prototype]]` (`cell.proto` / `cell.protos`) on instances of user
    // constructors (`new Foo()` -> `Foo.prototype`, honoring reassigned or
    // disjunctive `Foo.prototype = p`, and `Reflect.construct(Ctor, args, NewTarget)`
    // -> `NewTarget.prototype` per ECMA-262 §10.2.2).
    if (protoOwner) {
      const protoSet = new Set();
      let sawProtoOwner = false;
      for (const pov of D.disjunctVariants(protoOwner)) {
        if (pov && pov.kind === D.V.CLOSURE && pov.fnCell) {
          sawProtoOwner = true;
          const fnCell = D.overlayGet(newState.heap, pov.fnCell);
          const customProto = fnCell && fnCell.fields && fnCell.fields.prototype;
          let added = false;
          if (customProto) {
            for (const pv of D.disjunctVariants(customProto)) {
              if (pv && pv.kind === D.V.OBJECT && pv.objId) { protoSet.add(pv.objId); added = true; }
              else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) { protoSet.add(null); added = true; }
              else { protoSet.add(pov.fnCell + ':proto'); added = true; }
            }
          }
          if (!added) protoSet.add(pov.fnCell + ':proto');
        } else if (pov && pov.kind === D.V.OBJECT && pov.objId) {
          const pc = D.overlayGet(newState.heap, pov.objId);
          const customProto = pc && pc.fields && pc.fields.prototype;
          let added = false;
          if (customProto) {
            sawProtoOwner = true;
            for (const pv of D.disjunctVariants(customProto)) {
              if (pv && pv.kind === D.V.OBJECT && pv.objId) { protoSet.add(pv.objId); added = true; }
              else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) { protoSet.add(null); added = true; }
            }
          }
          if (!added && pc && D.cellMeta(pc, 'ctor')) {
            sawProtoOwner = true;
            protoSet.add(pov.objId + ':proto');
          }
        }
      }
      if (sawProtoOwner && protoSet.size > 0) {
        const instCell0 = D.overlayGet(newState.heap, objId);
        if (instCell0) {
          const nextInst = Object.assign({}, instCell0);
          D.applyProtoSet(nextInst, protoSet, false);
          newState = replaceHeapCell(newState, objId, Object.freeze(nextInst), existedBefore);
        }
      }
    }
  
    // Install prototype methods, accessors, and symbols from `newTarget`'s
    // class chain (root-to-leaf) and private methods/accessors from `target`'s
    // class chain so `Reflect.construct(A, args, B)` exposes `B.prototype` and
    // `instanceof B` while running `A`'s constructor and private slots.
    if ((classChainCells && classChainCells.length > 0) ||
        (ctorClassChainCells && ctorClassChainCells.length > 0)) {
      const instCell = D.overlayGet(newState.heap, objId);
      if (instCell) {
        const publicProtoPairs = [
          ['protoFields', 'fields', true],
          ['protoGetters', 'getters', true],
          ['protoSetters', 'setters', true],
          ['protoSymbols', 'symbols', false],
          ['protoSymbolGetters', 'symbolGetters', false],
          ['protoSymbolSetters', 'symbolSetters', false],
        ];
        const privateProtoPairs = [
          ['protoPrivates', 'privates', false],
          ['protoPrivateGetters', 'privateGetters', false],
          ['protoPrivateSetters', 'privateSetters', false],
        ];
        const mapUpdates = Object.create(null);
        let anyMapUpdate = false;
        let protoNonEnum = null;
        const applyPairs = (cellsList, pairs) => {
          if (!cellsList) return;
          for (const clsCell of cellsList) {
            if (!clsCell) continue;
            for (let pi = 0; pi < pairs.length; pi++) {
              const [srcMap, dstMap, markNonEnum] = pairs[pi];
              const src = clsCell[srcMap];
              if (!src) continue;
              if (!mapUpdates[dstMap]) mapUpdates[dstMap] = Object.create(null);
              for (const mName in src) {
                mapUpdates[dstMap][mName] = src[mName];
                anyMapUpdate = true;
                if (markNonEnum) {
                  if (!protoNonEnum) protoNonEnum = new Set(instCell.nonEnum || []);
                  protoNonEnum.add(mName);
                }
                // Subclass method overrides parent getter/setter and vice versa.
                if (dstMap === 'fields') {
                  if (!mapUpdates.getters) mapUpdates.getters = Object.create(null);
                  if (!mapUpdates.setters) mapUpdates.setters = Object.create(null);
                  mapUpdates.getters[mName] = undefined;
                  mapUpdates.setters[mName] = undefined;
                } else if (dstMap === 'getters' || dstMap === 'setters') {
                  if (!mapUpdates.fields) mapUpdates.fields = Object.create(null);
                  mapUpdates.fields[mName] = undefined;
                }
              }
            }
          }
        };
        applyPairs(classChainCells, publicProtoPairs);
        applyPairs(ctorClassChainCells, privateProtoPairs);
        if (anyMapUpdate || (classChainIds && classChainIds.length > 0)) {
          const extra = {};
          if (protoNonEnum && protoNonEnum.size > 0) extra.nonEnum = D.freezeSet(protoNonEnum);
          if (classChainIds && classChainIds.length > 0) extra.classChain = Object.freeze(classChainIds);
          const updatedCell = D.cellPatchMaps(instCell, anyMapUpdate ? mapUpdates : null, extra);
          newState = replaceHeapCell(newState, objId, updatedCell, existedBefore);
        }
      }
    }
  
    // The chain ends in a built-in and no constructor calls `super(…)`
    // itself: the implicit constructors forward the `new` arguments to
    // it. (An explicit `super(…)` reaches the built-in from applyCall.)
    if (builtinBaseCtor && !chainHasExplicitSuper) {
      newState = await adoptBuiltinInstance(ctx, newState, instr, thisRef, builtinBaseCtor, effectiveArgs, loc);
    }

    const mergedLiveSlots = buildMergedLiveSlots(ctx, state, instr);
  
    let lastExitState = null;
    let lastFn = null;
    for (const entry of chainEntries) {
      const fn = entry.fn;
      const closure = entry.closure;
      if (!ctx._invokedFns) ctx._invokedFns = new Set();
      ctx._invokedFns.add(fn.id);
      let calleeInit = D.createStateSharingHeap(newState);
      const closureCaptures = (closure && closure.captures) || fn.captures || [];
      for (const cap of closureCaptures) {
        if (!cap || cap.innerReg == null) continue;
        const val = resolveCaptureValue(ctx, state, instr, cap);
        if (val) {
          calleeInit = D.setReg(calleeInit, cap.innerReg, val);
        }
      }
      if (fn.selfReg != null && closure) {
        calleeInit = D.setReg(calleeInit, fn.selfReg, closure);
      }
      if (fn.thisReg != null) {
        calleeInit = D.setReg(calleeInit, fn.thisReg, thisRef);
      }
      if (fn.newTargetReg != null) {
        calleeInit = D.setReg(calleeInit, fn.newTargetReg, effectiveNewTarget || D.concrete(undefined, undefined, loc));
      }
      const restIdx = fn.restParamIndex != null ? fn.restParamIndex : -1;
      const normalParamCount = restIdx >= 0 ? restIdx : fn.params.length;
      for (let i = 0; i < normalParamCount && i < fn.params.length; i++) {
        const paramReg = fn.params[i];
        const argValue = effectiveArgs[i] || D.concrete(undefined, undefined, loc);
        calleeInit = D.setReg(calleeInit, paramReg, argValue);
      }
      if (restIdx >= 0 && restIdx < fn.params.length) {
        const restParamReg = fn.params[restIdx];
        const tailArgs = effectiveArgs.slice(restIdx);
        const restObj = allocRestArray(ctx, newState, instr, tailArgs, loc);
        calleeInit = writeHeapCell(calleeInit, restObj.objId, restObj.cell);
        calleeInit = D.setReg(calleeInit, restParamReg, restObj.ref);
      }
      // Compute fingerprint AFTER binding params and captures into calleeInit!
      const ctorArgsFp = buildArgsFingerprint(fn, calleeInit, closureCaptures, thisRef);
      const ctorFrame = { funcId: fn.id, argsFp: ctorArgsFp, callSiteId: instr._id };
      if (D.callStackContains(newState, ctorFrame)) continue;
      const ctorCallerPath = ctx.currentPath || null;
      if (ctorCallerPath) calleeInit = D.withPath(calleeInit, ctorCallerPath);
      calleeInit = D.pushCallStack(calleeInit, ctorFrame);
  
      const savedFrame = pushFrameEnv(ctx, {
        _currentThisValue: thisRef,
        _currentNewTarget: effectiveNewTarget || D.concrete(undefined, undefined, loc),
        _liveSlots: mergedLiveSlots,
        _currentEffectiveArgs: effectiveArgs,
        _frameArgsIds: null,
      });
      let calleeResult;
      try {
        const analyse = getAnalyseFunction(ctx);
        calleeResult = await analyse(ctx.module, fn, calleeInit, ctx);
      } finally {
        popFrameEnv(ctx, savedFrame);
      }
      if (calleeResult && calleeResult.exitState) {
        newState = D.withHeap(newState, calleeResult.exitState.heap);
        lastExitState = calleeResult.exitState;
        lastFn = fn;
      }
      if (calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM) {
        if (calleeResult.thrownHeap) {
          newState = D.withHeap(newState, calleeResult.thrownHeap);
        }
        if (calleeResult.alwaysThrows) {
          newState = markDefiniteThrow(ctx, newState, calleeResult.thrownValue, loc);
          return D.setReg(newState, instr.dest, D.bottom());
        }
        newState = D.addPendingThrown(newState, calleeResult.thrownValue);
      } else if (calleeResult && calleeResult.mayThrow) {
        newState = markMayThrow(newState);
      }
    }
  
    // JS `new` semantics: if the constructor explicitly returns a
    // non-primitive object / closure, that return value replaces `this`.
    let resultVal = thisRef;
    if (lastFn && lastExitState && lastFn.returns && lastFn.returns.length > 0) {
      let nonPrimRet = null;
      let hasPrimRet = false;
      for (const retReg of lastFn.returns) {
        const v = D.getReg(lastExitState, retReg);
        if (!v || v.kind === D.V.BOTTOM) continue;
        for (const variant of D.disjunctVariants(v)) {
          if (!variant || variant.kind === D.V.BOTTOM) continue;
          if (variant.kind === D.V.OBJECT || variant.kind === D.V.CLOSURE) {
            nonPrimRet = nonPrimRet ? D.join(nonPrimRet, variant) : variant;
          } else {
            hasPrimRet = true;
          }
        }
      }
      if (nonPrimRet) {
        resultVal = hasPrimRet ? D.join(thisRef, nonPrimRet) : nonPrimRet;
      }
    }
    return D.setReg(newState, instr.dest, resultVal);
  }

  // expandSpreadArgs — expand SpreadElement positions in a call's
  // argument list into positional arguments, invoking ECMAScript iteration
  // (`materializeCustomIterable`) for custom iterables and Proxies.
  async function expandSpreadArgs(ctx, state, instr, argValues, spreadAt, loc) {
    if (!spreadAt || spreadAt.length === 0) return { state, args: argValues };
    const out = [];
    const spreadSet = new Set(spreadAt);
    for (let i = 0; i < argValues.length; i++) {
      if (!spreadSet.has(i)) {
        out.push(argValues[i]);
        continue;
      }
      const src = unwrapPromiseValue(argValues[i]);
      if (src && src.kind === D.V.CONCRETE && typeof src.value === 'string') {
        for (let j = 0; j < src.value.length; j++) {
          let ch = D.concrete(src.value[j], 'string', loc, src.labels);
          if (src.assumptionIds) ch = D.withAssumptionIds(ch, src.assumptionIds);
          if (src.sanitizedFor) ch = D.withSanitizedFor(ch, src.sanitizedFor);
          out.push(ch);
        }
        continue;
      }
      if (src && src.kind === D.V.OBJECT && src.objId) {
        const cell = D.overlayGet(state.heap, src.objId);
        if (cell && (isSetCell(src, cell) || isGeneratorCell(src, cell))) {
          const se = collectSetElements(cell);
          for (let j = 0; j < se.items.length; j++) out.push(se.items[j]);
          continue;
        }
        if (cell && isMapCell(src, cell)) {
          const me = collectMapEntries(cell, loc);
          for (let j = 0; j < me.entries.length; j++) {
            const pair = allocArrayFromValues(ctx, state, instr, 'spmp' + j, [me.entries[j].key, me.entries[j].val], 2, loc);
            state = pair.state;
            out.push(pair.ref);
          }
          continue;
        }
        if (cell && (isArrayCell(src, cell) || cell.kind === 'Arguments') && cell.fields) {
          const info = inspectArrayCell(cell);
          if (info.exactLen !== null) {
            for (let j = 0; j < info.exactLen; j++) {
              const elem = hasOwn(info.fields, String(j)) ? info.fields[String(j)] : null;
              out.push(elem || D.concrete(undefined, undefined, loc));
            }
            continue;
          }
          if (info.joinedElems) {
            out.push(info.joinedElems);
            continue;
          }
        }
        if (cell) {
          const customIt = await materializeCustomIterable(ctx, state, instr, src, false, loc);
          if (customIt) {
            state = customIt.state;
            for (let j = 0; j < customIt.items.length; j++) out.push(customIt.items[j]);
            continue;
          }
          if (cell.fields) {
            const info = inspectArrayCell(cell);
            if (info.exactLen !== null) {
              for (let j = 0; j < info.exactLen; j++) {
                const elem = hasOwn(info.fields, String(j)) ? info.fields[String(j)] : null;
                out.push(elem || D.concrete(undefined, undefined, loc));
              }
              continue;
            }
            if (info.joinedElems) {
              out.push(info.joinedElems);
              continue;
            }
          }
        }
      }
      if (src && src.kind === D.V.DISJUNCT) {
        const cells = [];
        let sharedLen = null;
        let allExact = true;
        for (const v of src.variants) {
          if (!v || v.kind !== D.V.OBJECT || !v.objId) { allExact = false; break; }
          const c = D.overlayGet(state.heap, v.objId);
          if (!c || (!isArrayCell(v, c) && c.kind !== 'Arguments') || !c.fields) { allExact = false; break; }
          const info = inspectArrayCell(c);
          if (info.exactLen === null) { allExact = false; break; }
          if (sharedLen === null) sharedLen = info.exactLen;
          else if (sharedLen !== info.exactLen) { allExact = false; break; }
          cells.push(info);
        }
        if (allExact && sharedLen !== null && cells.length > 0) {
          for (let j = 0; j < sharedLen; j++) {
            let joined = null;
            for (const ci of cells) {
              const elem = hasOwn(ci.fields, String(j)) ? ci.fields[String(j)] : D.concrete(undefined, undefined, loc);
              joined = joined ? D.join(joined, elem) : elem;
            }
            out.push(joined || D.concrete(undefined, undefined, loc));
          }
          continue;
        }
      }
      const reached = collectReachableHeapTaint(state, src ? [src] : []);
      out.push(D.opaque(reached.chainIds, null, loc, reached.labels));
    }
    return { state, args: out };
  }

  // allocRestArray — create an Array-shaped heap cell keyed by call site.
  function allocRestArray(ctx, state, instr, values, loc) {
    const objId = siteObjId(ctx, state, instr, 'r');
    const fields = Object.create(null);
    for (let i = 0; i < values.length; i++) {
      fields[String(i)] = values[i];
    }
    fields.length = D.concrete(values.length, 'number', loc);
    const cell = Object.freeze({
      kind: 'Array',
      fields: Object.freeze(fields),
      typeName: 'Array',
      origin: loc,
    });
    const ref = D.objectRef(objId, 'Array', loc);
    return { objId, cell, ref };
  }

  // Recover a TypeDB type name for a `new Ctor(args)` call. First
  // try the IR's `calleeName` hint (bare-identifier ctors like
  // `new Foo(...)`). Fall back to the ctor value's typeName.
  function ctorTypeName(ctx, ctorValue, instr) {
    if (instr.calleeName) return instr.calleeName;
    if (ctorValue && ctorValue.typeName) return ctorValue.typeName;
    return null;
  }

  // adoptBuiltinInstance — make `thisRef` (an instance of a user class
  // whose chain ends in a built-in: `class Q extends Array`,
  // `class HttpError extends Error`) BE that built-in: construct the
  // built-in with `args` exactly as `new Base(...args)` would, then
  // give the instance its cell kind and fields — `length` and elements
  // of an Array, the entries of a Map, an Error's `message` — under
  // the class members already installed on it. The cell records
  // `builtinBase` so member lookup falls through to the built-in's
  // methods. Called once per construction: from `new` when every
  // constructor in the chain is implicit, from the root class's
  // `super(…)` call otherwise.
  async function adoptBuiltinInstance(ctx, state, instr, thisRef, builtinCtor, args, loc) {
    if (!thisRef || thisRef.kind !== D.V.OBJECT || !thisRef.objId) return state;
    const baseName = TDB.builtinNameOf(ctx.typeDB, builtinCtor);
    if (!baseName) return state;
    const tmpReg = '%builtinBase:' + thisRef.objId;
    const synth = {
      op: OP.NEW, _id: String(instr && instr._id) + ':bb', dest: tmpReg, ctor: null, args: [],
      spreadAt: null, calleeName: null,
    };
    let st = await applyConstructCore(ctx, state, synth, builtinCtor, args || [], loc);
    const base = D.getReg(st, tmpReg);
    st = D.setReg(st, tmpReg, D.bottom());
    const thisCell = D.overlayGet(st.heap, thisRef.objId);
    if (!thisCell) return st;
    let merged = null;
    if (base && base.kind === D.V.OBJECT && base.objId && base.objId !== thisRef.objId) {
      const bc = D.overlayGet(st.heap, base.objId);
      if (bc) {
        merged = Object.assign({}, bc, { builtinBase: baseName });
        for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
          const mName = D.CELL_VALUE_MAPS[mi];
          if (bc[mName] || thisCell[mName]) {
            merged[mName] = Object.freeze(Object.assign(Object.create(null), bc[mName] || null, thisCell[mName] || null));
          }
        }
        for (const k of ['nonEnum', 'classChain', 'proto']) {
          if (thisCell[k] !== undefined) merged[k] = thisCell[k];
        }
      }
    }
    if (!merged) merged = Object.assign({}, thisCell, { builtinBase: baseName });
    return replaceHeapCell(st, thisRef.objId, Object.freeze(merged), false);
  }

  return {
    buildErrorObject,
    applyNew,
    applyConstructCore,
    adoptBuiltinInstance,
    expandSpreadArgs,
    allocRestArray,
    ctorTypeName,
  };
}

module.exports = { createConstruct };
