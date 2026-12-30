// transfer/construct.js — `new` / user class & closure constructor execution,
// constructor summary caching, spread argument expansion & builtin dispatch.
// Wired via TransferRegistry in src/transfer.js (zero circular requires).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const TDB = require('../typedb.js');
const { REASONS } = require('../assumptions.js');
const {
  getFunctionById, markEscapedArgsValue, noteObjectAllocation,
  stateRegsMentionObjId, valueMentionsObjId, cellMentionsObjId, isObjIdDeadGarbage,
  frameMatchesAllocObjId,
} = require('./primitives.js');
const { checkBudget, profilerRecordOpaqueCall } = require('../pipeline/context.js');
const { protoCellStaysInJsonClosure, valueStaysInJsonClosure } = require('./props/json-closure.js');
const { createSpreadArgs, withSpreadTail, getSpreadTail } = require('./construct/spread-args.js');
const { createCtorChain } = require('./construct/ctor-chain.js');
const { tryRolloverRecencyId } = require('./interproc/recency-fold.js');

function createConstruct(deps) {
  const {
    hasOwn, unwrapPromiseValue, collectReachableHeapTaint, instrLoc,
    resolveUserFunctionByName, buildMergedLiveSlots,
    recordCallSite, recordStringLiteralArgs, maybeEmitSinkFlowForCall, resolveCallReturnViaDB, applyCallWrites,
    invokeCalleeValue, unwrapBoundCall,
    allocArrayFromValues, siteObjId, markMayThrow, markDefiniteThrow, resolveProxyChain,
    recordCallTaintEscapes, unresolvedCalleeReason, isNonCallableValue, replaceHeapCell, writeHeapCell,
    initHeapCell, noteCodeFromData, tryCompileDynamicFunction, coerceObjectToPrimitive, applyOpaqueCallArgEffects,
    constructEsBuiltin, constructWebBuiltin, resolveCallableTargets, walkCallback,
  } = deps;
  const { expandSpreadArgs, allocRestArray } = createSpreadArgs(deps);
  const { executeCtorChain } = createCtorChain(deps, { allocRestArray });

  async function applyNew(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const ctorValue = unwrapPromiseValue(D.getReg(state, instr.ctor));
    const rawArgValues = instr.args.map(r => D.getReg(state, r));
    const spreadRes = await expandSpreadArgs(ctx, state, instr, rawArgValues, instr.spreadAt, loc);
    state = spreadRes.state;
    if (spreadRes.threw) return D.setReg(state, instr.dest, D.bottom());
    const effectiveArgs = spreadRes.args;
    const res = await applyConstructValue(ctx, state, instr, ctorValue, effectiveArgs, loc);
    return D.setReg(res.state, instr.dest, res.value);
  }

  // ECMA-262 §7.2.4 (`IsConstructor`): built-in methods (`BOUND_METHOD`),
  // arrow/async/generator functions, `Function.prototype`, non-callable values,
  // and non-constructible Global* intrinsics (Math, JSON, Reflect, Atomics,
  // Symbol, BigInt, parseInt, ...) do not implement `[[Construct]]`.
  function isDefinitelyNonConstructor(ctx, state, v, depth) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if ((depth || 0) > 8) return false;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
      let any = false;
      for (let i = 0; i < v.variants.length; i++) {
        const x = v.variants[i];
        if (!x || x.kind === D.V.BOTTOM) continue;
        any = true;
        if (!isDefinitelyNonConstructor(ctx, state, x, (depth || 0) + 1)) return false;
      }
      return any;
    }
    if (v.boundCall) {
      const ub = unwrapBoundCall(v, null, []);
      if (ub && ub.callee && ub.callee !== v) {
        return isDefinitelyNonConstructor(ctx, state, ub.callee, (depth || 0) + 1);
      }
      return false;
    }
    if (isNonCallableValue(state, v)) return true;
    if (v.kind === D.V.BOUND_METHOD) return true;
    if (v.kind === D.V.OBJECT && v.objId) {
      if (v.objId === 'builtin:Function.prototype') return true;
      const c = D.overlayGet(state.heap, v.objId);
      if (c && c.kind === 'Proxy') {
        const tgt = D.cellMeta(c, 'proxyTarget');
        return !!(tgt && isDefinitelyNonConstructor(ctx, state, tgt, (depth || 0) + 1));
      }
    }
    if (v.kind === D.V.CLOSURE && v.functionId) {
      const fn = getFunctionById(ctx.module, v.functionId);
      if (fn && (fn.isArrow || fn.isAsync || fn.isGenerator)) return true;
      return false;
    }
    if (v.kind === D.V.OPAQUE && typeof v.typeName === 'string' && v.typeName.startsWith('Global') &&
        !(v.typeNames && v.typeNames.size > 1) && ctx.typeDB && ctx.typeDB.types) {
      const td = ctx.typeDB.types[v.typeName];
      if (td && !td.construct && !td.prototypeName && v.typeName !== 'GlobalAbortSignalCtor') {
        return true;
      }
    }
    return false;
  }

  async function applyConstructValue(ctx, state, instr, ctorValue, effectiveArgs, loc, newTargetVal) {
    const origCtorValue = ctorValue;
    if (newTargetVal && isDefinitelyNonConstructor(ctx, state, newTargetVal, 0)) {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state, value: D.bottom() };
    }
    // Bound function constructor (`new (C.bind(thisArg, ...boundArgs))(...args)`):
    // per ECMA-262 §10.4.1.2 `[[Construct]]`, bound `thisArg` is ignored, bound
    // arguments are prepended, and `newTarget` becomes the unwrapped target
    // unless a distinct `newTargetVal` was supplied (e.g. via `Reflect.construct`).
    if (ctorValue && ctorValue.boundCall) {
      const ub = unwrapBoundCall(ctorValue, null, effectiveArgs);
      if (ub.callee && ub.callee !== ctorValue) {
        const nextNewTarget = (newTargetVal && newTargetVal !== origCtorValue) ? newTargetVal : ub.callee;
        return await applyConstructValue(ctx, state, instr, ub.callee, ub.args, loc, nextNewTarget);
      }
    }
    if (ctorValue && ctorValue.kind === D.V.DISJUNCT && Array.isArray(ctorValue.variants) &&
        ctorValue.variants.length > 0) {
      state = D.freezeState(state);
      const savedInstrThrew = ctx.step.instrThrew;
      let outState = null;
      let outVal = null;
      let allThrew = true;
      let anyThrew = false;
      for (let vi = 0; vi < ctorValue.variants.length; vi++) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          outVal = D.top(loc);
          allThrew = false;
          break;
        }
        const cv = ctorValue.variants[vi];
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        if (isDefinitelyNonConstructor(ctx, state, cv, 0)) {
          anyThrew = true;
          const thSt = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          outState = outState ? D.joinStates(outState, thSt, ctx.typeDB) : thSt;
          continue;
        }
        ctx.step.instrThrew = false;
        const nextNT = (newTargetVal && newTargetVal !== origCtorValue) ? newTargetVal : cv;
        const r2 = await applyConstructValue(ctx, state, instr, cv, effectiveArgs, loc, nextNT);
        const vDefThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r2.state));
        if (vDefThrew) anyThrew = true;
        else allThrew = false;
        outState = outState ? D.joinStates(outState, r2.state, ctx.typeDB) : r2.state;
        if (!vDefThrew && r2.value && r2.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, r2.value, ctx.typeDB) : r2.value;
        }
      }
      ctx.step.instrThrew = allThrew ? true : savedInstrThrew;
      if (anyThrew && !allThrew && outState) {
        outState = D.setDefiniteThrow(outState, false);
        outState = D.setMayThrow(outState, true);
      }
      if (outState) {
        return { state: outState, value: allThrew ? D.bottom() : (outVal || D.opaque([], 'Object', loc)) };
      }
      return { state, value: D.opaque([], 'Object', loc) };
    }
    if (ctorValue && isDefinitelyNonConstructor(ctx, state, ctorValue, 0)) {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state, value: D.bottom() };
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
    maybeEmitSinkFlowForCall(ctx, newInstr, null, effectiveArgs, loc, ctorValue, true, state);

    // ECMA-262 §20.2.1.1.1 (`CreateDynamicFunction`): coerce arguments via
    // ToString (including ToPrimitive('string') on object arguments) and compile
    // concrete `new Function(...)` / `new AsyncFunction(...)` /
    // `new GeneratorFunction(...)` / `new AsyncGeneratorFunction(...)` into IR closures.
    let dynFnArgs = effectiveArgs;
    if ((ctorBuiltin === 'Function' || ctorBuiltin === 'AsyncFunction' ||
         ctorBuiltin === 'GeneratorFunction' || ctorBuiltin === 'AsyncGeneratorFunction') &&
        coerceObjectToPrimitive && Array.isArray(effectiveArgs) && effectiveArgs.length > 0 &&
        effectiveArgs.some(a => a && D.disjunctVariants(unwrapPromiseValue(a)).some(v => v && v.kind === D.V.OBJECT && v.objId))) {
      dynFnArgs = effectiveArgs.slice();
      for (let ai = 0; ai < dynFnArgs.length; ai++) {
        const av = unwrapPromiseValue(dynFnArgs[ai]);
        if (av && D.disjunctVariants(av).some(v => v && v.kind === D.V.OBJECT && v.objId)) {
          const cr = await coerceObjectToPrimitive(ctx, state, instr, av, 'string', loc);
          state = cr.state;
          if (cr.threw || D.isDefiniteThrow(state)) {
            state = markDefiniteThrow(ctx, state, cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc), loc);
            return { state, value: D.bottom() };
          }
          if (cr.value && cr.value.kind !== D.V.BOTTOM) dynFnArgs[ai] = cr.value;
        }
      }
    }
    const dynFnRes = tryCompileDynamicFunction(ctx, state, ctorValue, dynFnArgs, loc);
    if (dynFnRes) {
      if (dynFnRes.syntaxError) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'SyntaxError', loc), loc);
        return { state, value: D.bottom() };
      }
      return { state, value: dynFnRes.value };
    }
  
    // Proxy `construct` trap (`new proxy(...args)`):
    if (ctorValue && ctorValue.kind === D.V.OBJECT && ctorValue.objId) {
      const pCell = D.overlayGet(state.heap, ctorValue.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, ctorValue, 'construct');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (chain.revoked) state = markMayThrow(state);
        state = D.freezeState(state);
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
          const r2 = await applyConstructValue(ctx, state, instr, tgt, effectiveArgs, loc, effectiveNewTarget);
          outState = outState ? D.joinStates(outState, r2.state, ctx.typeDB) : r2.state;
          outVal = outVal ? D.join(outVal, r2.value, ctx.typeDB) : r2.value;
        }
        if (outState) {
          return { state: outState, value: outVal || D.opaque([], 'Object', loc) };
        }
        return { state, value: D.opaque([], 'Object', loc) };
      }
    }


    const esBuilt = await constructEsBuiltin(ctx, state, instr, ctorValue, ctorBuiltin, effectiveArgs, loc, effectiveNewTarget);
    if (esBuilt !== null) return esBuilt;
    const webBuilt = await constructWebBuiltin(ctx, state, instr, ctorValue, ctorBuiltin, effectiveArgs, loc);
    if (webBuilt !== null) return webBuilt;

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
          ? getFunctionById(ctx.module, cv.functionId)
          : null;
        if (cfn && cfn.hasExplicitSuper) { chainHasExplicitSuper = true; break; }
      }
      if (!chainHasExplicitSuper && cur && cur.kind === D.V.CLOSURE && cur.functionId) {
        ctorChain.unshift(cur);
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
          fn = getFunctionById(ctx.module, cv.functionId);
        }
        if (fn && fn.cfg) chainEntries.push({ fn, closure: cv });
      }
    } else {
      let calleeFn = null;
      if (ctorValue && ctorValue.kind === D.V.CLOSURE && ctorValue.functionId) {
        calleeFn = getFunctionById(ctx.module, ctorValue.functionId);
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
        if (r && !r.definiteThrow) {
          tdbState = applyCallWrites(ctx, tdbState, null, effectiveArgs, r.desc, loc, r.callName, r.value);
          tdbValues.push(r.value);
        }
      }
      if (tdbValues.length > 0) {
        const outVal = tdbValues.length === 1 ? tdbValues[0] : D.disjunct(tdbValues, loc);
        return { state: tdbState, value: outVal };
      }

      // ECMA-262 §13.3.5.1.1 / §7.3.14 / §10.2.2 (`Construct`): an unresolved
      // or unanalysed constructor executes arbitrary code — it may throw,
      // invoke callback arguments, mutate mutable/DOM arguments, or return any
      // Object (custom prototype, Array, callable Proxy, or an aliased object),
      // while never returning a primitive. Returning `Opaque('Object')` with the
      // `opaque-call` assumption chain avoids allocating a closed-shape empty
      // cell whose missing fields would fold to `undefined` or throw spurious
      // `TypeError`s on method calls.
      const reachedArgs = collectReachableHeapTaint(state, effectiveArgs);
      const conservativeChain = reachedArgs.chainIds.slice();
      if (ctorValue && Array.isArray(ctorValue.assumptionIds) && ctorValue.assumptionIds.length > 0) {
        for (let i = 0; i < ctorValue.assumptionIds.length; i++) {
          const cid = ctorValue.assumptionIds[i];
          if (conservativeChain.indexOf(cid) === -1) conservativeChain.push(cid);
        }
      }
      if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'NEW', ctorValue, undefined, effectiveArgs);
      const a = ctx.assumptions.raise(
        REASONS.OPAQUE_CALL,
        'construction with an unresolved or unanalysed constructor — the instance conservatively inherits all argument labels',
        loc,
        { chain: conservativeChain.length > 0 ? conservativeChain : undefined }
      );
      conservativeChain.push(a.id);
      for (let ai = 0; ai < effectiveArgs.length; ai++) {
        const av = effectiveArgs[ai];
        if (!av) continue;
        const cbTargets = resolveCallableTargets(ctx, state, av, loc, { listenerObject: false }).targets;
        for (const target of cbTargets) {
          await walkCallback(ctx, state, target.closure, loc, null, null, null, null, true, {
            native: target.native,
            thisValue: target.hasBoundThis ? target.thisValue : null,
            boundArgs: target.boundArgs,
            opaqueCallAssumptionId: a.id,
          });
        }
      }
      if (reachedArgs.labels.size > 0) {
        recordCallTaintEscapes(ctx, state, newInstr, loc, ctorValue, null, effectiveArgs,
          unresolvedCalleeReason(ctx, ctorValue), a.id);
      }
      const isJsonProtoCtor = !!(
        ctorValue && ctorValue.kind === D.V.OPAQUE && ctorValue.jsonOrProto &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) &&
        effectiveArgs.every(av => valueStaysInJsonClosure(state, av, true)) &&
        protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)
      );
      if (!isJsonProtoCtor) {
        state = applyOpaqueCallArgEffects(ctx, state, effectiveArgs, a.id, loc);
      }
      state = markMayThrow(state);
      let newRet = D.opaque(conservativeChain, 'Object', loc, reachedArgs.labels);
      if (isJsonProtoCtor) {
        if (effectiveArgs.length === 0) {
          // ECMA-262 §20.1.1.1 / §22.1.1.1 / §20.2.1.1: zero-arg construction
          // of any JSON/proto intrinsic (`Object`, `Array`, `String`, `Number`,
          // `Boolean`, `Function`) always allocates a fresh instance that never
          // aliases existing `jsonDecoded`/`jsonOrProto` objects.
          const njpObjId = siteObjId(ctx, state, instr, 'njp_o');
          const njpArrId = siteObjId(ctx, state, instr, 'njp_a');
          state = writeHeapCell(state, njpObjId, Object.freeze({
            kind: 'Object',
            fields: Object.freeze(Object.create(null)),
            typeName: 'Object',
            origin: loc,
          }));
          state = writeHeapCell(state, njpArrId, Object.freeze({
            kind: 'Array',
            fields: Object.freeze({ length: D.concrete(0, 'number', loc) }),
            typeName: 'Array',
            origin: loc,
          }));
          const oRef = D.objectRef(njpObjId, 'Object', loc, reachedArgs.labels);
          const aRef = D.objectRef(njpArrId, 'Array', loc, reachedArgs.labels);
          return {
            state,
            value: D.disjunct([
              conservativeChain.length > 0 ? D.withAssumptionIds(oRef, conservativeChain) : oRef,
              conservativeChain.length > 0 ? D.withAssumptionIds(aRef, conservativeChain) : aRef,
            ], loc),
          };
        }
        newRet = D.withTypeNames(
          Object.freeze(Object.assign({}, newRet, { jsonOrProto: true })),
          ['Object', 'Function']
        );
      }
      return {
        state,
        value: newRet,
      };
    }

    let typeName = classTypeName || ctorTypeName(ctx, protoOwner || ctorValue, instr);
    // Avoid colliding a user constructor's inferred name (e.g. `new lib.Request()`)
    // with a built-in Web API TypeDB interface (`Request`, `Response`, `Event`).
    if (!classTypeName && typeName &&
        ctx.typeDB && ctx.typeDB.types && hasOwn(ctx.typeDB.types, typeName)) {
      typeName = 'Object';
    }
    const objId = siteObjId(ctx, state, instr, 'n');
    let thisRef = D.objectRef(objId, typeName, loc);
    const existingCtorCell = D.overlayGetRaw(state.heap, objId);
    const preInitRawHeap = D.overlayWithoutReadLog(state.heap);
    let inRecCtor = false;
    if (existingCtorCell && ctx && ctx.step.currentFnId && Array.isArray(state.callStack) && state.callStack.length > 1) {
      let seenCur = 0;
      for (let ci = 0; ci < state.callStack.length; ci++) {
        if (state.callStack[ci] && state.callStack[ci].funcId === ctx.step.currentFnId &&
            frameMatchesAllocObjId(state.callStack[ci], objId)) {
          seenCur++;
          if (seenCur > 1) { inRecCtor = true; break; }
        }
      }
    }
    const excludeReg = (!inRecCtor && instr && instr.op === OP.NEW && instr.dest) ? instr.dest : null;
    let ctorInputsMentionObj = false;
    if (existingCtorCell) {
      if (valueMentionsObjId(ctorValue, objId) || valueMentionsObjId(effectiveNewTarget, objId)) {
        ctorInputsMentionObj = true;
      } else if (Array.isArray(effectiveArgs)) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (valueMentionsObjId(effectiveArgs[ai], objId)) { ctorInputsMentionObj = true; break; }
        }
      }
    }
    let canStrongOverwrite = !existingCtorCell ||
      (!inRecCtor &&
       !ctorInputsMentionObj &&
       !ctx.alloc.escapedObjIds.has(objId) &&
       !stateRegsMentionObjId(state, objId, excludeReg));
    if (!canStrongOverwrite && existingCtorCell && !inRecCtor && !ctorInputsMentionObj &&
        objId.indexOf('@t:') !== -1 && isObjIdDeadGarbage(ctx, state, objId, excludeReg)) {
      canStrongOverwrite = true;
      if (!ctx.frame.deadGcObjIds) ctx.frame.deadGcObjIds = new Set();
      ctx.frame.deadGcObjIds.add(objId);
    }
    const freshInitId = objId + '#init';
    // ECMA-262 §10.2.2 OrdinaryCreateFromConstructor + recency abstraction:
    // When `objId` already holds a live/escaped previous instance (e.g. a loop
    // calling `new Ctor(...)` where earlier instances escaped into closures or
    // collections), construct into a fresh empty `#init` cell so the constructor
    // sees clean own properties and prototype inheritance (e.g. inherited
    // `length: 0` instead of a prior instance's `length: 1`), then fold `#init`
    // back into the summary cell `objId` if `#init` did not escape during construction.
    const useFreshInit = !!(existingCtorCell && !canStrongOverwrite &&
      chainEntries.length > 0 && !inRecCtor &&
      !D.overlayGetRaw(preInitRawHeap, freshInitId));
    const workObjId = useFreshInit ? freshInitId : objId;
    const existedBefore = !!(existingCtorCell && !canStrongOverwrite && !useFreshInit);
    if (useFreshInit) {
      thisRef = D.objectRef(workObjId, typeName, loc);
    }
    if (existingCtorCell && !canStrongOverwrite) {
      D.overlayGet(state.heap, objId);
    } else if (canStrongOverwrite && !D.isDomCellKey(objId) &&
        !objId.startsWith('builtin:') && !objId.startsWith('env:')) {
      D.noteFreshAllocBeforeRead(state.heap, objId);
    }
    noteObjectAllocation(ctx, state, objId);
    let newState;
    if (existingCtorCell && canStrongOverwrite) {
      const emptyBase = {
        kind: 'object',
        fields: Object.freeze(Object.create(null)),
        typeName: typeName || null,
        origin: null,
        denseUpToLength: true,
      };
      if (D.isDomCellKey(objId)) {
        emptyBase.isDomCell = true;
        delete emptyBase.denseUpToLength;
      }
      newState = replaceHeapCell(state, objId, Object.freeze(emptyBase), false);
    } else {
      newState = initHeapCell(state, workObjId, typeName);
      if (existedBefore && existingCtorCell) {
        D.noteAuxMetaRead(state.heap, objId, D.AUX_META_IS_SUMMARY);
        if (!existingCtorCell.isSummary) {
          newState = replaceHeapCell(newState, objId, Object.freeze(Object.assign({}, existingCtorCell, { isSummary: true })), false);
        }
      }
    }

    // Link `[[Prototype]]` (`cell.proto` / `cell.protos`) on instances of user
    // constructors (`new Foo()` -> `Foo.prototype`, honoring reassigned or
    // disjunctive `Foo.prototype = p`, and `Reflect.construct(Ctor, args, NewTarget)`
    // -> `NewTarget.prototype` per ECMA-262 §10.2.2).
    if (protoOwner) {
      const protoSet = new Set();
      let sawProtoOwner = false;
      const seedImplicitCtor = (protoId, ctorVal) => {
        const existing = D.overlayGet(newState.heap, protoId);
        const prevCtor = existing ? D.cellMeta(existing, 'implicitCtor') : null;
        if (prevCtor === ctorVal) return;
        const nextCtor = prevCtor ? D.join(prevCtor, ctorVal, ctx.typeDB) : ctorVal;
        if (prevCtor && D.leq(nextCtor, prevCtor, ctx.typeDB, null, true)) return;
        const baseCell = existing || Object.freeze({
          kind: 'object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Object',
          origin: loc,
        });
        newState = replaceHeapCell(newState, protoId, D.cellWithMeta(baseCell, 'implicitCtor', nextCtor), false);
      };
      for (const pov of D.disjunctVariants(protoOwner)) {
        if (pov && pov.kind === D.V.CLOSURE && pov.fnCell) {
          sawProtoOwner = true;
          const fnCell = D.overlayGet(newState.heap, pov.fnCell);
          const customProto = fnCell && fnCell.fields && fnCell.fields.prototype;
          let added = false;
          if (customProto) {
            for (const pv of D.disjunctVariants(customProto)) {
              if (pv && pv.kind === D.V.OBJECT && pv.objId) {
                protoSet.add(pv.objId);
                if (pv.objId === pov.fnCell + ':proto') seedImplicitCtor(pv.objId, pov);
                added = true;
              } else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
                protoSet.add(null);
                added = true;
              } else {
                const pid = pov.fnCell + ':proto';
                protoSet.add(pid);
                seedImplicitCtor(pid, pov);
                added = true;
              }
            }
          }
          if (!added) {
            const pid = pov.fnCell + ':proto';
            protoSet.add(pid);
            seedImplicitCtor(pid, pov);
          }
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
        const instCell0 = D.overlayGet(newState.heap, workObjId);
        if (instCell0) {
          const nextInst = Object.assign({}, instCell0);
          D.applyProtoSet(nextInst, protoSet, false);
          newState = replaceHeapCell(newState, workObjId, Object.freeze(nextInst), existedBefore);
        }
      }
    }
  
    // Install prototype methods, accessors, and symbols from `newTarget`'s
    // class chain (root-to-leaf) and private methods/accessors from `target`'s
    // class chain so `Reflect.construct(A, args, B)` exposes `B.prototype` and
    // `instanceof B` while running `A`'s constructor and private slots.
    if ((classChainCells && classChainCells.length > 0) ||
        (ctorClassChainCells && ctorClassChainCells.length > 0)) {
      const instCell = D.overlayGet(newState.heap, workObjId);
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
          newState = replaceHeapCell(newState, workObjId, updatedCell, existedBefore);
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
    const callbacksBefore = ctx && ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
    const promiseBoxesBefore = ctx && ctx.events.promiseResolveBoxes ? ctx.events.promiseResolveBoxes.size : 0;
    const promiseEpochBefore = (ctx && ctx.epochs && ctx.epochs.promise) || 0;
    const dispatchedEventBefore = (ctx && ctx.epochs && ctx.epochs.dispatchedEvent) || 0;
    const channelMsgBefore = (ctx && ctx.epochs && ctx.epochs.channelMsg) || 0;
    const yieldsBefore = (ctx && Array.isArray(ctx.frame.generatorYields)) ? ctx.frame.generatorYields.length : 0;

    const didWorkObjEscape = (curSt, thrownVal, retVal) => {
      if (ctx && ctx.events.registeredCallbacks && ctx.events.registeredCallbacks.length !== callbacksBefore) return true;
      if (ctx && ctx.events.promiseResolveBoxes && ctx.events.promiseResolveBoxes.size !== promiseBoxesBefore) return true;
      if (((ctx && ctx.epochs && ctx.epochs.promise) || 0) !== promiseEpochBefore) return true;
      if (ctx && Array.isArray(ctx.frame.generatorYields) && ctx.frame.generatorYields.length !== yieldsBefore) return true;
      if (ctx && ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.has(workObjId)) return true;
      if (ctx && ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.has(workObjId)) return true;
      const seen = new Set();
      if (ctx && ((ctx.epochs && ctx.epochs.dispatchedEvent) || 0) !== dispatchedEventBefore) {
        if (ctx.events.dispatchedEvents && ctx.events.dispatchedEvents.size > 0) {
          for (const evVal of ctx.events.dispatchedEvents.values()) {
            if (valueMentionsObjId(evVal, workObjId, seen)) return true;
          }
        }
        if (ctx.events.emittedEventArgs && ctx.events.emittedEventArgs.size > 0) {
          for (const em of ctx.events.emittedEventArgs.values()) {
            if (!em) continue;
            if (em.thisValue && valueMentionsObjId(em.thisValue, workObjId, seen)) return true;
            if (Array.isArray(em.args)) {
              for (let ei = 0; ei < em.args.length; ei++) {
                if (valueMentionsObjId(em.args[ei], workObjId, seen)) return true;
              }
            }
          }
        }
      }
      if (ctx && ((ctx.epochs && ctx.epochs.channelMsg) || 0) !== channelMsgBefore &&
          ctx.events.channelMessages && ctx.events.channelMessages.size > 0) {
        for (const msgList of ctx.events.channelMessages.values()) {
          for (let mi = 0; mi < msgList.length; mi++) {
            const msg = msgList[mi];
            if (!msg) continue;
            if (msg.senderObjId === workObjId || (msg.evRef && valueMentionsObjId(msg.evRef, workObjId, seen))) return true;
          }
        }
      }
      if (thrownVal && valueMentionsObjId(thrownVal, workObjId, seen)) return true;
      if (curSt && curSt.throws) {
        if (curSt.throws.pending && valueMentionsObjId(curSt.throws.pending, workObjId, seen)) return true;
        if (curSt.throws.value && valueMentionsObjId(curSt.throws.value, workObjId, seen)) return true;
      }
      if (retVal) {
        for (const rv of D.disjunctVariants(retVal)) {
          if (!rv) continue;
          if (rv.kind === D.V.OBJECT && rv.objId === workObjId) {
            if (rv._promiseBox && rv._promiseBox.objId === workObjId) return true;
            if (rv.resolutionValue && valueMentionsObjId(rv.resolutionValue, workObjId, seen)) return true;
            if (rv.rejectionValue && valueMentionsObjId(rv.rejectionValue, workObjId, seen)) return true;
            if (rv.boundCall) {
              if (valueMentionsObjId(rv.boundCall.target, workObjId, seen)) return true;
              if (valueMentionsObjId(rv.boundCall.thisArg, workObjId, seen)) return true;
              if (Array.isArray(rv.boundCall.args)) {
                for (let bi = 0; bi < rv.boundCall.args.length; bi++) {
                  if (valueMentionsObjId(rv.boundCall.args[bi], workObjId, seen)) return true;
                }
              }
            }
            if (rv.refinedProps && typeof rv.refinedProps === 'object') {
              for (const pk in rv.refinedProps) {
                if (pk !== '_epoch' && valueMentionsObjId(rv.refinedProps[pk], workObjId, seen)) return true;
              }
            }
          } else if (valueMentionsObjId(rv, workObjId, seen)) {
            return true;
          }
        }
      }
      const rawCurHeap = D.overlayWithoutReadLog(curSt.heap);
      const delta = D.overlaysDelta(preInitRawHeap, rawCurHeap);
      for (const dk of delta.keys) {
        const dc = D.overlayGetRaw(rawCurHeap, dk);
        if (dc && cellMentionsObjId(dc, workObjId, seen)) return true;
      }
      return false;
    };

    const finalizeFreshInitOnThrow = (curSt, thrownVal) => {
      if (!useFreshInit) return curSt;
      if (!didWorkObjEscape(curSt, thrownVal, null)) {
        const nextHeap = D.overlayDelete(curSt.heap, workObjId);
        const nextDyn = curSt.dynIdx ? D.invalidateDynIdxForObj(curSt.dynIdx, workObjId) : null;
        return D.deriveState(curSt, { heap: nextHeap, dynIdx: nextDyn });
      }
      noteObjectAllocation(ctx, curSt, workObjId);
      return curSt;
    };
  
    const chainRes = await executeCtorChain({
      ctx,
      state,
      newState,
      instr,
      loc,
      chainEntries,
      thisRef,
      effectiveNewTarget,
      effectiveArgs,
      mergedLiveSlots,
      existedBefore,
      useFreshInit,
      workObjId,
      finalizeFreshInitOnThrow,
    });
    if (chainRes.kind === 'sliced') {
      return { state: chainRes.state, value: D.bottom(), sliced: true };
    }
    if (chainRes.kind === 'throw') {
      return { state: chainRes.state, value: D.bottom() };
    }
    newState = chainRes.state;
    const { lastExitState, lastExitVariants, lastShapeSplitCells, effCtorReturn, anyThrownVal } = chainRes;

    // ECMA-262 §10.2.2 Step 13: a derived class constructor returning a
    // non-object, non-undefined value (e.g. `return null;`) throws TypeError.
    const isDerivedClassCtor = !!(ctorClassInfo && (
      ctorClassInfo.cells.length > 1 || builtinBaseCtor ||
      (ctorClassInfo.baseTail && ctorClassInfo.baseTail.kind !== D.V.BOTTOM &&
        !(ctorClassInfo.baseTail.kind === D.V.CONCRETE && ctorClassInfo.baseTail.value == null))
    ));
    if (isDerivedClassCtor && effCtorReturn && effCtorReturn.hasNonUndefPrimRet) {
      if (!effCtorReturn.nonPrimRet && !effCtorReturn.hasUndefRet) {
        newState = markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
        return { state: newState, value: D.bottom() };
      }
      newState = markMayThrow(newState);
    }
    // JS `new` semantics: if the constructor explicitly returns a
    // non-primitive object / closure, that return value replaces `this`.
    let resultVal = thisRef;
    if (effCtorReturn && effCtorReturn.nonPrimRet) {
      resultVal = effCtorReturn.hasPrimRet
        ? D.join(thisRef, effCtorReturn.nonPrimRet)
        : effCtorReturn.nonPrimRet;
    }

    if (useFreshInit) {
      if (!didWorkObjEscape(newState, anyThrownVal, resultVal)) {
        const builtCell = D.overlayGetRaw(newState.heap, workObjId);
        const foldedHeap = D.overlayDelete(newState.heap, workObjId);
        const foldedDyn = newState.dynIdx ? D.invalidateDynIdxForObj(newState.dynIdx, workObjId) : null;
        const foldedDense = newState.denseRel
          ? D.invalidateDenseRelForHeap(newState.denseRel, newState.heap, foldedHeap)
          : null;
        newState = D.deriveState(newState, { heap: foldedHeap, dynIdx: foldedDyn, denseRel: foldedDense });
        let resultHasWorkObj = false;
        if (resultVal && resultVal.kind === D.V.OBJECT && resultVal.objId === workObjId) {
          resultHasWorkObj = true;
        } else if (resultVal && resultVal.kind === D.V.DISJUNCT && Array.isArray(resultVal.variants)) {
          for (let vi = 0; vi < resultVal.variants.length; vi++) {
            const v = resultVal.variants[vi];
            if (v && v.kind === D.V.OBJECT && v.objId === workObjId) {
              resultHasWorkObj = true;
              break;
            }
          }
        }
        let targetObjId = objId;
        let promotedToRecency = false;
        // Balakrishnan & Reps (2006) function-scoped recency promotion for `new`:
        // when the constructed `#init` instance did not escape during construction
        // and is returned directly, promote it to a singleton `objId + '#r'` cell
        // registered in `ctx.frame.recencyAllocs` (matching `alloc.js` / `cells.js`)
        // so post-construction mutations in the caller (or enclosing caller via
        // `foldRecencyAllocs` return-hoisting) remain strong updates until exit.
        if (builtCell && !builtCell.isSummary && resultHasWorkObj &&
            ctx && ctx.frame && ctx.frame.recencyPreHeap &&
            !D.isDomCellKey(objId) && !objId.startsWith('builtin:') && !objId.startsWith('env:') &&
            objId.indexOf('#r') === -1 && objId.indexOf('#init') === -1) {
          const recentId = objId + '#r';
          const rawCurHeap = D.overlayWithoutReadLog(newState.heap);
          if (!(ctx.alloc && ctx.alloc.leakedRecencyIds && ctx.alloc.leakedRecencyIds.has(recentId))) {
            if (!D.overlayGetRaw(ctx.frame.recencyPreHeap, recentId) &&
                !D.overlayGetRaw(rawCurHeap, recentId)) {
              targetObjId = recentId;
              promotedToRecency = true;
              if (!ctx.frame.recencyAllocs) ctx.frame.recencyAllocs = new Map();
              ctx.frame.recencyAllocs.set(recentId, objId);
              if (!ctx.frame.recencyCleanHeaps) ctx.frame.recencyCleanHeaps = new Map();
              ctx.frame.recencyCleanHeaps.set(recentId, D.overlayFreeze(rawCurHeap));
            } else if (D.overlayGetRaw(rawCurHeap, recentId) &&
                !valueMentionsObjId(resultVal, recentId) &&
                (!anyThrownVal || !valueMentionsObjId(anyThrownVal, recentId))) {
              const rolled = tryRolloverRecencyId(ctx, newState, recentId, objId, excludeReg, instr);
              if (rolled) {
                newState = rolled;
                targetObjId = recentId;
                promotedToRecency = true;
                if (!ctx.frame.recencyAllocs) ctx.frame.recencyAllocs = new Map();
                ctx.frame.recencyAllocs.set(recentId, objId);
              }
            }
          }
        }
        if (builtCell) {
          if (promotedToRecency) {
            newState = replaceHeapCell(newState, targetObjId, builtCell, false);
          } else {
            const curOrigCell = D.overlayGet(newState.heap, objId);
            const summaryBuilt = builtCell.isSummary
              ? builtCell
              : Object.freeze(Object.assign({}, builtCell, { isSummary: true }));
            const foldedCell = curOrigCell
              ? D.joinObject(curOrigCell, summaryBuilt, null, null, { typeDB: ctx.typeDB }, D.join)
              : summaryBuilt;
            newState = replaceHeapCell(newState, objId, foldedCell, false);
          }
        }
        const rewriteFreshRef = (v) => {
          if (!v || v.kind !== D.V.OBJECT || v.objId !== workObjId) return v;
          let r = D.objectRef(targetObjId, v.typeName || typeName, v.provenance || loc, v.labels);
          if (v.assumptionIds && v.assumptionIds.length > 0) r = D.withAssumptionIds(r, v.assumptionIds);
          if (v.refinedProps) r = Object.freeze(Object.assign({}, r, { refinedProps: v.refinedProps }));
          return r;
        };
        if (resultVal && resultVal.kind === D.V.OBJECT && resultVal.objId === workObjId) {
          resultVal = rewriteFreshRef(resultVal);
        } else if (resultVal && resultVal.kind === D.V.DISJUNCT && Array.isArray(resultVal.variants)) {
          let changed = false;
          const nextVars = resultVal.variants.map((v) => {
            const nv = rewriteFreshRef(v);
            if (nv !== v) changed = true;
            return nv;
          });
          if (changed) resultVal = D.disjunct(nextVars, resultVal.provenance || loc);
        }
      } else {
        noteObjectAllocation(ctx, newState, workObjId);
      }
    } else if (!existedBefore && resultVal && resultVal.kind === D.V.OBJECT && resultVal.objId === objId &&
        ((lastShapeSplitCells && lastShapeSplitCells.length > 1) ||
         (lastExitState && lastExitVariants && lastExitVariants.length > 1))) {
      // Preserve correlated own-property shapes of freshly constructed, non-escaped
      // instances across constructor exitVariants (or cached `shapeSplitCells`)
      // (e.g. `{ 0: elem, length: 1 }` vs `{}` inheriting `length: 0`, or
      // `{ ok: true, value }` vs `{ ok: false, error }`) by returning a Disjunct
      // of shape-partitioned heap cells rather than smashing distinct shapes
      // into one cell with `maybeAbsentFields`.
      let splitCells = null;
      if (lastShapeSplitCells && lastShapeSplitCells.length > 1) {
        splitCells = lastShapeSplitCells;
      } else {
        const shapeGroups = new Map();
        let allHaveCell = true;
        for (let vi = 0; vi < lastExitVariants.length; vi++) {
          const vs = lastExitVariants[vi];
          const c = vs && vs.heap ? D.overlayGetRaw(vs.heap, objId) : null;
          if (!c || !c.fields) { allHaveCell = false; break; }
          const ownKeys = Object.keys(c.fields).sort().join('\0');
          const maKeys = c.maybeAbsentFields && c.maybeAbsentFields.size > 0
            ? Array.from(c.maybeAbsentFields).sort().join('\0')
            : '';
          const sig = ownKeys + '\x01' + maKeys;
          const prev = shapeGroups.get(sig);
          shapeGroups.set(sig, prev ? D.joinObject(prev, c, null, null, { typeDB: ctx.typeDB }) : c);
        }
        if (allHaveCell && shapeGroups.size > 1) {
          const sortedGroups = Array.from(shapeGroups.entries()).sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
          splitCells = sortedGroups.map(e => e[1]);
        }
      }
      if (splitCells && splitCells.length > 1 && !didWorkObjEscape(newState, anyThrownVal, resultVal)) {
        // Remove the unreferenced unsplit cell so subsequent invocations at the
        // same call site see `!existedBefore` and continue partitioning by shape.
        const splitHeap = D.overlayDelete(newState.heap, objId);
        const splitDyn = newState.dynIdx ? D.invalidateDynIdxForObj(newState.dynIdx, objId) : null;
        newState = D.deriveState(newState, { heap: splitHeap, dynIdx: splitDyn });
        const splitRefs = [];
        for (let gi = 0; gi < splitCells.length; gi++) {
          const groupCell = splitCells[gi];
          const splitId = objId + '#s' + gi;
          noteObjectAllocation(ctx, newState, splitId);
          const prevSplit = D.overlayGet(newState.heap, splitId);
          const finalCell = prevSplit ? D.joinObject(prevSplit, groupCell, null, null, { typeDB: ctx.typeDB }) : groupCell;
          newState = writeHeapCell(newState, splitId, finalCell);
          splitRefs.push(D.objectRef(splitId, thisRef.typeName, thisRef.provenance, thisRef.labels));
        }
        resultVal = D.disjunct(splitRefs, loc);
      }
    }
    markEscapedArgsValue(ctx, resultVal, true);
    return { state: newState, value: resultVal };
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
    const synth = {
      op: OP.NEW, _id: String(instr && instr._id) + ':bb', dest: null, ctor: null, args: [],
      spreadAt: null, calleeName: null,
    };
    const res = await applyConstructValue(ctx, state, synth, builtinCtor, args || [], loc);
    const st = res.state;
    const base = res.value;
    if (D.isDefiniteThrow(st)) return st;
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
        for (const sk of ['nonEnum', 'nonEnumSymbols', 'maybeAbsentFields', 'maybeAbsentEntries']) {
          if (bc[sk] && thisCell[sk]) {
            const u = new Set(bc[sk]);
            for (const x of thisCell[sk]) u.add(x);
            merged[sk] = D.freezeSet(u);
          } else if (thisCell[sk] !== undefined) {
            merged[sk] = thisCell[sk];
          }
        }
        for (const k of ['classChain', 'proto', 'protos', 'protoUnknown']) {
          if (thisCell[k] !== undefined) merged[k] = thisCell[k];
        }
      }
    }
    if (!merged) merged = Object.assign({}, thisCell, { builtinBase: baseName });
    return replaceHeapCell(st, thisRef.objId, Object.freeze(merged), false);
  }

  return {
    applyNew,
    applyConstructValue,
    adoptBuiltinInstance,
    expandSpreadArgs,
    getSpreadTail,
    withSpreadTail,
    allocRestArray,
    ctorTypeName,
  };
}

module.exports = { createConstruct };
