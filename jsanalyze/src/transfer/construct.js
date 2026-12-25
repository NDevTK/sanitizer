// transfer/construct.js — `new` / user class & closure constructor execution,
// constructor summary caching, spread argument expansion & builtin dispatch.
// Wired via TransferRegistry in src/transfer.js (zero circular requires).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const TDB = require('../typedb.js');
const { REASONS } = require('../assumptions.js');
const { pushFrameEnv, popFrameEnv } = require('./frame-env.js');
const {
  getFunctionById, markEscapedArgsValue, noteObjectAllocation,
  stateRegsMentionObjId, valueMentionsObjId, cellMentionsObjId, isObjIdDeadGarbage,
} = require('./primitives.js');
const { effectSummaryOf, snapshotEpochs, epochCacheTag } = require('./effects.js');
const { checkBudget, profilerRecordSummaryHit, profilerRecordSummaryMiss, profilerRecordOpaqueCall } = require('../pipeline/context.js');

// WeakMap metadata attached to expanded argument arrays produced by
// `expandSpreadArgs` when an unknown-length iterable was spread. Keeps
// `effectiveArgs` a plain JS Array while allowing formal-parameter binding,
// `...rest`, and `arguments` to preserve widened element taint and min length.
const _spreadTailMeta = new WeakMap();

function withSpreadTail(args, tail, tailStart, minLen) {
  _spreadTailMeta.set(args, Object.freeze({ tail, tailStart, minLen }));
  return args;
}

function getSpreadTail(args) {
  return (args && _spreadTailMeta.get(args)) || null;
}

function createConstruct(deps) {
  const {
    hasOwn, unwrapPromiseValue, collectReachableHeapTaint, instrLoc, getAnalyseFunction,
    buildArgsFingerprint, resolveUserFunctionByName, resolveCaptureValue, buildMergedLiveSlots, readLiveSlotFrame,
    recordCallSite, recordStringLiteralArgs, maybeEmitSinkFlowForCall, resolveCallReturnViaDB, applyCallWrites,
    invokeCalleeValue, unwrapBoundCall, isArrayCell, isMapCell, isSetCell,
    isGeneratorCell, collectSetElements, collectMapEntries, collectWebPairEntries, inspectArrayCell,
    allocArrayFromValues, siteObjId, markMayThrow, markDefiniteThrow, resolveProxyChain,
    recordCallTaintEscapes, unresolvedCalleeReason, isNonCallableValue, replaceHeapCell, writeHeapCell,
    initHeapCell, noteCodeFromData, tryCompileDynamicFunction, coerceObjectToPrimitive, materializeCustomIterable, applyOpaqueCallArgEffects,
    constructEsBuiltin, constructWebBuiltin, isDefinitelyNonIterablePrim, resolveCallableTargets, walkCallback,
  } = deps;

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

  async function applyConstructValue(ctx, state, instr, ctorValue, effectiveArgs, loc, newTargetVal) {
    const origCtorValue = ctorValue;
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
        if (isNonCallableValue(state, cv) ||
            (cv.kind === D.V.OBJECT && cv.objId === 'builtin:Function.prototype')) {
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
    if (ctorValue && (isNonCallableValue(state, ctorValue) ||
        (ctorValue.kind === D.V.OBJECT && ctorValue.objId === 'builtin:Function.prototype'))) {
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
    maybeEmitSinkFlowForCall(ctx, newInstr, null, effectiveArgs, loc, ctorValue, true);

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


    const esBuilt = await constructEsBuiltin(ctx, state, instr, ctorValue, ctorBuiltin, effectiveArgs, loc);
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
        if (r) {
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
      state = applyOpaqueCallArgEffects(ctx, state, effectiveArgs, a.id, loc);
      state = markMayThrow(state);
      return {
        state,
        value: D.opaque(conservativeChain, 'Object', loc, reachedArgs.labels),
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
    const existingCtorCell = D.overlayGet(state.heap, objId);
    const preInitRawHeap = D.overlayWithoutReadLog(state.heap);
    let inRecCtor = false;
    if (existingCtorCell && ctx && ctx.step.currentFnId && Array.isArray(state.callStack) && state.callStack.length > 1) {
      let seenCur = 0;
      for (let ci = 0; ci < state.callStack.length; ci++) {
        if (state.callStack[ci] && state.callStack[ci].funcId === ctx.step.currentFnId) {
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
    noteObjectAllocation(ctx, state, objId);
    let newState;
    if (existingCtorCell && canStrongOverwrite) {
      const emptyBase = {
        kind: 'object',
        fields: Object.freeze(Object.create(null)),
        typeName: typeName || null,
        origin: null,
      };
      if (D.isDomCellKey(objId)) emptyBase.isDomCell = true;
      newState = replaceHeapCell(state, objId, Object.freeze(emptyBase), false);
    } else {
      newState = initHeapCell(state, workObjId, typeName);
      if (existedBefore && existingCtorCell && !existingCtorCell.isSummary) {
        newState = replaceHeapCell(newState, objId, Object.freeze(Object.assign({}, existingCtorCell, { isSummary: true })), false);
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
              if (pv && pv.kind === D.V.OBJECT && pv.objId) { protoSet.add(pv.objId); added = true; }
              else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) { protoSet.add(null); added = true; }
              else {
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
      if (ctx && ((ctx.epochs && ctx.epochs.dispatchedEvent) || 0) !== dispatchedEventBefore &&
          ctx.events.dispatchedEvents && ctx.events.dispatchedEvents.size > 0) {
        for (const evVal of ctx.events.dispatchedEvents.values()) {
          if (valueMentionsObjId(evVal, workObjId)) return true;
        }
      }
      if (ctx && ((ctx.epochs && ctx.epochs.channelMsg) || 0) !== channelMsgBefore &&
          ctx.events.channelMessages && ctx.events.channelMessages.size > 0) {
        for (const msgList of ctx.events.channelMessages.values()) {
          for (let mi = 0; mi < msgList.length; mi++) {
            const msg = msgList[mi];
            if (!msg) continue;
            if (msg.senderObjId === workObjId || (msg.evRef && valueMentionsObjId(msg.evRef, workObjId))) return true;
          }
        }
      }
      if (thrownVal && valueMentionsObjId(thrownVal, workObjId)) return true;
      if (curSt && curSt.throws) {
        if (curSt.throws.pending && valueMentionsObjId(curSt.throws.pending, workObjId)) return true;
        if (curSt.throws.value && valueMentionsObjId(curSt.throws.value, workObjId)) return true;
      }
      if (retVal) {
        for (const rv of D.disjunctVariants(retVal)) {
          if (!rv) continue;
          if (rv.kind === D.V.OBJECT && rv.objId === workObjId) {
            if (rv._promiseBox && rv._promiseBox.objId === workObjId) return true;
            if (rv.resolutionValue && valueMentionsObjId(rv.resolutionValue, workObjId)) return true;
            if (rv.rejectionValue && valueMentionsObjId(rv.rejectionValue, workObjId)) return true;
            if (rv.boundCall) {
              if (valueMentionsObjId(rv.boundCall.target, workObjId)) return true;
              if (valueMentionsObjId(rv.boundCall.thisArg, workObjId)) return true;
              if (Array.isArray(rv.boundCall.args)) {
                for (let bi = 0; bi < rv.boundCall.args.length; bi++) {
                  if (valueMentionsObjId(rv.boundCall.args[bi], workObjId)) return true;
                }
              }
            }
            if (rv.refinedProps && typeof rv.refinedProps === 'object') {
              for (const pk in rv.refinedProps) {
                if (pk !== '_epoch' && valueMentionsObjId(rv.refinedProps[pk], workObjId)) return true;
              }
            }
          } else if (valueMentionsObjId(rv, workObjId)) {
            return true;
          }
        }
      }
      const rawCurHeap = D.overlayWithoutReadLog(curSt.heap);
      const delta = D.overlaysDelta(preInitRawHeap, rawCurHeap);
      for (const dk of delta.keys) {
        const dc = D.overlayGetRaw(rawCurHeap, dk);
        if (dc && cellMentionsObjId(dc, workObjId)) return true;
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
  
    let lastExitState = null;
    let lastExitVariants = null;
    let lastFn = null;
    let lastCachedReturn = null;
    let anyThrownVal = null;
    const valHasRefinedPropsCtor = (root, entryMutCount) => {
      if (!root || !ctx.gens.hasRefinements) return false;
      const epMap = ctx.gens.refinementEpoch;
      const wantEp = entryMutCount != null ? entryMutCount : (ctx.epochs.mutCount || 0);
      if (root.refinedProps && epMap.get(root.refinedProps) === wantEp) return true;
      if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return false;
      const st = [root];
      const seen = new Set();
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.refinedProps && epMap.get(v.refinedProps) === wantEp) return true;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) st.push(v.variants[i]);
        } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
          for (let i = 0; i < v.captures.length; i++) {
            const cv = v.captures[i] && v.captures[i].value;
            if (cv) st.push(cv);
          }
        }
      }
      return false;
    };
    const computeCtorReturn = (ctorFn, exitSt) => {
      if (!ctorFn || !exitSt || !ctorFn.returns || ctorFn.returns.length === 0) return null;
      let nonPrimRet = null;
      let hasPrimRet = false;
      for (const retReg of ctorFn.returns) {
        const v = D.getReg(exitSt, retReg);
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
      return nonPrimRet ? { nonPrimRet, hasPrimRet } : null;
    };
    for (const entry of chainEntries) {
      const fn = entry.fn;
      const closure = entry.closure;
      if (!ctx.walk.invokedFns) ctx.walk.invokedFns = new Set();
      ctx.walk.invokedFns.add(fn.id);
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
      const spreadTail = getSpreadTail(effectiveArgs);
      const restIdx = fn.restParamIndex != null ? fn.restParamIndex : -1;
      const normalParamCount = restIdx >= 0 ? restIdx : fn.params.length;
      for (let i = 0; i < normalParamCount && i < fn.params.length; i++) {
        const paramReg = fn.params[i];
        let argValue;
        if (spreadTail && i >= spreadTail.tailStart) {
          argValue = i < spreadTail.minLen
            ? spreadTail.tail
            : D.join(spreadTail.tail, D.concrete(undefined, undefined, loc));
        } else {
          argValue = effectiveArgs[i] || D.concrete(undefined, undefined, loc);
        }
        calleeInit = D.setReg(calleeInit, paramReg, argValue);
      }
      if (restIdx >= 0 && restIdx < fn.params.length) {
        const restParamReg = fn.params[restIdx];
        const tailArgs = effectiveArgs.slice(restIdx);
        const restObj = allocRestArray(ctx, newState, instr, tailArgs, loc, spreadTail, restIdx);
        calleeInit = writeHeapCell(calleeInit, restObj.objId, restObj.cell);
        calleeInit = D.setReg(calleeInit, restParamReg, restObj.ref);
      }
      // Compute fingerprint AFTER binding params and captures into calleeInit!
      const ctorArgsFp = buildArgsFingerprint(fn, calleeInit, closureCaptures, thisRef, false, effectiveArgs, true);
      const activeForInKey = typeof ctx.frame.activeForInKey === 'string' ? ctx.frame.activeForInKey : null;
      const isRecursiveCtor = !!(newState.callStack && newState.callStack.some(f => f && f.funcId === fn.id));
      const ctorFrame = {
        funcId: fn.id,
        argsFp: ctorArgsFp,
        callSiteId: instr._id,
        forInKey: activeForInKey,
        isRecursive: isRecursiveCtor,
        thisVal: thisRef,
        usesThis: !!(effectSummaryOf(ctx, fn).usesThis),
      };
      if (D.callStackContains(newState, ctorFrame)) continue;
      const ctorCallerPath = ctx.frame.path || null;
      if (ctorCallerPath) calleeInit = D.withPath(calleeInit, ctorCallerPath);
      calleeInit = D.pushCallStack(calleeInit, ctorFrame);

      const parentReadLog = newState.heap ? newState.heap._readLog : undefined;
      const parentSlotReadLog = ctx.frame.slotReadLog || null;
      const rawPreCtorHeap = D.overlayWithoutReadLog(calleeInit.heap);
      const ctorCacheAllowed = !fn.isGenerator &&
        (ctx.accept == null || ctx.accept.has(REASONS.SUMMARY_REUSED));
      let inputsHaveRefProps = false;
      if (ctx.gens.hasRefinements) {
        if (valHasRefinedPropsCtor(thisRef) || valHasRefinedPropsCtor(effectiveNewTarget)) {
          inputsHaveRefProps = true;
        }
        if (!inputsHaveRefProps && effectiveArgs) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) {
            if (valHasRefinedPropsCtor(effectiveArgs[ai])) { inputsHaveRefProps = true; break; }
          }
        }
        if (!inputsHaveRefProps && closureCaptures) {
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            if (valHasRefinedPropsCtor(closureCaptures[ci] && closureCaptures[ci].value)) {
              inputsHaveRefProps = true; break;
            }
          }
        }
      }
      const preEp = snapshotEpochs(ctx);
      const epochKey = epochCacheTag(preEp, inputsHaveRefProps);
      const pathKey = ctorCallerPath ? ctorCallerPath.expr : '';
      const ntTag = effectiveNewTarget ? ('|nt=' + D.valueFingerprint(effectiveNewTarget, true)) : '';
      const fkTag = activeForInKey ? ('|fk=' + activeForInKey) : '';
      const ctorFpKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=' + pathKey + epochKey + '|cs=' + instr._id + fkTag;
      const ctorFpAnyPKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=*' + epochKey + '|cs=' + instr._id + fkTag;

      const matchSlotSnap = (snap) => {
        if (!snap || snap.length === 0) return true;
        for (let si = 0; si < snap.length; si += 2) {
          const cur = readLiveSlotFrame(mergedLiveSlots, snap[si]);
          const prev = snap[si + 1];
          if (cur === prev) continue;
          if (!cur || !prev || !D.equals(cur, prev)) return false;
        }
        return true;
      };
      let ctorCacheHit = null;
      let ctorMissReason = null;
      const trackCtorMiss = !!(ctx && ctx.profiler);
      if (ctorCacheAllowed && fn._ctorSummaryCache) {
        if (trackCtorMiss && fn._ctorSummaryCache.size === 0) ctorMissReason = 'cold';
        let heapLookupCache = null;
        const readCellCached = (k) => {
          if (heapLookupCache) {
            const h = heapLookupCache.get(k);
            if (h !== undefined) return h === null ? undefined : h;
            const c = D.overlayGetRaw(rawPreCtorHeap, k);
            heapLookupCache.set(k, c === undefined ? null : c);
            return c;
          }
          return D.overlayGetRaw(rawPreCtorHeap, k);
        };
        const matchEntry = (ce) => {
          if (ce.requiredMutCount != null && ce.requiredMutCount !== preEp.mutCount) {
            if (trackCtorMiss) ctorMissReason = 'mutCountDiff';
            return false;
          }
          const snap = ce.readSnap;
          const hotIdx = ce._hotIdx || 0;
          if (hotIdx < snap.length) {
            const hc = readCellCached(snap[hotIdx]);
            const hCached = snap[hotIdx + 1];
            if (hc !== hCached && !D.cellsEquivalentForCache(hc, hCached)) {
              if (trackCtorMiss) ctorMissReason = 'heapCellDiff';
              return false;
            }
          }
          for (let si = 0; si < snap.length; si += 2) {
            if (si === hotIdx) continue;
            const curCell = readCellCached(snap[si]);
            const cachedCell = snap[si + 1];
            if (curCell !== cachedCell && !D.cellsEquivalentForCache(curCell, cachedCell)) {
              ce._hotIdx = si;
              if (trackCtorMiss) ctorMissReason = 'heapCellDiff';
              return false;
            }
          }
          if (!matchSlotSnap(ce.slotReadSnap)) {
            if (trackCtorMiss) ctorMissReason = 'slotDiff';
            return false;
          }
          return true;
        };
        const matchBucket = (bKey) => {
          const bucket = fn._ctorSummaryCache.get(bKey);
          if (!bucket) return null;
          if (!heapLookupCache) heapLookupCache = new Map();
          if (bucket.byFirst) {
            for (const [firstId, fpMap] of bucket.byFirst) {
              const curCell = readCellCached(firstId);
              const list = fpMap.get(D.cellCacheFingerprint(curCell));
              if (!list) {
                if (trackCtorMiss && !ctorMissReason) ctorMissReason = 'heapCellDiff';
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchEntry(list[bi])) return list[bi];
              }
            }
          }
          if (bucket.empty) {
            for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
              const ce = bucket.empty[bi];
              if (ce.requiredMutCount != null && ce.requiredMutCount !== preEp.mutCount) {
                if (trackCtorMiss) ctorMissReason = 'mutCountDiff';
                continue;
              }
              if (!matchSlotSnap(ce.slotReadSnap)) {
                if (trackCtorMiss) ctorMissReason = 'slotDiff';
                continue;
              }
              return ce;
            }
          }
          return null;
        };
        ctorCacheHit = matchBucket(ctorFpKey) || matchBucket(ctorFpAnyPKey);
        if (!ctorCacheHit && trackCtorMiss && !ctorMissReason) ctorMissReason = 'argsOrPathMiss';
      } else if (trackCtorMiss) {
        ctorMissReason = ctorCacheAllowed ? 'cold' : 'ineligible';
      }

      if (ctx && ctx.profiler) {
        if (ctorCacheHit) profilerRecordSummaryHit(ctx.profiler, fn);
        else profilerRecordSummaryMiss(ctx.profiler, fn, ctorMissReason);
      }
      if (ctorCacheHit) {
        if (ctorCacheHit.mutatedRefinements && ctx.gens.hasRefinements) {
          ctx.epochs.mutCount = (ctx.epochs.mutCount || 0) + 1;
        }
        if (parentReadLog !== undefined && ctorCacheHit.readSnap) {
          for (let si = 0; si < ctorCacheHit.readSnap.length; si += 2) {
            const rk = ctorCacheHit.readSnap[si];
            parentReadLog.add(rk);
            if (parentReadLog._full) parentReadLog._full.add(rk);
          }
        }
        if (parentSlotReadLog && ctorCacheHit.slotReadSnap) {
          for (let si = 0; si < ctorCacheHit.slotReadSnap.length; si += 2) {
            parentSlotReadLog.add(ctorCacheHit.slotReadSnap[si]);
          }
        }
        ctx.assumptions.raise(
          REASONS.SUMMARY_REUSED,
          'constructor call to `' + (fn.name || fn.id) + '` replayed from summary cache instead of walking fresh',
          loc
        );
        if (ctorCacheHit.writtenHeapKeys && ctx.alloc.singletonObjIds.size > 0) {
          for (let wi = 0; wi < ctorCacheHit.writtenHeapKeys.length; wi++) {
            const wk = ctorCacheHit.writtenHeapKeys[wi];
            if (D.overlayGetRaw(rawPreCtorHeap, wk)) {
              ctx.alloc.singletonObjIds.delete(wk);
              ctx.alloc.multiAllocObjIds.add(wk);
            }
          }
        }
        let nextHeap = rawPreCtorHeap;
        if (ctorCacheHit.writtenPatch && ctorCacheHit.writtenPatch.size > 0) {
          nextHeap = D.overlayMergeMap(nextHeap, ctorCacheHit.writtenPatch);
        }
        if (ctorCacheHit.deletedKeys) {
          for (let di = 0; di < ctorCacheHit.deletedKeys.length; di++) {
            nextHeap = D.overlayDelete(nextHeap, ctorCacheHit.deletedKeys[di]);
          }
        }
        if (parentReadLog !== undefined) nextHeap = D.overlayWithReadLog(nextHeap, parentReadLog);
        newState = D.withHeap(newState, nextHeap);
        lastExitState = null;
        lastExitVariants = null;
        lastFn = fn;
        lastCachedReturn = ctorCacheHit.ctorReturn;
        if (ctorCacheHit.thrownValue && ctorCacheHit.thrownValue.kind !== D.V.BOTTOM) {
          anyThrownVal = anyThrownVal ? D.join(anyThrownVal, ctorCacheHit.thrownValue) : ctorCacheHit.thrownValue;
          markEscapedArgsValue(ctx, ctorCacheHit.thrownValue, true);
          if (ctorCacheHit.alwaysThrows) {
            if (ctorCacheHit.thrownPatch && ctorCacheHit.thrownPatch.size > 0) {
              let th = D.overlayMergeMap(rawPreCtorHeap, ctorCacheHit.thrownPatch);
              if (parentReadLog !== undefined) th = D.overlayWithReadLog(th, parentReadLog);
              newState = D.withHeap(newState, th);
            }
            newState = finalizeFreshInitOnThrow(newState, ctorCacheHit.thrownValue);
            newState = markDefiniteThrow(ctx, newState, ctorCacheHit.thrownValue, loc);
            return { state: newState, value: D.bottom() };
          }
          if (ctorCacheHit.thrownPatch && ctorCacheHit.thrownPatch.size > 0) {
            let heapUpdates = null;
            for (const [k, tc] of ctorCacheHit.thrownPatch) {
              if (!tc) continue;
              const pc = D.overlayGet(rawPreCtorHeap, k);
              if (tc === pc) continue;
              const sc = D.overlayGet(newState.heap, k);
              if (tc === sc) continue;
              if (!pc || !sc) {
                const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
                if (merged !== sc) {
                  if (!heapUpdates) heapUpdates = new Map();
                  heapUpdates.set(k, merged);
                }
                continue;
              }
              if (!tc.fields) continue;
              let nf = null;
              for (const f in tc.fields) {
                const tv = tc.fields[f];
                const sv = sc.fields ? sc.fields[f] : undefined;
                if (tv === sv) continue;
                const pv = pc.fields ? pc.fields[f] : undefined;
                if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
                const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
                if (jv !== sv) {
                  if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
                  nf[f] = jv;
                }
              }
              if (nf) {
                const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
                if (!heapUpdates) heapUpdates = new Map();
                heapUpdates.set(k, updated);
              }
            }
            if (heapUpdates) {
              newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
            }
          }
          newState = D.addPendingThrown(newState, ctorCacheHit.thrownValue);
        } else if (ctorCacheHit.mayThrow) {
          newState = markMayThrow(newState);
        }
        continue;
      }

      const ctorReadLog = (ctorCacheAllowed || parentReadLog !== undefined) ? D.createReadLog() : null;
      const ctorSlotReadLog = (ctorCacheAllowed || parentSlotReadLog) ? new Set() : null;
      if (ctorReadLog) {
        calleeInit = D.withHeap(calleeInit, D.overlayWithReadLog(rawPreCtorHeap, ctorReadLog));
      }
      const savedFrame = pushFrameEnv(ctx, {
        activeForInKey: null,
        thisValue: thisRef,
        newTarget: effectiveNewTarget || D.concrete(undefined, undefined, loc),
        liveSlots: mergedLiveSlots,
        slotReadLog: ctorSlotReadLog,
        effectiveArgs: effectiveArgs,
        argsIds: null,
        sameValRegPairs: null,
      });
      const flowsBefore = ctx.epochs.flowEmit || 0;
      const cbsBefore = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const pathObsBefore = ctx.epochs.pathObs || 0;
      let calleeResult;
      try {
        const analyse = getAnalyseFunction(ctx);
        calleeResult = await analyse(ctx.module, fn, calleeInit, ctx);
      } finally {
        popFrameEnv(ctx, savedFrame);
      }
      if ((calleeResult && calleeResult.sliced) || ctx.step.instrSliced) {
        ctx.step.instrSliced = true;
        return { state, value: D.bottom(), sliced: true };
      }
      if (ctorReadLog && parentReadLog !== undefined) {
        if (ctorReadLog._fullScan) {
          parentReadLog._fullScan = true;
        } else {
          for (const rk of ctorReadLog) {
            parentReadLog.add(rk);
            if (!parentReadLog._full) continue;
            if (!ctorReadLog._full || ctorReadLog._full.has(rk)) {
              parentReadLog._full.add(rk);
            } else if (!parentReadLog._full.has(rk)) {
              const srcFields = ctorReadLog._fields ? ctorReadLog._fields.get(rk) : null;
              if (srcFields) {
                let dstFields = parentReadLog._fields.get(rk);
                if (!dstFields) {
                  dstFields = new Set();
                  parentReadLog._fields.set(rk, dstFields);
                }
                for (const fnm of srcFields) dstFields.add(fnm);
              } else {
                // Struct-only read in ctor: ensure parent tracks struct-only read (empty field set).
                if (!parentReadLog._fields.has(rk)) parentReadLog._fields.set(rk, new Set());
              }
            }
          }
        }
      }
      if (ctorSlotReadLog && parentSlotReadLog && ctorSlotReadLog.size > 0) {
        for (const sk of ctorSlotReadLog) parentSlotReadLog.add(sk);
      }
      const rawExitHeap = (calleeResult && calleeResult.exitState)
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      const rawThrownHeap = (calleeResult && calleeResult.thrownHeap)
        ? D.overlayWithoutReadLog(calleeResult.thrownHeap)
        : null;
      const ctorRet = (calleeResult && calleeResult.exitState)
        ? computeCtorReturn(fn, calleeResult.exitState)
        : null;
      const flowsAfter = ctx.epochs.flowEmit || 0;
      const cbsAfter = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const postEp = snapshotEpochs(ctx);
      if (ctorCacheAllowed && calleeResult && calleeResult.exitState &&
          !calleeResult.partial && !calleeResult.sliced && !(ctx.budget && ctx.budget.exceeded) &&
          flowsAfter === flowsBefore && cbsAfter === cbsBefore &&
          ctorReadLog && !ctorReadLog._fullScan &&
          epochCacheTag(postEp, inputsHaveRefProps) === epochKey) {
        let hasShapeSplit = false;
        if (!existedBefore && !useFreshInit && !ctorRet && calleeResult.exitVariants && calleeResult.exitVariants.length > 1) {
          let firstSig = null;
          for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
            const vs = calleeResult.exitVariants[vi];
            const c = vs && vs.heap ? D.overlayGet(vs.heap, workObjId) : null;
            if (!c || !c.fields) { firstSig = null; break; }
            const sig = Object.keys(c.fields).sort().join('\0') + '\x01' +
              (c.maybeAbsentFields && c.maybeAbsentFields.size > 0 ? Array.from(c.maybeAbsentFields).sort().join('\0') : '');
            if (firstSig === null) firstSig = sig;
            else if (firstSig !== sig) { hasShapeSplit = true; break; }
          }
        }
        if (!hasShapeSplit) {
          let readCellHasRefProps = false;
          let slotReadSnap = null;
          if (ctorSlotReadLog && ctorSlotReadLog.size > 0) {
            slotReadSnap = new Array(ctorSlotReadLog.size * 2);
            let ssi = 0;
            for (const sk of ctorSlotReadLog) {
              const sv = readLiveSlotFrame(mergedLiveSlots, sk);
              if (!inputsHaveRefProps && ctx.gens.hasRefinements && sv && valHasRefinedPropsCtor(sv, preEp.mutCount)) {
                readCellHasRefProps = true;
              }
              slotReadSnap[ssi++] = sk;
              slotReadSnap[ssi++] = sv;
            }
          }
          const fpKeys = new Set(ctorReadLog);
          const writtenHeapKeys = rawExitHeap ? Array.from(D.overlaysDelta(rawPreCtorHeap, rawExitHeap).keys) : [];
          let writtenPatch = null;
          let deletedKeys = null;
          if (writtenHeapKeys.length > 0) {
            writtenPatch = new Map();
            for (let wi = 0; wi < writtenHeapKeys.length; wi++) {
              const wk = writtenHeapKeys[wi];
              fpKeys.add(wk);
              const nv = D.overlayGetRaw(rawExitHeap, wk);
              if (nv === undefined) {
                if (!deletedKeys) deletedKeys = [];
                deletedKeys.push(wk);
              } else {
                writtenPatch.set(wk, nv);
              }
            }
          }
          let thrownPatch = null;
          if (rawThrownHeap && rawThrownHeap !== rawPreCtorHeap) {
            const tKeys = Array.from(D.overlaysDelta(rawPreCtorHeap, rawThrownHeap).keys);
            if (tKeys.length > 0) {
              thrownPatch = new Map();
              for (let ti = 0; ti < tKeys.length; ti++) {
                const tk = tKeys[ti];
                fpKeys.add(tk);
                const tv = D.overlayGetRaw(rawThrownHeap, tk);
                if (tv !== undefined) thrownPatch.set(tk, tv);
              }
            }
          }
          const readSnap = new Array(fpKeys.size * 2);
          let si = 0;
          for (const rk of fpKeys) {
            const rc = D.overlayGetRaw(rawPreCtorHeap, rk);
            if (!inputsHaveRefProps && ctx.gens.hasRefinements && rc && rc.fields) {
              for (const fk in rc.fields) {
                if (valHasRefinedPropsCtor(rc.fields[fk], preEp.mutCount)) { readCellHasRefProps = true; break; }
              }
            }
            readSnap[si++] = rk;
            readSnap[si++] = rc;
          }
          const ctorHasThrown = !!(calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM);
          const pathInvariant = (ctx.epochs.pathObs || 0) === pathObsBefore && !ctorHasThrown;
          const ce = {
            writtenHeapKeys: writtenHeapKeys.length > 0 ? writtenHeapKeys : null,
            writtenPatch,
            deletedKeys,
            thrownPatch,
            readSnap,
            slotReadSnap,
            requiredMutCount: readCellHasRefProps ? preEp.mutCount : null,
            mutatedRefinements: postEp.mutCount !== preEp.mutCount,
            _hotIdx: 0,
            ctorReturn: ctorRet,
            thrownValue: calleeResult.thrownValue || null,
            alwaysThrows: !!calleeResult.alwaysThrows,
            mayThrow: !!calleeResult.mayThrow,
          };
          if (!fn._ctorSummaryCache) fn._ctorSummaryCache = new Map();
          const storeKey = pathInvariant ? ctorFpAnyPKey : ctorFpKey;
          let bucket = fn._ctorSummaryCache.get(storeKey);
          if (!bucket) {
            bucket = { byFirst: null, empty: null };
            fn._ctorSummaryCache.set(storeKey, bucket);
          }
          if (readSnap.length >= 2) {
            if (!bucket.byFirst) bucket.byFirst = new Map();
            const firstId = readSnap[0];
            let fpMap = bucket.byFirst.get(firstId);
            if (!fpMap) { fpMap = new Map(); bucket.byFirst.set(firstId, fpMap); }
            const firstFp = D.cellCacheFingerprint(readSnap[1]);
            let list = fpMap.get(firstFp);
            if (!list) { list = []; fpMap.set(firstFp, list); }
            list.push(ce);
          } else {
            if (!bucket.empty) bucket.empty = [];
            bucket.empty.push(ce);
          }
        }
      }
      const preCtorHeap = rawPreCtorHeap;
      if (rawExitHeap) {
        const nextHeap = parentReadLog !== undefined
          ? D.overlayWithReadLog(rawExitHeap, parentReadLog)
          : rawExitHeap;
        newState = D.withHeap(newState, nextHeap);
        lastExitState = calleeResult.exitState;
        lastExitVariants = calleeResult.exitVariants || null;
        lastFn = fn;
        lastCachedReturn = null;
      }
      if (calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM) {
        anyThrownVal = anyThrownVal ? D.join(anyThrownVal, calleeResult.thrownValue) : calleeResult.thrownValue;
        markEscapedArgsValue(ctx, calleeResult.thrownValue, true);
        if (calleeResult.alwaysThrows) {
          if (rawThrownHeap) {
            const nextTh = parentReadLog !== undefined
              ? D.overlayWithReadLog(rawThrownHeap, parentReadLog)
              : rawThrownHeap;
            newState = D.withHeap(newState, nextTh);
          }
          newState = finalizeFreshInitOnThrow(newState, calleeResult.thrownValue);
          newState = markDefiniteThrow(ctx, newState, calleeResult.thrownValue, loc);
          return { state: newState, value: D.bottom() };
        }
        if (rawThrownHeap && rawThrownHeap !== newState.heap) {
          const tDelta = D.overlaysDelta(rawThrownHeap, preCtorHeap);
          let heapUpdates = null;
          for (const k of tDelta.keys) {
            const tc = D.overlayGet(rawThrownHeap, k);
            if (!tc) continue;
            const pc = D.overlayGet(preCtorHeap, k);
            if (tc === pc) continue;
            const sc = D.overlayGet(newState.heap, k);
            if (tc === sc) continue;
            if (!pc || !sc) {
              const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
              if (merged !== sc) {
                if (!heapUpdates) heapUpdates = new Map();
                heapUpdates.set(k, merged);
              }
              continue;
            }
            if (!tc.fields) continue;
            let nf = null;
            for (const f in tc.fields) {
              const tv = tc.fields[f];
              const sv = sc.fields ? sc.fields[f] : undefined;
              if (tv === sv) continue;
              const pv = pc.fields ? pc.fields[f] : undefined;
              if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
              const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
              if (jv !== sv) {
                if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
                nf[f] = jv;
              }
            }
            if (nf) {
              const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
              if (!heapUpdates) heapUpdates = new Map();
              heapUpdates.set(k, updated);
            }
          }
          if (heapUpdates) {
            newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
          }
        }
        newState = D.addPendingThrown(newState, calleeResult.thrownValue);
      } else if (calleeResult && calleeResult.mayThrow) {
        newState = markMayThrow(newState);
      }
    }
  
    // JS `new` semantics: if the constructor explicitly returns a
    // non-primitive object / closure, that return value replaces `this`.
    let resultVal = thisRef;
    const effCtorReturn = lastCachedReturn || computeCtorReturn(lastFn, lastExitState);
    if (effCtorReturn && effCtorReturn.nonPrimRet) {
      resultVal = effCtorReturn.hasPrimRet
        ? D.join(thisRef, effCtorReturn.nonPrimRet)
        : effCtorReturn.nonPrimRet;
    }

    if (useFreshInit) {
      if (!didWorkObjEscape(newState, anyThrownVal, resultVal)) {
        const builtCell = D.overlayGet(newState.heap, workObjId);
        const curOrigCell = D.overlayGet(newState.heap, objId);
        const foldedHeap = D.overlayDelete(newState.heap, workObjId);
        const foldedDyn = newState.dynIdx ? D.invalidateDynIdxForObj(newState.dynIdx, workObjId) : null;
        newState = D.deriveState(newState, { heap: foldedHeap, dynIdx: foldedDyn });
        if (builtCell) {
          const summaryBuilt = builtCell.isSummary
            ? builtCell
            : Object.freeze(Object.assign({}, builtCell, { isSummary: true }));
          const foldedCell = curOrigCell
            ? D.joinObject(curOrigCell, summaryBuilt, null, null, { typeDB: ctx.typeDB }, D.join)
            : summaryBuilt;
          newState = replaceHeapCell(newState, objId, foldedCell, false);
        }
        const rewriteFreshRef = (v) => {
          if (!v || v.kind !== D.V.OBJECT || v.objId !== workObjId) return v;
          let r = D.objectRef(objId, v.typeName || typeName, v.provenance || loc, v.labels);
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
        lastExitState && lastExitVariants && lastExitVariants.length > 1) {
      // Preserve correlated own-property shapes of freshly constructed, non-escaped
      // instances across constructor exitVariants (e.g. `{ 0: elem, length: 1 }` vs
      // `{}` inheriting `length: 0`, or `{ ok: true, value }` vs `{ ok: false, error }`)
      // by returning a Disjunct of shape-partitioned heap cells rather than smashing
      // distinct shapes into one cell with `maybeAbsentFields`.
      const shapeGroups = new Map();
      let allHaveCell = true;
      for (let vi = 0; vi < lastExitVariants.length; vi++) {
        const vs = lastExitVariants[vi];
        const c = vs && vs.heap ? D.overlayGet(vs.heap, objId) : null;
        if (!c || !c.fields) { allHaveCell = false; break; }
        const ownKeys = Object.keys(c.fields).sort().join('\0');
        const maKeys = c.maybeAbsentFields && c.maybeAbsentFields.size > 0
          ? Array.from(c.maybeAbsentFields).sort().join('\0')
          : '';
        const sig = ownKeys + '\x01' + maKeys;
        const prev = shapeGroups.get(sig);
        shapeGroups.set(sig, prev ? D.joinObject(prev, c, null, null, { typeDB: ctx.typeDB }) : c);
      }
      if (allHaveCell && shapeGroups.size > 1 && !didWorkObjEscape(newState, anyThrownVal, resultVal)) {
        // Remove the unreferenced unsplit cell so subsequent invocations at the
        // same call site see `!existedBefore` and continue partitioning by shape.
        const splitHeap = D.overlayDelete(newState.heap, objId);
        const splitDyn = newState.dynIdx ? D.invalidateDynIdxForObj(newState.dynIdx, objId) : null;
        newState = D.deriveState(newState, { heap: splitHeap, dynIdx: splitDyn });
        const sortedGroups = Array.from(shapeGroups.entries()).sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
        const splitRefs = [];
        for (let gi = 0; gi < sortedGroups.length; gi++) {
          const groupCell = sortedGroups[gi][1];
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

  // expandSpreadArgs — expand SpreadElement positions in a call's
  // argument list into positional arguments, invoking ECMAScript iteration
  // (`materializeCustomIterable`) for custom iterables and Proxies, and
  // attaching WeakMap widened-tail metadata whenever an unknown-length
  // iterable is spread.
  async function expandSpreadArgs(ctx, state, instr, argValues, spreadAt, loc, opts) {
    if (!spreadAt || spreadAt.length === 0) return { state, args: argValues, threw: false };
    const arrayLike = !!(opts && opts.arrayLike);
    const out = [];
    const spreadSet = new Set(spreadAt);
    let hasWidened = false;
    let tailStart = 0;
    let minLen = 0;
    let widenedTail = null;
    const addWidened = (val, addMin) => {
      if (!hasWidened) {
        hasWidened = true;
        tailStart = out.length;
      }
      minLen += addMin;
      widenedTail = widenedTail ? D.join(widenedTail, val) : val;
    };

    const expandSingleVariant = async (v, tagIdx) => {
      if (!v || v.kind === D.V.BOTTOM) return { kind: 'throw' };
      if (arrayLike) {
        // ECMA-262 §7.3.19 CreateListFromArrayLike: non-objects throw TypeError.
        if (isDefinitelyNonIterablePrim(v, false)) return { kind: 'throw' };
        if (v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(state.heap, v.objId);
          if (cell && cell.kind !== 'Proxy' && cell.fields) {
            const info = inspectArrayCell(cell);
            if (info.exactLen !== null && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any')) {
              const items = [];
              for (let j = 0; j < info.exactLen; j++) {
                const k = String(j);
                let el;
                if (cell.getters && hasOwn(cell.getters, k)) {
                  const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[k], v, [], loc);
                  state = gr.state;
                  el = gr.value;
                } else {
                  el = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
                }
                if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) {
                  el = D.join(el, D.concrete(undefined, undefined, loc));
                }
                items.push(el);
              }
              return { kind: 'exact', items };
            }
            let tail = info.joinedElems || D.cellMeta(cell, 'any') || null;
            if (cell.getters) {
              for (const gk in cell.getters) {
                if (!/^\d+$/.test(gk)) continue;
                const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[gk], v, [], loc);
                state = gr.state;
                tail = tail ? D.join(tail, gr.value) : gr.value;
              }
            }
            if (!tail) tail = D.opaque([], null, loc);
            const loLen = (cell.fields.length && cell.fields.length.kind === D.V.INTERVAL && cell.fields.length.lo > 0)
              ? Math.floor(cell.fields.length.lo) : 0;
            return { kind: 'widened', prefix: [], tail, minLen: loLen, mayThrow: false };
          }
        }
        const reached = collectReachableHeapTaint(state, [v]);
        return {
          kind: 'widened',
          prefix: [],
          tail: D.opaque(reached.chainIds, null, loc, reached.labels),
          minLen: 0,
          mayThrow: true,
        };
      }

      if (v.kind === D.V.CONCRETE) {
        if (typeof v.value === 'string') {
          const items = [];
          for (const cp of v.value) {
            let ch = D.concrete(cp, 'string', loc, v.labels);
            if (v.assumptionIds) ch = D.withAssumptionIds(ch, v.assumptionIds);
            if (v.sanitizedFor) ch = D.withSanitizedFor(ch, v.sanitizedFor);
            items.push(ch);
          }
          return { kind: 'exact', items };
        }
        if (v.value === null || v.value === undefined || typeof v.value !== 'object') {
          return { kind: 'throw' };
        }
      }
      if (isDefinitelyNonIterablePrim(v, true)) {
        return { kind: 'throw' };
      }
      if ((v.kind === D.V.OPAQUE && v.typeName === 'String') || v.kind === D.V.STR_PATTERN) {
        return {
          kind: 'widened',
          prefix: [],
          tail: D.opaque(v.assumptionIds || [], 'String', loc, v.labels),
          minLen: 0,
          mayThrow: false,
        };
      }
      const web = collectWebPairEntries(ctx, state, v, loc);
      if (web) {
        const wc = (v.kind === D.V.OBJECT && v.objId) ? D.overlayGet(state.heap, v.objId) : null;
        const isExact = !web.hasTainted && !(wc && (
          (wc.maybeAbsentEntries && wc.maybeAbsentEntries.size > 0) ||
          D.cellMeta(wc, 'any') || D.cellMeta(wc, 'keys') || D.cellMeta(wc, 'tainted')
        ));
        if (isExact) {
          const items = [];
          for (let j = 0; j < web.entries.length; j++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'spwp' + tagIdx + '_' + j, [web.entries[j].key, web.entries[j].val], 2, loc
            );
            state = pair.state;
            items.push(pair.ref);
          }
          return { kind: 'exact', items };
        }
        let jKey = wc ? (D.cellMeta(wc, 'keys') || null) : null;
        let jVal = wc ? (D.cellMeta(wc, 'any') || null) : null;
        for (let j = 0; j < web.entries.length; j++) {
          jKey = jKey ? D.join(jKey, web.entries[j].key) : web.entries[j].key;
          jVal = jVal ? D.join(jVal, web.entries[j].val) : web.entries[j].val;
        }
        if (web.hasTainted) {
          const tv = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
          jKey = jKey ? D.join(jKey, tv) : tv;
          jVal = jVal ? D.join(jVal, tv) : tv;
        }
        const dynPair = allocArrayFromValues(
          ctx, state, instr, 'spwpd' + tagIdx,
          [jKey || D.opaque([], 'String', loc), jVal || D.opaque([], 'String', loc)], 2, loc
        );
        state = dynPair.state;
        return { kind: 'widened', prefix: [], tail: dynPair.ref, minLen: 0, mayThrow: false };
      }
      if (v.kind === D.V.OBJECT && v.objId) {
        const cell = D.overlayGet(state.heap, v.objId);
        if (cell && (isSetCell(v, cell) || isGeneratorCell(v, cell))) {
          const se = collectSetElements(cell);
          if (se.exact) return { kind: 'exact', items: se.items };
          let tail = D.cellMeta(cell, 'any') || null;
          for (let j = 0; j < se.items.length; j++) {
            tail = tail ? D.join(tail, se.items[j]) : se.items[j];
          }
          if (!tail) tail = D.opaque([], null, loc);
          return { kind: 'widened', prefix: [], tail, minLen: 0, mayThrow: false };
        }
        if (cell && isMapCell(v, cell)) {
          const me = collectMapEntries(cell, loc);
          const isExact = !me.hasDynamic && !(cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0);
          if (isExact) {
            const items = [];
            for (let j = 0; j < me.entries.length; j++) {
              const pair = allocArrayFromValues(
                ctx, state, instr, 'spmp' + tagIdx + '_' + j, [me.entries[j].key, me.entries[j].val], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
            return { kind: 'exact', items };
          }
          let jKey = D.cellMeta(cell, 'keys') || null;
          let jVal = D.cellMeta(cell, 'any') || null;
          for (let j = 0; j < me.entries.length; j++) {
            jKey = jKey ? D.join(jKey, me.entries[j].key) : me.entries[j].key;
            jVal = jVal ? D.join(jVal, me.entries[j].val) : me.entries[j].val;
          }
          const dynPair = allocArrayFromValues(
            ctx, state, instr, 'spmpd' + tagIdx,
            [jKey || D.opaque([], null, loc), jVal || D.opaque([], null, loc)], 2, loc
          );
          state = dynPair.state;
          return { kind: 'widened', prefix: [], tail: dynPair.ref, minLen: 0, mayThrow: false };
        }
        if (cell && (isArrayCell(v, cell) || cell.kind === 'Arguments' || cell.kind === 'TypedArray') && cell.fields) {
          const info = inspectArrayCell(cell);
          if (info.exactLen !== null && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'any')) {
            const items = [];
            for (let j = 0; j < info.exactLen; j++) {
              const k = String(j);
              let el;
              if (cell.getters && hasOwn(cell.getters, k)) {
                const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[k], v, [], loc);
                state = gr.state;
                el = gr.value;
              } else {
                el = hasOwn(info.fields, k) ? info.fields[k] : D.concrete(undefined, undefined, loc);
              }
              if (cell.maybeAbsentFields && cell.maybeAbsentFields.has(k)) {
                el = D.join(el, D.concrete(undefined, undefined, loc));
              }
              items.push(el);
            }
            return { kind: 'exact', items };
          }
          let tail = info.joinedElems || D.cellMeta(cell, 'any') || null;
          if (cell.getters) {
            for (const gk in cell.getters) {
              if (!/^\d+$/.test(gk)) continue;
              const gr = await invokeCalleeValue(ctx, state, instr, cell.getters[gk], v, [], loc);
              state = gr.state;
              tail = tail ? D.join(tail, gr.value) : gr.value;
            }
          }
          if (!tail) tail = D.opaque([], null, loc);
          const loLen = (cell.fields.length && cell.fields.length.kind === D.V.INTERVAL && cell.fields.length.lo > 0)
            ? Math.floor(cell.fields.length.lo) : 0;
          return { kind: 'widened', prefix: [], tail, minLen: loLen, mayThrow: false };
        }
        if (cell) {
          const customIt = await materializeCustomIterable(ctx, state, instr, v, false, loc);
          if (customIt) {
            state = customIt.state;
            if (customIt.exact) return { kind: 'exact', items: customIt.items };
            let tail = null;
            for (let j = 0; j < customIt.items.length; j++) {
              tail = tail ? D.join(tail, customIt.items[j]) : customIt.items[j];
            }
            if (!tail) tail = D.opaque([], null, loc);
            return { kind: 'widened', prefix: [], tail, minLen: 0, mayThrow: false };
          }
        }
      }
      const reached = collectReachableHeapTaint(state, [v]);
      return {
        kind: 'widened',
        prefix: [],
        tail: D.opaque(reached.chainIds, null, loc, reached.labels),
        minLen: 0,
        mayThrow: true,
      };
    };

    for (let i = 0; i < argValues.length; i++) {
      if (!spreadSet.has(i)) {
        out.push(argValues[i]);
        if (!hasWidened) minLen++;
        else addWidened(argValues[i], 1);
        continue;
      }
      const src = unwrapPromiseValue(argValues[i]);
      const variants = (src && src.kind === D.V.DISJUNCT && Array.isArray(src.variants))
        ? src.variants : [src];
      const okRes = [];
      let throwsCount = 0;
      let anyMayThrow = false;
      for (let vi = 0; vi < variants.length; vi++) {
        const vv = variants[vi];
        const res = await expandSingleVariant(vv, i + '_' + vi);
        if (res.kind === 'throw') {
          throwsCount++;
        } else {
          if (vv && vv._via && vv._via.length > 0) {
            if (res.kind === 'exact' && Array.isArray(res.items)) {
              res.items = res.items.map(it => D.attachViaIfFlowCarrier(it, vv._via));
            } else if (res.kind === 'widened') {
              if (Array.isArray(res.prefix)) res.prefix = res.prefix.map(it => D.attachViaIfFlowCarrier(it, vv._via));
              if (res.tail) res.tail = D.attachViaIfFlowCarrier(res.tail, vv._via);
            }
          }
          if (res.mayThrow) anyMayThrow = true;
          okRes.push(res);
        }
      }
      if (okRes.length === 0) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, args: out, threw: true };
      }
      if (throwsCount > 0 || anyMayThrow) {
        state = markMayThrow(state);
      }
      let allExact = true;
      let sharedLen = null;
      for (let k = 0; k < okRes.length; k++) {
        if (okRes[k].kind !== 'exact') { allExact = false; break; }
        if (sharedLen === null) sharedLen = okRes[k].items.length;
        else if (sharedLen !== okRes[k].items.length) { allExact = false; break; }
      }
      if (allExact && sharedLen !== null) {
        for (let j = 0; j < sharedLen; j++) {
          let joined = null;
          for (let k = 0; k < okRes.length; k++) {
            const el = okRes[k].items[j];
            joined = joined ? D.join(joined, el) : el;
          }
          const v = joined || D.concrete(undefined, undefined, loc);
          out.push(v);
          if (!hasWidened) minLen++;
          else addWidened(v, 1);
        }
        continue;
      }
      // Mixed lengths or widened iterable: preserve any shared exact prefix,
      // then switch into widened-tail mode.
      let sharedPrefix = 0;
      if (!hasWidened) {
        sharedPrefix = Infinity;
        for (let k = 0; k < okRes.length; k++) {
          const pLen = okRes[k].kind === 'exact' ? okRes[k].items.length : okRes[k].prefix.length;
          if (pLen < sharedPrefix) sharedPrefix = pLen;
        }
        if (!Number.isFinite(sharedPrefix)) sharedPrefix = 0;
        for (let j = 0; j < sharedPrefix; j++) {
          let joined = null;
          for (let k = 0; k < okRes.length; k++) {
            const el = okRes[k].kind === 'exact' ? okRes[k].items[j] : okRes[k].prefix[j];
            joined = joined ? D.join(joined, el) : el;
          }
          out.push(joined || D.concrete(undefined, undefined, loc));
          minLen++;
        }
      }
      let vMinRest = Infinity;
      let restJoined = null;
      for (let k = 0; k < okRes.length; k++) {
        const r = okRes[k];
        if (r.kind === 'exact') {
          const rem = Math.max(0, r.items.length - sharedPrefix);
          if (rem < vMinRest) vMinRest = rem;
          for (let j = sharedPrefix; j < r.items.length; j++) {
            restJoined = restJoined ? D.join(restJoined, r.items[j]) : r.items[j];
          }
        } else {
          const rem = Math.max(0, r.minLen - sharedPrefix);
          if (rem < vMinRest) vMinRest = rem;
          for (let j = sharedPrefix; j < r.prefix.length; j++) {
            restJoined = restJoined ? D.join(restJoined, r.prefix[j]) : r.prefix[j];
          }
          if (r.tail) {
            restJoined = restJoined ? D.join(restJoined, r.tail) : r.tail;
          }
        }
      }
      if (!Number.isFinite(vMinRest)) vMinRest = 0;
      const tailVal = restJoined || D.concrete(undefined, undefined, loc);
      addWidened(tailVal, vMinRest);
      out.push(tailVal);
    }
    if (hasWidened) {
      withSpreadTail(out, widenedTail, tailStart, minLen);
    }
    return { state, args: out, threw: false };
  }

  // allocRestArray — create an Array-shaped heap cell keyed by call site.
  // When `spreadTail` is present, emits a widened Array with `length: [minLen, ∞]`
  // and `meta.any = spreadTail.tail` after any exact leading elements.
  function allocRestArray(ctx, state, instr, values, loc, spreadTail, restIdx) {
    const objId = siteObjId(ctx, state, instr, 'r');
    const fields = Object.create(null);
    if (spreadTail) {
      const rIdx = restIdx || 0;
      const restTailStart = Math.max(0, spreadTail.tailStart - rIdx);
      const restMinLen = Math.max(0, spreadTail.minLen - rIdx);
      for (let i = 0; i < restTailStart && i < values.length; i++) {
        fields[String(i)] = values[i];
      }
      fields.length = D.interval(restMinLen, Infinity, loc, undefined, true);
      const cell = Object.freeze({
        kind: 'Array',
        fields: Object.freeze(fields),
        meta: Object.freeze({
          widened: D.concrete(true, 'boolean', loc),
          any: spreadTail.tail,
        }),
        typeName: 'Array',
        origin: loc,
      });
      const ref = D.objectRef(objId, 'Array', loc);
      return { objId, cell, ref };
    }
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
