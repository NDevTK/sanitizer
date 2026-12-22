// transfer/interproc.js — interprocedural call dispatch, k-CFA summary caching
// (keyed by EffectSummary + structured ctx epoch snapshots), Promise boxes,
// channels, callbacks, and entry-point registration.
//
// Strictly iterative, zero silent catches, zero circular requires (wired via
// createInterproc(deps) from transfer.js).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const SMT = require('../smt.js');
const { REASONS } = require('../assumptions.js');
const TDB = require('../typedb.js');
const { effectSummaryOf, snapshotEpochs, epochCacheTag } = require('./effects.js');
const { pushFrameEnv, popFrameEnv } = require('./frame-env.js');
const { getFunctionById } = require('./primitives.js');
const GEN = require('../generations.js');
const { checkBudget, profilerRecordRecFixpoint, profilerRecordRecNonCutoff, profilerNeedsMissDetail, profilerRecordOpaqueCall } = require('../pipeline/context.js');
const {
  findOutermostRecFixpointFrame,
  resolveEffectiveHeadRf,
  getOrCreateSccObs,
  findEnclosingSccHead,
  computeStaticUsedParams,
  getRootFrameReachable,
  snapshotAncestorRecCutoffs,
  snapshotCtxForRecPass,
  rollbackCtxForRecPass,
  valueHasLiveEpochRefinedProps,
  valueFlowMetaSig,
  createRecPassObs,
  cloneRecPassObs,
  mergeRecPassObs,
  recordRecPassObservation,
  recSummarySubsumes,
  widenRecSummary,
  valHasKeyOwnerTokens,
  remapValKeyOwners,
  remapCellKeyOwners,
  remapFieldDeltaKeyOwners,
  remapHeapDeltaKeyOwners,
  shouldMintParamValId,
  attachParamValId,
  collectValIdsFromVal,
  collectValIdsFromCell,
  remapValIdInVal,
  remapValIdInCell,
  remapValIdInFieldDelta,
  remapValIdInHeapKeys,
} = require('./interproc/recursion-helpers.js');
const { createPromiseHelpers } = require('./interproc/promises.js');
const { createBuiltinDispatch } = require('./interproc/builtin-dispatch.js');
const { createCallbackHelpers } = require('./interproc/callbacks.js');
const { handleRecursionCutoff } = require('./interproc/recursion-cutoff.js');
const { storeCallSummary } = require('./interproc/summary-store.js');
const { lookupCallSummary } = require('./interproc/summary-lookup.js');
const { computeFreshExitSplits } = require('./interproc/exit-splits.js');
const { buildCallReturn } = require('./interproc/call-return.js');
function createInterproc(deps) {
  const {
    unwrapPromiseValue,
    collectReachableHeapTaint, getAnalyseFunction,
    getCapturedSlotKeySet, currentEnvCellId,
    markMayThrow, markDefiniteThrow, markEscapedArgsValue,
    recordCallTaintEscapes, unresolvedCalleeReason, isDefinitelyNotCallable, resolveCallReturnViaDB,
    applyCallWrites, siteObjId, getSpreadTail, withSpreadTail, allocRestArray, writeHeapCell,
    maybeEmitSinkFlowForCall,
    allocArrayFromValues, applyBuiltinMethodCall,
    resolveProxyChain, propLookupForVariant, writeHeapMeta,
    valueStaysInJsonClosure, protoCellStaysInJsonClosure,
    resolveOwnKeyRefToken, resolveSummaryArrRegToken, canonicalSregRoot, isObjIdDeadGarbage,
    implicitCallInstr, applyOpaqueCallArgEffects,
  } = deps;

  const {
    wrapPromiseValue, promiseBoxFor, promiseResolverValues, withPromiseBox,
    derivedPromiseBox, linkPromisePassThrough, userThenOf, promiseResolvedWith,
    settlePromiseBox, promiseBoxFingerprint, noteAwaitRead, hasStaleAwaitReads,
    promiseBoxRoots,
  } = createPromiseHelpers(deps, {
    invokeCalleeValue,
  });

  const {
    objectToStringTagSingle, objectToStringTag, dispatchBuiltinBoundMethod, arrayLikeView,
  } = createBuiltinDispatch(deps, {
    invokeCalleeValue,
  });

  const {
    channelKeyForTarget, resolveCallableTargets, registerChannelListener,
    maybeRegisterOnEventHandler, walkCallbackArgs, defaultEventTypeFor,
    resolveCaptureValue, readLiveSlotFrame, lookupCallerLiveSlot,
    callerShadowsLiveSlot, buildMergedLiveSlots, registerCallable,
    registerEntryPoints, entryPointValue, entryPointLoc, registerEntryCallable,
    registerEntryClass, clearThrowRegs, walkCallback, refineEventParam,
    buildCallbackInitState, callbackFirstArg, callbackRuntimeArgs, walkRegisteredCallback,
  } = createCallbackHelpers(deps, {
    buildArgsFingerprint, unwrapBoundCall, wrapPromiseValue,
    derivedPromiseBox, settlePromiseBox, invokeCalleeValue,
  });
  function buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effectiveArgs, ignoreAssumptions, staticUsedParams) {
    let base = '';
    const paramCount = calleeFn.params ? calleeFn.params.length : 0;
    let paramFps = null;
    if (calleeFn.params) {
      paramFps = new Array(calleeFn.params.length);
      const p = ['p='];
      for (let i = 0; i < calleeFn.params.length; i++) {
        const pf = (staticUsedParams && i < staticUsedParams.length && !staticUsedParams[i])
          ? '*'
          : D.valueFingerprint(D.getReg(calleeInit, calleeFn.params[i]), ignoreAssumptions);
        paramFps[i] = pf;
        p.push(pf, ',');
      }
      base = p.join('');
    }
    let extraArgsPart = '';
    const usesExtraArgs = !!(calleeFn && (calleeFn.usesArguments || calleeFn.hasDirectEval || calleeFn.restParamIndex != null));
    if (usesExtraArgs && effectiveArgs && effectiveArgs.length > paramCount) {
      const ea = ['|ea='];
      for (let i = paramCount; i < effectiveArgs.length; i++) {
        ea.push(D.valueFingerprint(effectiveArgs[i], ignoreAssumptions), ',');
      }
      extraArgsPart = ea.join('');
      base += extraArgsPart;
    }
    let caps = '';
    if (closureCaptures && closureCaptures.length > 0) {
      const cp = ['|c='];
      for (let i = 0; i < closureCaptures.length; i++) {
        const c = closureCaptures[i];
        if (!c) continue;
        const v = c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : null;
        cp.push(D.valueFingerprint(v, ignoreAssumptions), ',');
      }
      caps = cp.join('');
    }
    const thisPart = thisValue ? ('|t=' + D.valueFingerprint(thisValue, ignoreAssumptions)) : '';
    return {
      full: base + caps + thisPart,
      noCaps: base + thisPart,
      noThis: base + caps,
      paramFps,
      extraArgsPart,
      capsPart: caps,
      thisPart,
    };
  }

  function buildArgsFingerprint(calleeFn, calleeInit, closureCaptures, thisValue, includeHeap, effectiveArgs, ignoreAssumptions, ctx) {
    const fp = buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effectiveArgs, ignoreAssumptions).full;
    return includeHeap ? (fp + '|h=' + heapIdentityTag(ctx, calleeInit.heap)) : fp;
  }

  // Assign a stable, per-run id + in-place mutation epoch to each heap
  // overlay object. Unfrozen intra-block mutations bump `o._ver`, so a
  // heap write between two calls in the same basic block always
  // invalidates the summary cache key.
  function heapIdentityTag(ctx, heap) {
    if (!heap || !ctx) return '0';
    let idMap = ctx._heapIdMap;
    if (!idMap) { idMap = new WeakMap(); ctx._heapIdMap = idMap; }
    const nextId = () => {
      const id = ctx._nextHeapId || 1;
      ctx._nextHeapId = id + 1;
      return id;
    };
    if (heap._trie !== undefined) {
      if (heap._mutable && heap.own && heap.own.size > 0) {
        let id = idMap.get(heap);
        if (id == null) { id = nextId(); idMap.set(heap, id); }
        return 'm' + id + ':' + (heap._ver || 0);
      }
      const keyObj = heap._trie || heap;
      let id = idMap.get(keyObj);
      if (id == null) { id = nextId(); idMap.set(keyObj, id); }
      return id + ':0';
    }
    let o = heap;
    while (o && o.own && o.own.size === 0 && o.parent) o = o.parent;
    if (!o) return '0';
    let id = idMap.get(o);
    if (id == null) {
      id = nextId();
      idMap.set(o, id);
    }
    return id + ':' + (o._ver || 0);
  }

  // True iff `candidate` adds no writes over `base` —
  // i.e. same persistent trie root (and empty mutable overlays).
  function isEmptyOverlayOver(candidate, base) {
    if (candidate === base) return true;
    if (!candidate || !base) return false;
    if (candidate._trie !== undefined && base._trie !== undefined) {
      return candidate._trie === base._trie &&
        (!candidate.own || candidate.own.size === 0) &&
        (!base.own || base.own.size === 0);
    }
    let o = candidate;
    while (o && o !== base) {
      if (o.own && o.own.size > 0) return false;
      o = o.parent;
    }
    return o === base;
  }

  // Lexical-scope-safe fallback lookup for hoisted or free-reference
  // user functions. Walks from `ctx._currentFnId` up its `parentId`
  // chain to `module.top`, preventing nested functions inside
  // unrelated scopes from hijacking globals or sibling calls.
  function resolveUserFunctionByName(ctx, name) {
    if (!name || !ctx || !ctx.module || !ctx.module.functions) return null;
    const fns = ctx.module.functions;
    const topId = ctx.module.top ? ctx.module.top.id : null;
    const ancestors = [];
    const seen = new Set();
    let curId = ctx._currentFnId != null ? ctx._currentFnId : topId;
    while (curId != null && !seen.has(curId)) {
      seen.add(curId);
      ancestors.push(curId);
      const curFn = fns.find(f => f.id === curId);
      curId = (curFn && curFn.parentId != null) ? curFn.parentId : null;
    }
    if (topId != null && !seen.has(topId)) ancestors.push(topId);
    for (const parentId of ancestors) {
      for (const f of fns) {
        if (f.name === name && f.parentId === parentId) return f;
      }
    }
    for (const f of fns) {
      if (f.name === name && f.parentId == null && f !== ctx.module.top) return f;
    }
    return null;
  }

  // Unwrap chained `.bind()` wrappers (`f.bind(a, 1).bind(b, 2)(3)`).
  // Outermost bind's `thisArg` wins (JS spec) and bound args prepend
  // from innermost to outermost.
  function unwrapBoundCall(callee, thisValue, args) {
    if (!callee || !callee.boundCall) {
      return { callee, thisValue, args };
    }
    const origTail = getSpreadTail(args);
    let cur = callee;
    let boundThis = thisValue;
    let effectiveArgs = args;
    let prepended = 0;
    const seen = new Set();
    while (cur && cur.boundCall && !seen.has(cur.boundCall)) {
      seen.add(cur.boundCall);
      const bc = cur.boundCall;
      if (bc.args && bc.args.length > 0) {
        effectiveArgs = bc.args.concat(effectiveArgs);
        prepended += bc.args.length;
      }
      boundThis = bc.thisArg;
      cur = bc.target;
    }
    if (origTail && effectiveArgs !== args) {
      withSpreadTail(
        effectiveArgs,
        origTail.tail,
        origTail.tailStart + prepended,
        origTail.minLen + prepended
      );
    }
    return { callee: cur, thisValue: boundThis, args: effectiveArgs };
  }

  // invokeAccessor — run an accessor body and return its value.
  //
  // Returns `{ state, value }`: the state carries any heap writes the
  // accessor performed (a setter's whole purpose) and, like any call,
  // whatever it threw (`state.throws.pending`, a definite throw aborts
  // the instruction so an enclosing `catch` sees it).
  //
  // An accessor call is an ordinary function call that happens to have
  // no call syntax, so it goes through `invokeUserFunction`: captured
  // variables resolve through the same live-binding path explicit
  // calls use (the property-access instruction being applied carries
  // `liveBindings` just like a `Call`), `arguments` is the argument
  // list, recursion is guarded, and the summary cache applies.
  async function invokeAccessor(ctx, state, closureValue, thisValue, args, loc) {
    const fn = closureValue && closureValue.functionId
      ? getFunctionById(ctx.module, closureValue.functionId)
      : null;
    if (!fn || !fn.cfg) return { state, value: null };
    return await invokeUserFunction(
      ctx, state, implicitCallInstr(ctx, 'acc:' + fn.id), closureValue, fn,
      thisValue || null, args || [], loc
    );
  }




  // Walk a resolved user function with the given `thisValue` and
  // expanded `effectiveArgs`, returning `{ state, value }`.
  async function invokeUserFunction(ctx, state, instr, calleeVariant, calleeFn, thisValue, effectiveArgs, loc, callOpts) {
    ctx._userInvokeSeq = (ctx._userInvokeSeq || 0) + 1;
    const parentCalledFns = ctx._calleeCalledFns || null;
    const parentRootHeapUsedFns = ctx._ancRootHeapUsedFns || null;
    if (parentCalledFns) parentCalledFns.add(calleeFn.id);
    let calleeInit = D.createStateSharingHeap(state);
    // Interprocedural path-sensitivity (Phase D / Wave 11):
    // seed the callee's initial `path` with the caller's
    // current `path`. As the callee branches, every split
    // refines this by conjoining the local branch formula, so
    // any sink fired anywhere inside the callee carries the
    // FULL path from the outermost function entry down to the
    // sink — including all caller-side branches. Without this
    // seeding, the callee analyses under an empty `path` and
    // the Z3 refutation layer cannot use caller-side
    // constraints to prove infeasibility.
    const callerPath = ctx.currentPath || null;
    if (callerPath) {
      calleeInit = D.withPath(calleeInit, callerPath);
    }
    // Closure captures: bind each captured register in the
    // callee's init state. We prefer the caller's CURRENT
    // state over the applyFunc-time snapshot:
    //
    //   * If the caller's state has a value for the capture's
    //     outerReg, use it. This gives correct semantics when
    //     the outer variable was reassigned between closure
    //     creation and the current call (the closure sees the
    //     latest value, matching JS live-environment
    //     semantics).
    //
    //   * Otherwise, fall back to the applyFunc-time snapshot.
    //     This is what ESCAPED closures need: the closure was
    //     returned from an outer function whose state is no
    //     longer available, so the snapshot is the only record
    //     of the captured value.
    //
    // The fixup pass at IR build time ensures outerReg is
    // the register the declaring function bound LAST for the
    // name — so when we check caller state, we check the
    // latest register.
    let closureCaptures = (calleeVariant && calleeVariant.captures) || [];
    for (const c of closureCaptures) {
      if (!c || c.innerReg == null) continue;
      const val = resolveCaptureValue(ctx, state, instr, c);
      if (val) {
        calleeInit = D.setReg(calleeInit, c.innerReg, val);
      }
    }
    // Named FunctionExpression self-reference register.
    if (calleeFn.selfReg != null && calleeVariant) {
      calleeInit = D.setReg(calleeInit, calleeFn.selfReg, calleeVariant);
    }
    // Lexical `this` and `new.target` registers (captured by nested arrow functions).
    if (calleeFn.thisReg != null) {
      calleeInit = D.setReg(calleeInit, calleeFn.thisReg, thisValue || D.opaque([], null, loc));
    }
    const isSuperCtorCall = !!(instr && instr.isSuperCtorCall);
    const callNewTarget = isSuperCtorCall
      ? (ctx._currentNewTarget || D.concrete(undefined, undefined, loc))
      : D.concrete(undefined, undefined, loc);
    if (calleeFn.newTargetReg != null) {
      calleeInit = D.setReg(calleeInit, calleeFn.newTargetReg, callNewTarget);
    }
    const spreadTail = getSpreadTail(effectiveArgs);
    const restIdx = calleeFn.restParamIndex != null ? calleeFn.restParamIndex : -1;
    const normalParamCount = restIdx >= 0 ? restIdx : calleeFn.params.length;
    for (let i = 0; i < normalParamCount && i < calleeFn.params.length; i++) {
      const paramReg = calleeFn.params[i];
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
    let restEntryObjId = null;
    let restEntryCell = null;
    if (restIdx >= 0 && restIdx < calleeFn.params.length) {
      // Collect the remaining args into a fresh Array object.
      const restParamReg = calleeFn.params[restIdx];
      const tailArgs = effectiveArgs.slice(restIdx);
      const restObj = allocRestArray(ctx, state, instr, tailArgs, loc, spreadTail, restIdx);
      calleeInit = writeHeapCell(calleeInit, restObj.objId, restObj.cell);
      calleeInit = D.setReg(calleeInit, restParamReg, restObj.ref);
      if (!spreadTail && restObj.objId) {
        restEntryObjId = restObj.objId;
        restEntryCell = D.overlayGet(calleeInit.heap, restObj.objId) || null;
      }
    }

    // Interprocedural call-stack back-edge widening (the exact dual of loop-header
    // widening): when `calleeFn.id` is already active on `state.callStack` as a
    // recursive frame (or at the exact same call site `instr._id`), widen incoming
    // parameters/args against that ancestor frame so recursive functions with
    // monotonically growing indices (`walk(arr, i + 1)`), distinct event/key
    // strings (`add(el, 'focus', ...) -> add(el, 'blur', ...)`), or multi-site
    // mutual recursion (`merge@A -> merge@B -> merge@A`) converge in finite
    // lattice height with zero magic depth caps.
    let anySameFnFrame = null;
    let prevRecFrame = null;
    if (state.callStack && state.callStack.length > 0) {
      for (let si = state.callStack.length - 1; si >= 0; si--) {
        const f = state.callStack[si];
        if (f.funcId !== calleeFn.id) continue;
        if (!anySameFnFrame) anySameFnFrame = f;
        if (f.isRecursive) {
          prevRecFrame = f;
          break;
        }
      }
    }
    const isRecursive = anySameFnFrame !== null;
    let effArgsForCall = effectiveArgs;
    const isStringAtom = (v) => !!(v && (
      (v.kind === D.V.CONCRETE && typeof v.value === 'string') ||
      (v.kind === D.V.ONE_OF && v.typeName === 'string') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'String')
    ));
    const isStringScalar = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vars = D.disjunctVariants(v);
      return vars.length > 0 && vars.every(isStringAtom);
    };
    const isBoolScalar = (v) => !!(v && (
      (v.kind === D.V.CONCRETE && typeof v.value === 'boolean') ||
      (v.kind === D.V.ONE_OF && v.typeName === 'boolean') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'Boolean')
    ));
    const PRIM_SCALAR_TYPE_NAMES = new Set(['String', 'Number', 'Boolean', 'Undefined', 'Null', 'BigInt', 'string', 'number', 'boolean', 'undefined', 'null', 'bigint']);
    const isScalarAtom = (v) => {
      if (!v) return false;
      if (v.kind === D.V.TOP || v.kind === D.V.INTERVAL) return true;
      if (v.kind === D.V.CONCRETE) {
        return v.value === undefined || v.value === null ||
          typeof v.value === 'number' || typeof v.value === 'string' || typeof v.value === 'boolean';
      }
      if (v.kind === D.V.ONE_OF) {
        return v.typeName === 'number' || v.typeName === 'string' || v.typeName === 'boolean';
      }
      if (v.kind === D.V.OPAQUE) {
        if (v.typeName && PRIM_SCALAR_TYPE_NAMES.has(v.typeName)) return true;
        if (!v.typeName && v.typeNames && v.typeNames.size > 0) {
          for (const tn of v.typeNames) {
            if (!PRIM_SCALAR_TYPE_NAMES.has(tn)) return false;
          }
          return true;
        }
      }
      return false;
    };
    const isScalarWideningCandidate = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        return v.variants.length > 0 && v.variants.every(isScalarAtom);
      }
      return isScalarAtom(v);
    };
    const widenScalarPair = (pa, ca) => {
      if (D.leq(ca, pa, ctx.typeDB)) return pa;
      if (isStringScalar(pa) && isStringScalar(ca)) {
        const j = D.join(pa, ca, ctx.typeDB);
        let wv = D.opaque(j.assumptionIds || [], 'String', loc, j.labels);
        const sp = D.commonStringPatternOfValues(D.disjunctVariants(pa).concat(D.disjunctVariants(ca)));
        if (sp) wv = Object.freeze(Object.assign({}, wv, { strPattern: sp }));
        if (j.sanitizedFor && j.sanitizedFor.size > 0) wv = D.withSanitizedFor(wv, j.sanitizedFor);
        return wv;
      }
      if (isBoolScalar(pa) && isBoolScalar(ca)) {
        const j = D.join(pa, ca, ctx.typeDB);
        let wv = D.opaque(j.assumptionIds || [], 'Boolean', loc, j.labels);
        if (j.sanitizedFor && j.sanitizedFor.size > 0) wv = D.withSanitizedFor(wv, j.sanitizedFor);
        return wv;
      }
      return D.widen(pa, ca, ctx.typeDB);
    };
    if (prevRecFrame && prevRecFrame.argVals) {
      const prevArgs = prevRecFrame.argVals;
      const maxLen = Math.max(prevArgs.length, effectiveArgs ? effectiveArgs.length : 0);
      const widenedArgs = [];
      let didWidenAny = false;
      for (let ai = 0; ai < maxLen; ai++) {
        const pa = prevArgs[ai] || D.concrete(undefined, undefined, loc);
        const ca = (effectiveArgs && effectiveArgs[ai]) || D.concrete(undefined, undefined, loc);
        // Only widen scalar numeric/string/boolean induction arguments across
        // recursive call-stack back-edges; never widen distinct `ObjectRef`s
        // together, or a higher-order helper (`forEach(childObj, cb)` nested
        // inside `forEach(parentObj, cb)`) would inherit `parentObj` and
        // re-traverse the parent forever!
        if (isScalarWideningCandidate(pa) && isScalarWideningCandidate(ca) && !D.equals(pa, ca)) {
          widenedArgs.push(widenScalarPair(pa, ca));
          didWidenAny = true;
        } else {
          widenedArgs.push(ca);
        }
      }
      if (didWidenAny) {
        effArgsForCall = widenedArgs;
        const restIdxW = calleeFn.restParamIndex != null ? calleeFn.restParamIndex : -1;
        const normCountW = restIdxW >= 0 ? restIdxW : (calleeFn.params ? calleeFn.params.length : 0);
        for (let pi = 0; pi < normCountW && calleeFn.params && pi < calleeFn.params.length; pi++) {
          calleeInit = D.setReg(calleeInit, calleeFn.params[pi], widenedArgs[pi] || D.concrete(undefined, undefined, loc));
        }
      }
    }

    // Track captured scalar `ClosureCell` values across recursive call-stack
    // back-edges (`let done = false; function step() { if (done) ...; done = true; step(); }`,
    // async worker queues like `p-map`). First recursive step with a mutated scalar
    // cell runs with the exact updated value; subsequent recursive steps widen
    // changed scalar cells into finite lattice height so termination is guaranteed.
    let capScalarMap = null;
    let hasFreshCapScalar = false;
    if (closureCaptures && closureCaptures.length > 0 && calleeInit.heap) {
      const baseCapMap = prevRecFrame
        ? prevRecFrame.capScalarMap
        : (anySameFnFrame ? anySameFnFrame.capScalarMap : null);
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || cap.innerReg == null) continue;
        const ref = D.getReg(calleeInit, cap.innerReg);
        if (!ref || ref.kind !== D.V.OBJECT || !ref.objId) continue;
        const cCell = D.overlayGetRaw(calleeInit.heap, ref.objId);
        if (!cCell || cCell.kind !== 'ClosureCell' || !cCell.fields) continue;
        const cv = cCell.fields.v;
        if (!isScalarWideningCandidate(cv)) continue;
        if (!capScalarMap) capScalarMap = new Map();
        const prevCv = baseCapMap ? baseCapMap.get(ref.objId) : undefined;
        if (prevRecFrame && prevCv && !D.leq(cv, prevCv, ctx.typeDB)) {
          const wv = widenScalarPair(prevCv, cv);
          capScalarMap.set(ref.objId, wv);
          if (!D.leq(wv, prevCv, ctx.typeDB)) {
            hasFreshCapScalar = true;
            const nf = Object.assign(Object.create(null), cCell.fields);
            nf.v = wv;
            calleeInit = writeHeapCell(calleeInit, ref.objId, Object.freeze(Object.assign({}, cCell, {
              fields: Object.freeze(nf),
            })));
          }
        } else {
          capScalarMap.set(ref.objId, cv);
          if (anySameFnFrame && !prevRecFrame && prevCv && !D.equals(prevCv, cv)) {
            hasFreshCapScalar = true;
          }
        }
      }
    }

    const ignoreExtraArgs = !!(calleeFn && Array.isArray(calleeFn.params) &&
      !calleeFn.usesArguments && !calleeFn.hasDirectEval && calleeFn.restParamIndex == null);
    const staticUsedParams = computeStaticUsedParams(calleeFn, calleeInit, getCapturedSlotKeySet(ctx));
    const isArgDeadForRec = (ai) => {
      if (ignoreExtraArgs && ai >= calleeFn.params.length) return true;
      if (staticUsedParams && ai < staticUsedParams.length && !staticUsedParams[ai]) return true;
      return false;
    };

    // Alpha-canonicalize any live `valId` tokens present in caller arguments,
    // `this`, captures, or modified heap cells to `$v0, $v1, ...` before
    // building fingerprints / summary-cache keys so distinct call activations
    // hit the same cached summaries while preserving exact must-equality.
    let entryCanonToVid = null;
    let entryValIdCellKeys = null;
    const origCallerThisValue = thisValue;
    const origCallerEffectiveArgs = effArgsForCall;
    if (ctx && ctx._liveValIdCount > 0) {
      const vidToCanon = new Map();
      const canonToVid = [];
      collectValIdsFromVal(thisValue, vidToCanon, canonToVid);
      if (effArgsForCall) {
        for (let ai = 0; ai < effArgsForCall.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          collectValIdsFromVal(effArgsForCall[ai], vidToCanon, canonToVid);
        }
      }
      if (closureCaptures && closureCaptures.length > 0) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (!cap) continue;
          if (cap.innerReg != null) {
            collectValIdsFromVal(D.getReg(calleeInit, cap.innerReg), vidToCanon, canonToVid);
          } else if (cap.value) {
            collectValIdsFromVal(cap.value, vidToCanon, canonToVid);
          }
        }
      }
      const rawInitH = D.overlayWithoutReadLog(calleeInit.heap);
      const vidDeltaKeys = [];
      const effPreVid = effectSummaryOf(ctx, calleeFn);
      const calleeNeedsHeapValId = !(effPreVid && effPreVid.pure && !effPreVid.accessesProps);
      if (calleeNeedsHeapValId && ctx._valIdBaseHeap && rawInitH && rawInitH !== ctx._valIdBaseHeap) {
        const dk = D.overlaysDelta(ctx._valIdBaseHeap, rawInitH).keys;
        if (dk && dk.size > 0) {
          const sortedKeys = Array.from(dk).sort();
          for (let ki = 0; ki < sortedKeys.length; ki++) {
            const k = sortedKeys[ki];
            const c = D.overlayGetRaw(rawInitH, k);
            if (c && collectValIdsFromCell(c, vidToCanon, canonToVid)) {
              vidDeltaKeys.push(k);
            }
          }
        }
      }
      if (canonToVid.length > 0) {
        entryCanonToVid = canonToVid;
        if (vidDeltaKeys.length > 0) entryValIdCellKeys = vidDeltaKeys;
        const nThis = remapValIdInVal(thisValue, vidToCanon, null);
        if (nThis !== thisValue) thisValue = nThis;
        if (effArgsForCall && effArgsForCall.length > 0) {
          let nextEA = null;
          for (let ai = 0; ai < effArgsForCall.length; ai++) {
            if (isArgDeadForRec(ai)) continue;
            const nv = remapValIdInVal(effArgsForCall[ai], vidToCanon, null);
            if (nv !== effArgsForCall[ai]) {
              if (!nextEA) nextEA = effArgsForCall.slice();
              nextEA[ai] = nv;
            }
          }
          if (nextEA) {
            if (effArgsForCall === effectiveArgs) effectiveArgs = nextEA;
            effArgsForCall = nextEA;
          }
        }
        if (closureCaptures && closureCaptures.length > 0) {
          let nextCC = null;
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            const cap = closureCaptures[ci];
            if (!cap || !cap.value) continue;
            const nv = remapValIdInVal(cap.value, vidToCanon, null);
            if (nv !== cap.value) {
              if (!nextCC) nextCC = closureCaptures.slice();
              nextCC[ci] = Object.freeze(Object.assign({}, cap, { value: nv }));
            }
          }
          if (nextCC) closureCaptures = nextCC;
        }
        if (calleeInit.regs) {
          for (const [r, rv] of D.overlayEntries(calleeInit.regs)) {
            const nv = remapValIdInVal(rv, vidToCanon, null);
            if (nv !== rv) calleeInit = D.setReg(calleeInit, r, nv);
          }
        }
        if (vidDeltaKeys.length > 0) {
          const nextH = remapValIdInHeapKeys(rawInitH, vidDeltaKeys, vidToCanon, null);
          if (nextH !== rawInitH) calleeInit = D.withHeap(calleeInit, nextH);
        }
      }
    }

    const recFpParts = buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effArgsForCall, true, staticUsedParams);
    const recFp = recFpParts.full;
    const recParamsFp = recFpParts.noCaps;
    let hasOpaqueArg = false;
    const concParts = [];
    const isUnboundedRecArg = (v) => !!(v && (
      v.kind === D.V.OPAQUE || v.kind === D.V.TOP ||
      (v.kind === D.V.INTERVAL && (!Number.isFinite(v.lo) || !Number.isFinite(v.hi)))
    ));
    const isUnboundedRecCell = (objId) => {
      if (!objId || !state || !state.heap) return false;
      const c = D.overlayGetRaw(state.heap, objId);
      if (!c) return false;
      if (D.cellMeta(c, 'widened') || D.cellMeta(c, 'opaqueSource')) return true;
      const cw = D.cellMeta(c, 'computedWrite');
      if (cw && D.disjunctVariants(cw).some(isUnboundedRecArg)) return true;
      const any = D.cellMeta(c, 'any');
      if (any && D.disjunctVariants(any).some(isUnboundedRecArg)) return true;
      if (c.kind === 'Array' && c.fields && c.fields.length) {
        const lv = c.fields.length;
        if (lv.kind === D.V.OPAQUE || lv.kind === D.V.TOP ||
            (lv.kind === D.V.INTERVAL && !Number.isFinite(lv.hi))) {
          return true;
        }
      }
      return false;
    };
    const inspectArgForRec = (v) => {
      if (!v) return;
      if (isUnboundedRecArg(v) || (v.kind === D.V.OBJECT && isUnboundedRecCell(v.objId))) {
        hasOpaqueArg = true;
      } else if (v.kind === D.V.CONCRETE) {
        concParts.push(typeof v.value + ':' + String(v.value));
      } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let vi = 0; vi < v.variants.length; vi++) {
          const vv = v.variants[vi];
          if (isUnboundedRecArg(vv) || (vv && vv.kind === D.V.OBJECT && isUnboundedRecCell(vv.objId))) {
            hasOpaqueArg = true;
          }
        }
      }
    };
    if (effArgsForCall) {
      for (let ai = 0; ai < effArgsForCall.length; ai++) {
        if (isArgDeadForRec(ai)) continue;
        inspectArgForRec(effArgsForCall[ai]);
      }
    }
    const baseObjSite = (objId) => {
      if (typeof objId !== 'string') return null;
      if (objId.startsWith('builtin:')) return objId;
      const m = /^O:[^:]+:(i\d+|u\d+)/.exec(objId);
      return m ? m[1] : null;
    };
    let objCtx = null;
    if (thisValue && thisValue.kind === D.V.OBJECT && thisValue.objId) {
      objCtx = baseObjSite(thisValue.objId);
    }
    if (!objCtx && effArgsForCall && effArgsForCall.length > 0) {
      for (let ai = effArgsForCall.length - 1; ai >= 0; ai--) {
        if (isArgDeadForRec(ai)) continue;
        const av = effArgsForCall[ai];
        if (av && av.kind === D.V.OBJECT && av.objId) {
          objCtx = baseObjSite(av.objId);
          if (objCtx) break;
        } else if (av && av.kind === D.V.DISJUNCT && Array.isArray(av.variants)) {
          for (let vi = 0; vi < av.variants.length; vi++) {
            const vv = av.variants[vi];
            if (vv && vv.kind === D.V.OBJECT && vv.objId) {
              objCtx = baseObjSite(vv.objId);
              if (objCtx) break;
            }
          }
          if (objCtx) break;
        }
      }
    }
    const argObjIds = new Set();
    const argObjSites = new Set();
    const nonEmptyArgObjSites = new Set();
    const argScalars = new Set();
    const argFnIds = new Set();
    const capFnIds = new Set();
    const collectFnIdsFromValue = (v, outSet, allowOneHopObj) => {
      if (!v) return;
      if (v.boundCall && v.boundCall.callee) {
        collectFnIdsFromValue(v.boundCall.callee, outSet, false);
      }
      if (v.kind === D.V.CLOSURE && v.functionId) {
        outSet.add(v.functionId);
        return;
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let vi = 0; vi < v.variants.length; vi++) {
          collectFnIdsFromValue(v.variants[vi], outSet, allowOneHopObj);
        }
        return;
      }
      if (allowOneHopObj && v.kind === D.V.OBJECT && v.objId && state && state.heap) {
        const cell = D.overlayGetRaw(state.heap, v.objId);
        if (!cell || D.cellMeta(cell, 'widened')) return;
        if (cell.kind === 'ClosureCell') {
          if (cell.fields && cell.fields.v) {
            collectFnIdsFromValue(cell.fields.v, outSet, false);
          }
          return;
        }
        if ((cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') && cell.fields) {
          for (const fk in cell.fields) {
            collectFnIdsFromValue(cell.fields[fk], outSet, false);
          }
        }
      }
    };
    let activeRootFrame = null;
    let activeRootHeap = null;
    let activeRecursiveSameFn = false;
    let activeHasOpaqueArg = false;
    if (state && state.callStack && state.callStack.length > 0) {
      for (let si = 0; si < state.callStack.length; si++) {
        const sf = state.callStack[si];
        if (!sf || sf.funcId !== calleeFn.id) continue;
        if (!activeRootHeap && sf.rootHeap) {
          activeRootFrame = sf;
          activeRootHeap = sf.rootHeap;
        }
        if (sf.isRecursive) activeRecursiveSameFn = true;
        if (sf.hasOpaqueArg) activeHasOpaqueArg = true;
      }
    }
    const isEmptyOrWidenedContainer = (objId) => {
      if (!state || !state.heap || !objId) return false;
      if (typeof objId === 'string' && objId.startsWith('builtin:')) return false;
      const c = D.overlayGetRaw(state.heap, objId);
      if (!c || c.kind === 'Proxy') return false;
      // Already-widened containers (e.g. output arrays widened by an earlier
      // recursion cutoff or loop widening) cannot serve as a finite decreasing
      // structural-recursion witness.
      if (D.cellMeta(c, 'widened')) return true;
      // An object created inside an already-recursive or opaque-input activation
      // (unreachable from `activeRootFrame`'s entry inputs/captures/builtins in
      // `rootHeap`, even if a dead leftover cell from a finished prior call
      // occupied the same allocation site) represents recursively constructed
      // state/output (e.g. `new Stack()`, `{}`, `[]`), never a finite decreasing
      // pre-existing input tree node.
      if ((activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg)) && activeRootFrame && activeRootHeap) {
        if (parentRootHeapUsedFns) parentRootHeapUsedFns.add(calleeFn.id);
        if (!D.overlayGetRaw(activeRootHeap, objId) || !getRootFrameReachable(activeRootFrame).has(objId)) {
          return true;
        }
      }
      if (c.kind === 'Array') {
        const lv = c.fields && c.fields.length;
        if (lv && lv.kind === D.V.CONCRETE && lv.value === 0) return true;
        if (lv && ((lv.kind === D.V.INTERVAL && !Number.isFinite(lv.hi)) || lv.kind === D.V.OPAQUE || lv.kind === D.V.TOP)) return true;
        return false;
      }
      // Dynamically-keyed summary pools (zero static fields/getters, only
      // dynamic `computedWrite`/`any`, e.g. cloned/merged objects populated
      // via opaque keys) represent unbounded graphs rather than finite
      // decreasing structural-recursion trees.
      if ((activeRecursiveSameFn || (hasOpaqueArg && activeHasOpaqueArg)) &&
          (c.kind === 'Object' || c.kind === 'object') &&
          (D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any')) &&
          !D.cellMeta(c, 'opaqueSource')) {
        let hasStaticProp = false;
        if (c.fields) { for (const _k in c.fields) { hasStaticProp = true; break; } }
        if (!hasStaticProp && c.getters) { for (const _k in c.getters) { hasStaticProp = true; break; } }
        if (!hasStaticProp) return true;
      }
      if (D.cellMeta(c, 'any') || D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'computedWrite')) return false;
      if (c.kind === 'Object' || c.kind === 'object') {
        if (c.fields) {
          for (const _k in c.fields) return false;
        }
        if (c.getters) {
          for (const _k in c.getters) return false;
        }
        return true;
      }
      return false;
    };
    let _recArgTaintInfo = undefined;
    const getRecArgTaintInfo = () => {
      if (_recArgTaintInfo !== undefined) return _recArgTaintInfo;
      const roots = effArgsForCall ? effArgsForCall.slice() : [];
      if (thisValue) roots.push(thisValue);
      let hasOpaqueCap = false;
      if (closureCaptures && closureCaptures.length > 0) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (!cap) continue;
          const cv = cap.innerReg != null ? D.getReg(calleeInit, cap.innerReg) : cap.value;
          if (!cv || cv.kind === D.V.BOTTOM) continue;
          roots.push(cv);
          if (!hasOpaqueCap) {
            const cvs = D.disjunctVariants(cv);
            for (let vi = 0; vi < cvs.length; vi++) {
              const u = cvs[vi];
              if (isUnboundedRecArg(u)) { hasOpaqueCap = true; break; }
              if (u && u.kind === D.V.OBJECT && u.objId && state && state.heap) {
                const uc = D.overlayGetRaw(state.heap, u.objId);
                if (uc && uc.kind === 'Array') {
                  const ul = uc.fields && uc.fields.length;
                  if (D.cellMeta(uc, 'any') || (ul && (ul.kind === D.V.OPAQUE || ul.kind === D.V.TOP || (ul.kind === D.V.INTERVAL && !Number.isFinite(ul.hi))))) {
                    hasOpaqueCap = true; break;
                  }
                } else if (uc && uc.kind === 'ClosureCell' && uc.fields && uc.fields.v) {
                  if (D.disjunctVariants(uc.fields.v).some(isUnboundedRecArg)) { hasOpaqueCap = true; break; }
                }
              }
            }
          }
        }
      }
      const needLabels = collectReachableHeapTaint(state, roots).labels;
      // Intersect `sanitizedFor` across every tainted variant reachable from `roots`:
      // any exclusion token (e.g. `!str:""` from `val || ""`) present on EVERY
      // reachable tainted input cannot be cleared by re-entering this call.
      let commonSan = null;
      if (needLabels && needLabels.size > 0) {
        const valStk = roots.slice();
        const seenV = new Set();
        const seenC = new Set();
        while (valStk.length > 0 && (commonSan === null || commonSan.size > 0)) {
          const cur = valStk.pop();
          if (!cur || cur.kind === D.V.BOTTOM || seenV.has(cur)) continue;
          seenV.add(cur);
          if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
            for (let vi = 0; vi < cur.variants.length; vi++) valStk.push(cur.variants[vi]);
            continue;
          }
          if (cur.kind === D.V.OBJECT && cur.objId && state && state.heap && !seenC.has(cur.objId)) {
            seenC.add(cur.objId);
            const c = D.overlayGetRaw(state.heap, cur.objId);
            if (c) {
              if (c.fields) for (const fk in c.fields) valStk.push(c.fields[fk]);
              if (c.meta) {
                if (c.meta.any) valStk.push(c.meta.any);
                if (c.meta.computedWrite) valStk.push(c.meta.computedWrite);
                if (c.meta.opaqueSource) valStk.push(c.meta.opaqueSource);
              }
            }
          } else if (cur.kind === D.V.CLOSURE && Array.isArray(cur.captures)) {
            for (let ci = 0; ci < cur.captures.length; ci++) {
              const cc = cur.captures[ci];
              if (cc && cc.value) valStk.push(cc.value);
            }
          }
          if (cur.labels && cur.labels.size > 0 && cur.kind !== D.V.OBJECT && cur.kind !== D.V.CLOSURE) {
            const vs = cur.sanitizedFor;
            if (!vs || vs.size === 0) {
              commonSan = new Set();
            } else if (commonSan === null) {
              commonSan = new Set(vs);
            } else {
              for (const tk of commonSan) {
                if (!vs.has(tk)) commonSan.delete(tk);
              }
            }
          }
        }
      }
      _recArgTaintInfo = { needLabels, commonSan, hasOpaqueCap };
      return _recArgTaintInfo;
    };
    const intrinsicAtFixpoint = (objId) => {
      if (!isRecursive || !state || !state.heap) return false;
      const cell = D.overlayGetRaw(state.heap, objId);
      const cw = cell && cell.meta && (cell.meta.computedWrite || cell.meta.any);
      if (!cw || cw.kind === D.V.BOTTOM) return false;
      const info = getRecArgTaintInfo();
      if (!hasOpaqueArg && !info.hasOpaqueCap) return false;
      const needLabels = info.needLabels;
      const commonSan = info.commonSan;
      const vars = D.disjunctVariants(cw);
      let hasCoveringOpaque = false;
      let hasObjectOrUntyped = false;
      for (let vi = 0; vi < vars.length; vi++) {
        const vv = vars[vi];
        if (!vv) continue;
        if (vv.kind === D.V.OBJECT ||
            (vv.kind === D.V.OPAQUE && (
              !vv.typeName || vv.typeName === 'Object' || vv.typeName === 'Array' ||
              (vv.typeNames && (vv.typeNames.has('Object') || vv.typeNames.has('Array')))
            ))) {
          hasObjectOrUntyped = true;
        }
        const coversStr = vv.kind === D.V.TOP || (vv.kind === D.V.OPAQUE && (
          !vv.typeName || vv.typeName === 'String' || (vv.typeNames && vv.typeNames.has('String'))
        ));
        if (!coversStr) continue;
        if (vv.sanitizedFor && vv.sanitizedFor.size > 0) {
          let sanCovered = !!(commonSan && commonSan.size >= vv.sanitizedFor.size);
          if (sanCovered) {
            for (const tk of vv.sanitizedFor) {
              if (!tk.startsWith('!str:') || !commonSan.has(tk)) { sanCovered = false; break; }
            }
          }
          if (!sanCovered) continue;
        }
        if (!needLabels || needLabels.size === 0) {
          hasCoveringOpaque = true;
          if (vv.kind === D.V.TOP || !vv.typeName) hasObjectOrUntyped = true;
          continue;
        }
        if (!vv.labels || vv.labels.size < needLabels.size) continue;
        let covers = true;
        for (const l of needLabels) if (!vv.labels.has(l)) { covers = false; break; }
        if (covers) {
          hasCoveringOpaque = true;
          if (vv.kind === D.V.TOP || !vv.typeName) hasObjectOrUntyped = true;
        }
      }
      return hasCoveringOpaque && hasObjectOrUntyped;
    };
    const isIntrinsicSiteAtFixpoint = (objId) =>
      typeof objId === 'string' && objId.startsWith('builtin:') && intrinsicAtFixpoint(objId);
    const scalarCoveredBySameFnAncestor = (slotIdx, cv) => {
      if (!isRecursive || !state || !state.callStack || !cv || cv.kind !== D.V.CONCRETE) return false;
      const val = cv.value;
      const t = typeof val;
      const capT = t === 'number' ? 'Number' : (t === 'string' ? 'String' : (t === 'boolean' ? 'Boolean' : null));
      for (let si = 0; si < state.callStack.length; si++) {
        const sf = state.callStack[si];
        if (!sf || sf.funcId !== calleeFn.id) continue;
        const av = slotIdx === -1 ? sf.thisVal : (sf.argVals && slotIdx < sf.argVals.length ? sf.argVals[slotIdx] : null);
        if (!av || av.kind === D.V.BOTTOM) continue;
        const avs = D.disjunctVariants(av);
        for (let vi = 0; vi < avs.length; vi++) {
          const u = avs[vi];
          if (!u) continue;
          if (u.kind === D.V.TOP) return true;
          if (u.kind === D.V.OPAQUE) {
            if (!u.typeName) {
              if (!u.typeNames || u.typeNames.size === 0 || (capT && u.typeNames.has(capT))) return true;
            } else if (capT && u.typeName === capT) {
              return true;
            }
          } else if (u.kind === D.V.INTERVAL && t === 'number' && !Number.isNaN(val) &&
              u.lo <= val && val <= u.hi && (!u.isInt || Number.isInteger(val))) {
            return true;
          } else if (u.kind === D.V.ONE_OF && Array.isArray(u.values)) {
            for (let ki = 0; ki < u.values.length; ki++) {
              if (Object.is(u.values[ki], val)) return true;
            }
          }
        }
      }
      return false;
    };
    const collectArgIdentity = (v, slotIdx) => {
      if (!v) return;
      collectFnIdsFromValue(v, argFnIds, false);
      if (v.kind === D.V.OBJECT && v.objId) {
        argObjIds.add(v.objId);
        const bs = baseObjSite(v.objId);
        if (bs) {
          argObjSites.add(bs);
          if (!isEmptyOrWidenedContainer(v.objId) && !isIntrinsicSiteAtFixpoint(v.objId)) nonEmptyArgObjSites.add(bs);
        }
      } else if (v.kind === D.V.CONCRETE && v.value !== undefined && v.value !== null) {
        if (!scalarCoveredBySameFnAncestor(slotIdx, v)) {
          argScalars.add(typeof v.value + ':' + String(v.value));
        }
      } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        let hasOpaquePrim = false;
        for (let vi = 0; vi < v.variants.length; vi++) {
          const vv = v.variants[vi];
          if (vv && (vv.kind === D.V.TOP || vv.kind === D.V.OPAQUE)) hasOpaquePrim = true;
        }
        for (let vi = 0; vi < v.variants.length; vi++) {
          const vv = v.variants[vi];
          if (vv && vv.kind === D.V.OBJECT && vv.objId) {
            argObjIds.add(vv.objId);
            const bs = baseObjSite(vv.objId);
            if (bs) {
              argObjSites.add(bs);
              if (!isEmptyOrWidenedContainer(vv.objId) && !isIntrinsicSiteAtFixpoint(vv.objId)) nonEmptyArgObjSites.add(bs);
            }
          } else if (!hasOpaquePrim && vv && vv.kind === D.V.CONCRETE && vv.value !== undefined && vv.value !== null) {
            if (!scalarCoveredBySameFnAncestor(slotIdx, vv)) {
              argScalars.add(typeof vv.value + ':' + String(vv.value));
            }
          }
        }
      }
    };
    const argIntrinsicIds = new Set();
    const seenIntrinsicVals = new Map();
    const seenIntrinsicCells = new Set();
    const collectIntrinsicIds = (v, allowClosureCell, closureDepth, prefix) => {
      if (!v) return;
      const pfx = prefix || '';
      if (v.kind === D.V.OBJECT && typeof v.objId === 'string') {
        if (v.objId.startsWith('builtin:')) {
          if (!intrinsicAtFixpoint(v.objId)) argIntrinsicIds.add(pfx + v.objId);
          return;
        }
        if (state && state.heap) {
          const cell = D.overlayGetRaw(state.heap, v.objId);
          if (cell && !cell.nullProto &&
              (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array')) {
            argIntrinsicIds.add('proto:Object.prototype');
          }
          if (allowClosureCell && cell && cell.kind === 'ClosureCell' && cell.fields && cell.fields.v) {
            const ck = pfx + '\0' + v.objId;
            if (!seenIntrinsicCells.has(ck)) {
              seenIntrinsicCells.add(ck);
              collectIntrinsicIds(cell.fields.v, true, closureDepth, pfx);
            }
          }
        }
      } else if (v.kind === D.V.OPAQUE && v.typeName === 'GlobalObjectCtor') {
        if (!(intrinsicAtFixpoint('builtin:Object.prototype') && intrinsicAtFixpoint('dom:global:Object'))) {
          argIntrinsicIds.add(pfx + 'type:GlobalObjectCtor');
        }
      } else if (closureDepth > 0 && v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
        const vk = pfx + '\0' + (v.fnId || '') + '\0' + (v.fnCell || '');
        if (seenIntrinsicCells.has(vk)) return;
        seenIntrinsicCells.add(vk);
        for (let ci = 0; ci < v.captures.length; ci++) {
          const cap = v.captures[ci];
          if (!cap) continue;
          let cv = cap.value || null;
          if (cap.envCellId && cap.slotKey && state && state.heap) {
            const ec = D.overlayGetRaw(state.heap, cap.envCellId);
            if (ec && ec.fields && ec.fields[cap.slotKey] && ec.fields[cap.slotKey].kind !== D.V.BOTTOM) {
              cv = ec.fields[cap.slotKey];
            }
          }
          if (cv) {
            const slotTok = cap.slotKey ? ('cap[' + cap.slotKey + ']:') : ('cap[' + ci + ']:');
            collectIntrinsicIds(cv, true, closureDepth - 1, pfx + slotTok);
          }
        }
      } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        let seenSet = seenIntrinsicVals.get(pfx);
        if (!seenSet) { seenSet = new Set(); seenIntrinsicVals.set(pfx, seenSet); }
        if (seenSet.has(v)) return;
        seenSet.add(v);
        for (let vi = 0; vi < v.variants.length; vi++) {
          collectIntrinsicIds(v.variants[vi], allowClosureCell, closureDepth, pfx);
        }
      }
    };
    if (thisValue) {
      collectArgIdentity(thisValue, -1);
      collectIntrinsicIds(thisValue, false, 1, '');
    }
    if (effArgsForCall) {
      for (let ai = 0; ai < effArgsForCall.length; ai++) {
        if (isArgDeadForRec(ai)) continue;
        collectArgIdentity(effArgsForCall[ai], ai);
        collectIntrinsicIds(effArgsForCall[ai], false, 1, '');
      }
    }
    let capVals = null;
    if (closureCaptures && closureCaptures.length > 0) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || cap.innerReg == null) continue;
        const capVal = D.getReg(calleeInit, cap.innerReg);
        if (!isRecursive && capVal && capVal.kind !== D.V.BOTTOM) {
          if (!capVals) capVals = [];
          capVals.push(capVal);
        }
        collectFnIdsFromValue(capVal, capFnIds, true);
        const slotTok = cap.slotKey ? ('cap[' + cap.slotKey + ']:') : ('cap[' + ci + ']:');
        collectIntrinsicIds(capVal, true, 1, slotTok);
      }
    }
    let activeForInKey = (ctx && typeof ctx._activeForInKey === 'string') ? ctx._activeForInKey : null;
    if (activeForInKey === null && state && state.callStack && state.callStack.length > 0) {
      const topFrame = state.callStack[state.callStack.length - 1];
      if (topFrame && typeof topFrame.forInKey === 'string') activeForInKey = topFrame.forInKey;
    }
    const primOrArrRole = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return 0;
      const singleRole = (u) => {
        if (!u || u.kind === D.V.BOTTOM) return 0;
        if (u.kind === D.V.CONCRETE) {
          return (typeof u.value === 'string' || typeof u.value === 'number') ? 1 : 0;
        }
        if (u.kind === D.V.INTERVAL || u.kind === D.V.STR_PATTERN) return 1;
        if (u.kind === D.V.ONE_OF) return (u.typeName === 'string' || u.typeName === 'number') ? 1 : 0;
        if (u.kind === D.V.OBJECT && u.objId) {
          const c = D.overlayGetRaw(state.heap, u.objId);
          if (c && c.kind === 'Array') {
            const lv = c.fields && c.fields.length;
            if (lv && lv.kind === D.V.CONCRETE && lv.value === 0 &&
                !D.cellMeta(c, 'any') && !D.cellMeta(c, 'computedWrite') && !D.cellMeta(c, 'widened')) {
              return 0;
            }
            return 2;
          }
          return 3;
        }
        if (u.kind === D.V.OPAQUE) {
          if (u.typeNames && u.typeNames.size > 1) {
            let allPrim = true;
            for (const tn of u.typeNames) {
              if (tn !== 'String' && tn !== 'Number') { allPrim = false; break; }
            }
            return allPrim ? 1 : 0;
          }
          if (u.typeName === 'String' || u.typeName === 'Number') return 1;
          if (u.typeName === 'Array') return 2;
        }
        return 0;
      };
      if (v.kind !== D.V.DISJUNCT || !Array.isArray(v.variants)) return singleRole(v);
      let sawArr = false;
      let sawPrim = false;
      let sawObj = false;
      let sawOther = false;
      for (let vi = 0; vi < v.variants.length; vi++) {
        const r = singleRole(v.variants[vi]);
        if (r === 2) sawArr = true;
        else if (r === 1) sawPrim = true;
        else if (r === 3) sawObj = true;
        else sawOther = true;
      }
      if (sawArr) return 2;
      if (sawObj && !sawPrim && !sawOther) return 3;
      if (sawPrim && !sawObj && !sawOther) return 1;
      return 0;
    };
    const argPrimArrRoles = effArgsForCall ? effArgsForCall.map((v, ai) => isArgDeadForRec(ai) ? 0 : primOrArrRole(v)) : null;
    const argFnKey = argFnIds.size > 0 ? Array.from(argFnIds).sort().join(',') : '';
    const recMemberKey = calleeFn.id + '|' + argFnKey;
    const existingRecRoot = findOutermostRecFixpointFrame(state.callStack, calleeFn.id, argFnIds, argFnKey);
    const enclosingSccHead = !existingRecRoot ? findEnclosingSccHead(state.callStack, recMemberKey) : null;
    const recursionFrame = {
      _frameId: (ctx._recFrameIdSeq = (ctx._recFrameIdSeq || 0) + 1),
      funcId: calleeFn.id,
      argsFp: recFp,
      recFp,
      recParamsFp,
      isRecursive,
      inLoop: !!(ctx && ctx._inLoopBlock) ||
        (state.callStack.length > 0 && !!state.callStack[state.callStack.length - 1].inLoop),
      widenedRec: prevRecFrame !== null,
      callSiteId: instr._id,
      forInKey: activeForInKey,
      objCtx,
      hasOpaqueArg,
      concreteArgsKey: concParts.join(','),
      argPrimArrRoles,
      argObjIds,
      argObjSites,
      nonEmptyArgObjSites,
      argIntrinsicIds,
      argScalars,
      argFnIds,
      argFnKey,
      capFnIds,
      capScalarMap,
      hasFreshCapScalar,
      argVals: effArgsForCall ? effArgsForCall.slice() : [],
      thisVal: thisValue || null,
      capVals,
      usesThis: !!(effectSummaryOf(ctx, calleeFn).usesThis),
      rootHeap: isRecursive ? null : state.heap,
      recFixpoint: (!existingRecRoot && !enclosingSccHead && !calleeFn.isAsync && !calleeFn.isGenerator) ? {
        pass: 1,
        cutoffHit: false,
        cutoffCount: 0,
        obsCount: 0,
        cutoffUsedRet: false,
        cutoffUsedArgObj: false,
        unseenArgKindHit: false,
        summary: null,
        obs: createRecPassObs(),
        passCache: new Map(),
        sccMembers: null,
        sccSummaries: null,
        sccObs: null,
        sccMemberAddedThisPass: false,
        delegatedTo: null,
        delegatedMemberKey: null,
      } : null,
    };
    const csFlags = (parentRootHeapUsedFns || (ctx && ctx.profiler))
      ? { usedRootHeap: false, recordReason: !!(ctx && ctx.profiler), nonCutoffReason: null }
      : null;
    const isStackCutoff = D.callStackContains(state, recursionFrame, csFlags);
    if (csFlags && csFlags.usedRootHeap && parentRootHeapUsedFns) parentRootHeapUsedFns.add(calleeFn.id);
    if (!isStackCutoff && csFlags && csFlags.nonCutoffReason && ctx && ctx.profiler) {
      profilerRecordRecNonCutoff(ctx.profiler, calleeFn, csFlags.nonCutoffReason);
    }
    if (isStackCutoff) {
      return handleRecursionCutoff({
        ctx, state, calleeFn, calleeVariant, thisValue, effArgsForCall, loc,
        argObjIds, existingRecRoot, enclosingSccHead, recMemberKey,
        collectReachableHeapTaint, markMayThrow,
      });
    }
    effectiveArgs = effArgsForCall;

    // --- C3 (D7): state-correlated function summary cache ---
    const cacheAllowed = !calleeFn.isGenerator &&
      (ctx.accept == null || ctx.accept.has(REASONS.SUMMARY_REUSED));
    if (!calleeFn._summaryCache) calleeFn._summaryCache = new Map();
    // Consult the module's transitive EffectSummary to determine whether this
    // call can possibly read from the caller's heap or closure slots: if no
    // param, capture, `this`, or liveSlot holds an ObjectRef/domCell and the
    // callee never transitively accesses global heap, its result is
    // heap-independent and can cache across arbitrary heap tags.
    const eff = effectSummaryOf(ctx, calleeFn);
    let slotFilterKeys = eff.usedSlotKeys;
    if (eff.accessesProps && slotFilterKeys !== null) {
      if (ctx._accessorSlotKeysWildcard) {
        slotFilterKeys = null;
      } else if (ctx._accessorSlotKeys && ctx._accessorSlotKeys.size > 0) {
        const combined = new Set(slotFilterKeys);
        for (const sk of ctx._accessorSlotKeys) combined.add(sk);
        slotFilterKeys = combined;
      }
    }
    const prevLiveSlots = ctx._liveSlots || null;
    const parentSlotReadLog = ctx._slotReadLog || null;
    const callerLiveBindings = (instr && instr.liveBindings) || null;
    const callerFn = (ctx && ctx.module && ctx._currentFnId)
      ? getFunctionById(ctx.module, ctx._currentFnId)
      : null;
    const callerFinalSlots = (callerFn && callerFn._finalSlotRegs) || null;
    let _capturedKeysCache;
    const getCallerCapturedKeys = () => {
      if (_capturedKeysCache === undefined) {
        _capturedKeysCache = callerFinalSlots ? getCapturedSlotKeySet(ctx) : null;
      }
      return _capturedKeysCache;
    };
    const matchSlotReadSnap = (slotSnap, checkFlowMeta) => {
      if (!slotSnap || slotSnap.length === 0) return true;
      const ck = getCallerCapturedKeys();
      for (let si = 0; si < slotSnap.length; si += 2) {
        const curVal = lookupCallerLiveSlot(prevLiveSlots, state, callerLiveBindings, callerFinalSlots, ck, slotSnap[si]);
        const cachedVal = slotSnap[si + 1];
        if (curVal !== cachedVal) {
          if (!(curVal && cachedVal && D.equals(curVal, cachedVal))) return false;
          if (checkFlowMeta && valueFlowMetaSig(curVal) !== valueFlowMetaSig(cachedVal)) return false;
        }
      }
      return true;
    };
    const valueHasHeapHandle = (root) => {
      if (!root) return false;
      if (root.kind === D.V.OBJECT || root.kind === D.V.CLOSURE ||
          root.domCell || root.entityId || root.boundCall || root._promiseBox) {
        return true;
      }
      if (!root.resolutionValue && !root.rejectionValue && root.kind !== D.V.DISJUNCT) {
        return false;
      }
      const stack = [root];
      const seen = new Set();
      while (stack.length > 0) {
        const v = stack.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
            v.domCell || v.entityId || v.boundCall || v._promiseBox) {
          return true;
        }
        if (v.resolutionValue) stack.push(v.resolutionValue);
        if (v.rejectionValue) stack.push(v.rejectionValue);
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) {
            if (v.variants[i]) stack.push(v.variants[i]);
          }
        }
      }
      return false;
    };
    let heapIndependentInputs = !eff.readsGlobalHeap && !ctx._builtinProtoTouched &&
      (!eff.usesThis || !valueHasHeapHandle(thisValue));
    if (heapIndependentInputs && calleeFn.params) {
      for (let i = 0; i < calleeFn.params.length; i++) {
        if (isArgDeadForRec(i)) continue;
        if (valueHasHeapHandle(D.getReg(calleeInit, calleeFn.params[i]))) {
          heapIndependentInputs = false;
          break;
        }
      }
    }
    if (heapIndependentInputs && effectiveArgs) {
      for (let i = 0; i < effectiveArgs.length; i++) {
        if (isArgDeadForRec(i)) continue;
        if (valueHasHeapHandle(effectiveArgs[i])) {
          heapIndependentInputs = false;
          break;
        }
      }
    }
    if (heapIndependentInputs && closureCaptures) {
      for (let i = 0; i < closureCaptures.length; i++) {
        const c = closureCaptures[i];
        if (c && c.innerReg != null && valueHasHeapHandle(D.getReg(calleeInit, c.innerReg))) {
          heapIndependentInputs = false;
          break;
        }
      }
    }
    let elemAliasTag = '';
    if (callOpts && callOpts.arrElemAlias && !isRecursive && calleeFn.params) {
      const { arrVal, elemArgIdx, idxArgIdx, arrArgIdx } = callOpts.arrElemAlias;
      if (arrVal && arrVal.kind === D.V.OBJECT && arrVal.objId &&
          elemArgIdx < normalParamCount && idxArgIdx < normalParamCount &&
          elemArgIdx < calleeFn.params.length && idxArgIdx < calleeFn.params.length) {
        const elemReg = calleeFn.params[elemArgIdx];
        const idxReg = calleeFn.params[idxArgIdx];
        const elemVal = D.getReg(calleeInit, elemReg);
        const idxVal = D.getReg(calleeInit, idxReg);
        if (elemVal && elemVal.kind !== D.V.BOTTOM && idxVal && idxVal.kind !== D.V.BOTTOM) {
          const idxRef = { key: 'r:' + idxReg, reg: idxReg, cellId: null };
          const objRefs = [];
          if (arrArgIdx < normalParamCount && arrArgIdx < calleeFn.params.length) {
            const arrParamReg = calleeFn.params[arrArgIdx];
            objRefs.push({ key: 'r:' + arrParamReg, reg: arrParamReg, cellId: null });
          }
          if (closureCaptures && closureCaptures.length > 0 && calleeInit.heap) {
            for (let ci = 0; ci < closureCaptures.length; ci++) {
              const cap = closureCaptures[ci];
              if (!cap || cap.innerReg == null) continue;
              const capVal = D.getReg(calleeInit, cap.innerReg);
              if (!capVal || capVal.kind !== D.V.OBJECT || !capVal.objId) continue;
              if (capVal.objId === arrVal.objId) {
                objRefs.push({ key: 'r:' + cap.innerReg, reg: cap.innerReg, cellId: null });
              } else {
                const capCell = D.overlayGet(calleeInit.heap, capVal.objId);
                const innerV = capCell && capCell.kind === 'ClosureCell' && capCell.fields ? capCell.fields.v : null;
                if (innerV && innerV.kind === D.V.OBJECT && innerV.objId === arrVal.objId) {
                  objRefs.push({ key: 'c:' + capVal.objId, reg: null, cellId: capVal.objId });
                }
              }
            }
          }
          const seededKeys = [];
          for (let ri = 0; ri < objRefs.length; ri++) {
            const meta = D.dynIdxKeyAndMeta(ctx, calleeInit, arrVal, idxVal, objRefs[ri], idxRef, false, null);
            if (!meta || meta.partial) continue;
            const regs = meta.regs.indexOf(elemReg) === -1 ? meta.regs.concat([elemReg]) : meta.regs;
            calleeInit = D.setDynIdx(calleeInit, meta.dynKey, {
              val: elemVal,
              objIds: meta.objIds,
              coveredObjIds: meta.coveredObjIds,
              partial: false,
              regs,
              cells: meta.cells,
              aliasReg: elemReg,
            });
            seededKeys.push(meta.dynKey);
          }
          if (seededKeys.length > 0) {
            elemAliasTag = '|ea=' + arrVal.objId + ':' + seededKeys.join(',');
          }
        }
      }
    }
    const thisObjIdForDyn = (() => {
      if (!thisValue || thisValue.kind === D.V.BOTTOM) return null;
      if (thisValue.kind === D.V.OBJECT && thisValue.objId) return thisValue.objId;
      if (thisValue.kind === D.V.DISJUNCT && Array.isArray(thisValue.variants) && thisValue.variants.length > 0) {
        let first = null;
        for (let vi = 0; vi < thisValue.variants.length; vi++) {
          const vv = thisValue.variants[vi];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind !== D.V.OBJECT || !vv.objId) return null;
          if (!first) first = vv.objId;
        }
        return first;
      }
      return null;
    })();
    const callerThisArgReg = (instr && instr.thisArg != null &&
      D.getReg(state, instr.thisArg) === origCallerThisValue) ? instr.thisArg : null;
    const callerThisDef = (callerThisArgReg != null && callerFn && callerFn._defs)
      ? callerFn._defs.get(callerThisArgReg) : null;
    const callerThisDynKey = (callerThisDef && callerThisDef.op === OP.GET_THIS && !callerThisDef.isNewTarget)
      ? 'this' : (callerThisArgReg != null ? String(callerThisArgReg) : null);
    const calleeThisDynKey = calleeFn.isArrow ? null : 'this';
    let callerToParamDyn = null;
    let paramToCallerDyn = null;
    let directArgRegs = null;
    if (instr && Array.isArray(instr.args) &&
        !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
        !(instr.op === OP.CALL && (instr.methodName === 'call' || instr.methodName === 'apply') && instr.args.length !== effectiveArgs.length) &&
        Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
      const nMap = Math.min(calleeFn.params.length, instr.args.length);
      for (let pi = 0; pi < nMap; pi++) {
        if (isArgDeadForRec(pi)) continue;
        const pReg = calleeFn.params[pi];
        const aReg = instr.args[pi];
        if (pReg == null || aReg == null) continue;
        if (D.getReg(state, aReg) !== origCallerEffectiveArgs[pi]) continue;
        if (!directArgRegs) directArgRegs = [];
        directArgRegs[pi] = aReg;
        if (!callerToParamDyn) {
          callerToParamDyn = new Map();
          paramToCallerDyn = new Map();
        }
        const aKey = 'r:' + aReg;
        const pKey = 'r:' + pReg;
        if (!callerToParamDyn.has(aKey)) callerToParamDyn.set(aKey, { part: pKey, trackReg: pReg });
        if (!paramToCallerDyn.has(pKey)) paramToCallerDyn.set(pKey, { part: aKey, trackReg: aReg });
      }
    }
    let entryKeyOwnerRel = null;
    let entryKeyOwnerTag = '';
    let entryParamSregBindings = null;
    if (directArgRegs && effectiveArgs && Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
      if (!calleeFn.usesArguments && !calleeFn.hasDirectEval) {
        for (let pi = 0; pi < directArgRegs.length; pi++) {
          const aReg = directArgRegs[pi];
          const pReg = calleeFn.params[pi];
          if (aReg == null || pReg == null || pi === calleeFn.restParamIndex) continue;
          const callerSTok = resolveSummaryArrRegToken(ctx, aReg, state);
          if (!callerSTok) continue;
          if (!entryParamSregBindings) entryParamSregBindings = [];
          entryParamSregBindings.push([pReg, callerSTok]);
        }
      }
      let anyArgHasKO = false;
      const nCheck = Math.min(calleeFn.params.length, effectiveArgs.length);
      for (let ai = 0; ai < nCheck; ai++) {
        if (ai === calleeFn.restParamIndex || isArgDeadForRec(ai)) continue;
        if (valHasKeyOwnerTokens(effectiveArgs[ai])) { anyArgHasKO = true; break; }
      }
      if (anyArgHasKO) {
        const tokToParamIndices = new Map();
        const sregRootToParamIndices = new Map();
        for (let pi = 0; pi < directArgRegs.length; pi++) {
          if (directArgRegs[pi] == null || pi === calleeFn.restParamIndex) continue;
          const cTok = resolveOwnKeyRefToken(ctx, state, directArgRegs[pi], false);
          if (cTok) {
            let list = tokToParamIndices.get(cTok);
            if (!list) { list = []; tokToParamIndices.set(cTok, list); }
            list.push(pi);
          }
          const sTok = resolveSummaryArrRegToken(ctx, directArgRegs[pi], state);
          if (sTok) {
            const sRoot = canonicalSregRoot(ctx, sTok);
            if (sRoot) {
              let slist = sregRootToParamIndices.get(sRoot);
              if (!slist) { slist = []; sregRootToParamIndices.set(sRoot, slist); }
              slist.push(pi);
            }
          }
        }
        if (tokToParamIndices.size > 0 || sregRootToParamIndices.size > 0) {
          const tagParts = [];
          const matchedInBTokToParamIndices = new Map();
          for (let ai = 0; ai < nCheck; ai++) {
            if (ai === calleeFn.restParamIndex || isArgDeadForRec(ai)) continue;
            const av = effectiveArgs[ai];
            if (!valHasKeyOwnerTokens(av)) continue;
            const vs = D.disjunctVariants(av);
            const matchedOwn = new Set();
            const matchedForIn = new Set();
            const matchedInB = new Set();
            let inBVariantHits = 0;
            let nonBottomVariants = 0;
            let argMatched = false;
            for (let vi = 0; vi < vs.length; vi++) {
              const u = vs[vi];
              if (!u || u.kind === D.V.BOTTOM) continue;
              nonBottomVariants++;
              if (u.ownKeyOf) {
                for (const tok of u.ownKeyOf) {
                  const pis = tokToParamIndices.get(tok);
                  if (pis) {
                    argMatched = true;
                    for (let k = 0; k < pis.length; k++) matchedOwn.add(pis[k]);
                  }
                }
              }
              if (u.forInOf) {
                for (const tok of u.forInOf) {
                  const pis = tokToParamIndices.get(tok);
                  if (pis) {
                    argMatched = true;
                    for (let k = 0; k < pis.length; k++) matchedForIn.add(pis[k]);
                  }
                }
              }
              if (u.inBoundsOf && sregRootToParamIndices.size > 0) {
                let uHitInB = false;
                const curSeEp = (ctx && ctx._arrShrinkEpoch) || 0;
                for (const rawTok of u.inBoundsOf) {
                  let tok = rawTok;
                  if (typeof rawTok === 'string') {
                    const seIdx = rawTok.indexOf('@se:');
                    if (seIdx !== -1) {
                      if (Number(rawTok.slice(seIdx + 4)) !== curSeEp) continue;
                      tok = rawTok.slice(0, seIdx);
                    }
                  }
                  const tRoot = canonicalSregRoot(ctx, tok);
                  const pis = tRoot ? sregRootToParamIndices.get(tRoot) : null;
                  if (pis) {
                    argMatched = true;
                    uHitInB = true;
                    let mlist = matchedInBTokToParamIndices.get(tok);
                    if (!mlist) { mlist = []; matchedInBTokToParamIndices.set(tok, mlist); }
                    for (let k = 0; k < pis.length; k++) {
                      matchedInB.add(pis[k]);
                      if (mlist.indexOf(pis[k]) === -1) mlist.push(pis[k]);
                    }
                  }
                }
                if (uHitInB) inBVariantHits++;
              }
            }
            if (argMatched) {
              if (!entryKeyOwnerRel) {
                entryKeyOwnerRel = { argIndices: [], tokToParamIndices, inBTokToParamIndices: matchedInBTokToParamIndices };
              }
              entryKeyOwnerRel.argIndices.push(ai);
              const sub = [];
              if (matchedOwn.size > 0) sub.push('o:' + Array.from(matchedOwn).sort((a, b) => a - b).join('+'));
              if (matchedForIn.size > 0) sub.push('f:' + Array.from(matchedForIn).sort((a, b) => a - b).join('+'));
              if (matchedInB.size > 0) {
                const allV = (nonBottomVariants > 0 && inBVariantHits === nonBottomVariants) ? '!' : '?';
                sub.push('ib' + allV + ':' + Array.from(matchedInB).sort((a, b) => a - b).join('+'));
              }
              tagParts.push(ai + ':' + sub.join(','));
            }
          }
          if (tagParts.length > 0) {
            entryKeyOwnerTag = '|ko=' + tagParts.join(';');
          }
        }
      }
    }
    const rebindDynIdx = (srcDynIdx, fromThisKey, toThisKey, toTrackReg, validThisObjId, partMap) => {
      if (!srcDynIdx) return null;
      const fromPrefix = (fromThisKey != null && toThisKey != null && validThisObjId != null)
        ? ('rp:' + fromThisKey + ':') : null;
      const toPrefix = fromPrefix ? ('rp:' + toThisKey + ':') : null;
      const rebindPart = (part) => {
        if (part.startsWith('c:') || part.startsWith('p:')) return { part, trackReg: null };
        if (fromPrefix && part.startsWith(fromPrefix)) {
          return { part: toPrefix + part.slice(fromPrefix.length), trackReg: toTrackReg };
        }
        if (partMap && partMap.has(part)) return partMap.get(part);
        return null;
      };
      let out = null;
      for (const dk in srcDynIdx) {
        const sep = dk.indexOf('\0');
        if (sep === -1) continue;
        const ro = rebindPart(dk.slice(0, sep));
        if (!ro) continue;
        const rk = rebindPart(dk.slice(sep + 1));
        if (!rk) continue;
        const e = srcDynIdx[dk];
        if (!e || (!e.specialOnly && (!e.val || e.val.kind === D.V.BOTTOM))) continue;
        // `OPAQUE_JSON_COV_ID` entries are intraprocedural (dropped across
        // every CALL by `dropOpaqueDynIdx` in the worklist), so rebinding
        // them across call boundaries is dead on exit and would only defeat
        // function summary caching on entry.
        if (e.coveredObjIds && (e.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
            e.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) continue;
        const regs = [];
        if (ro.trackReg != null) regs.push(ro.trackReg);
        if (rk.trackReg != null && regs.indexOf(rk.trackReg) === -1) regs.push(rk.trackReg);
        let reboundSameVal = null;
        const pushReboundSame = (reg) => {
          if (reg == null || !partMap) return;
          const mapped = partMap.get('r:' + reg);
          if (mapped && mapped.trackReg != null) {
            if (!reboundSameVal) reboundSameVal = [];
            if (reboundSameVal.indexOf(mapped.trackReg) === -1) reboundSameVal.push(mapped.trackReg);
          }
        };
        if (!e.partial || e.specialOnly) {
          if (!e.partial && e.aliasReg != null) pushReboundSame(e.aliasReg);
          if (e.sameValRegs && e.sameValRegs.length > 0) {
            for (let si = 0; si < e.sameValRegs.length; si++) pushReboundSame(e.sameValRegs[si]);
          }
        }
        if (e.specialOnly && (!reboundSameVal || reboundSameVal.length === 0)) continue;
        const reboundEntry = {
          val: e.specialOnly ? null : e.val,
          objIds: e.objIds,
          coveredObjIds: e.specialOnly ? [] : e.coveredObjIds,
          partial: e.specialOnly ? true : !!e.partial,
          regs,
          cells: e.cells,
          aliasReg: null,
          sameValRegs: reboundSameVal,
        };
        if (e.specialOnly) {
          reboundEntry.specialOnly = true;
          reboundEntry.protoStable = !!e.protoStable;
          reboundEntry.ctorStable = !!e.ctorStable;
          if (e.stableProps && e.stableProps.length > 0) {
            reboundEntry.stableProps = e.stableProps;
          }
        }
        if (!out) out = [];
        out.push({
          key: ro.part + '\0' + rk.part,
          entry: reboundEntry,
        });
      }
      return out;
    };
    const entryReboundDynIdx = (!isRecursive && state.dynIdx)
      ? rebindDynIdx(state.dynIdx, callerThisDynKey, calleeThisDynKey, null, thisObjIdForDyn, callerToParamDyn)
      : null;
    let entryDynCellChecks = null;
    let entryDynKeys = null;
    let entryDynEntryByKey = null;
    let dynIdxBypassCache = false;
    let dynIdxBypassDetail = null;
    if (entryReboundDynIdx && entryReboundDynIdx.length > 0) {
      entryDynKeys = new Set();
      entryDynEntryByKey = new Map();
      const checks = [];
      const seenCheck = new Set();
      let allCellBacked = true;
      for (let di = 0; di < entryReboundDynIdx.length; di++) {
        const item = entryReboundDynIdx[di];
        calleeInit = D.setDynIdx(calleeInit, item.key, item.entry);
        entryDynKeys.add(item.key);
        entryDynEntryByKey.set(item.key, item.entry);
        const sep = item.key.indexOf('\0');
        const ro = sep !== -1 ? item.key.slice(0, sep) : '';
        let cid = null;
        let prop = null;
        if (ro.startsWith('c:')) {
          cid = ro.slice(2);
        } else if (ro.startsWith('own:c:')) {
          cid = ro.slice(6);
        } else if (ro.startsWith('p:')) {
          const lc = ro.lastIndexOf(':');
          if (lc > 2) { cid = ro.slice(2, lc); prop = ro.slice(lc + 1); }
        } else if (ro.startsWith('own:p:')) {
          const lc = ro.lastIndexOf(':');
          if (lc > 6) { cid = ro.slice(6, lc); prop = ro.slice(lc + 1); }
        }
        if (cid) {
          const ck = cid + '\0' + (prop === null ? '*' : prop);
          if (!seenCheck.has(ck)) {
            seenCheck.add(ck);
            checks.push({ cid, prop });
          }
        } else {
          allCellBacked = false;
          if (!dynIdxBypassDetail && ctx && ctx.profiler) {
            dynIdxBypassDetail = 'entry:' + item.key.replace('\0', '][');
          }
        }
      }
      if (allCellBacked && checks.length > 0) {
        entryDynCellChecks = checks;
      } else {
        dynIdxBypassCache = true;
      }
    }
    let calleeSameValPairs = null;
    let entrySameValTag = '';
    if (directArgRegs && directArgRegs.length >= 2 && Array.isArray(calleeFn.params) &&
        !calleeFn.usesArguments && !calleeFn.hasDirectEval) {
      const svTags = [];
      const nSv = Math.min(directArgRegs.length, calleeFn.params.length);
      for (let i = 0; i < nSv; i++) {
        if (i === calleeFn.restParamIndex) continue;
        const ri = directArgRegs[i];
        const pi = calleeFn.params[i];
        if (ri == null || pi == null) continue;
        for (let j = i + 1; j < nSv; j++) {
          if (j === calleeFn.restParamIndex) continue;
          const rj = directArgRegs[j];
          const pj = calleeFn.params[j];
          if (rj == null || pj == null) continue;
          if (D.areSameValueRegs(ctx, state, ri, rj)) {
            if (!calleeSameValPairs) calleeSameValPairs = new Set();
            const pk = pi < pj ? (pi + '\0' + pj) : (pj + '\0' + pi);
            calleeSameValPairs.add(pk);
            svTags.push(i + '=' + j);
          }
        }
      }
      if (svTags.length > 0) entrySameValTag = '|sv=' + svTags.join(',');
    }
    const pathKey = ctx.currentPath ? ctx.currentPath.expr : '';
    const heapTag = heapIdentityTag(ctx, calleeInit.heap);
    // Use assumption-ID-free fingerprints (`recFp`) for summary cache lookup so
    // semantically identical calls whose inputs accumulated extra audit
    // `assumptionIds` across loop iterations still hit the summary cache; any
    // extra caller assumptionIds are merged back onto the cached return/state
    // upon hit so assumption provenance stays intact.
    const noThisSafe = !eff.usesThis && !calleeFn.hasDirectEval && !calleeFn.isArrow;
    const cacheArgsBaseFp = (noThisSafe && thisValue) ? recFpParts.noThis : recFp;
    const extraArgsTag = (elemAliasTag || '') + entryKeyOwnerTag + entrySameValTag;
    const cacheArgsFp = extraArgsTag ? (cacheArgsBaseFp + extraArgsTag) : cacheArgsBaseFp;
    const pureArgsFp = (heapIndependentInputs && !extraArgsTag && noThisSafe && thisValue)
      ? recFpParts.noThis
      : cacheArgsFp;
    const canParamMask = !!(
      Array.isArray(calleeFn.params) && recFpParts.paramFps &&
      !calleeFn.usesArguments && !calleeFn.hasDirectEval &&
      calleeFn.restParamIndex == null && !calleeFn.isGenerator &&
      !calleeFn.isAsync && !elemAliasTag
    );
    const buildMaskedArgsFp = (maskStr) => {
      const pfs = recFpParts.paramFps;
      const parts = ['pm=', maskStr, '|p='];
      for (let i = 0; i < pfs.length; i++) {
        parts.push(maskStr[i] === '1' ? pfs[i] : '*', ',');
      }
      if (recFpParts.capsPart) parts.push(recFpParts.capsPart);
      if (!noThisSafe && recFpParts.thisPart) parts.push(recFpParts.thisPart);
      if (extraArgsTag) parts.push(extraArgsTag);
      return parts.join('');
    };
    // Structured snapshot of every non-heap side-channel mutation epoch on `ctx`.
    // `ctx._mutCount` is strictly the `refinedProps` liveness epoch; include it
    // in `epochKey` only when the call's inputs actually carry live `refinedProps`,
    // so unrelated opaque-property writes elsewhere in the program do not bust
    // every function summary cache. On cache hits whose cached walk bumped
    // `_mutCount`, bump `_mutCount` on replay so caller `refinedProps` stay sound.
    const valHasRefinedProps = (root, entryMutCount) => valueHasLiveEpochRefinedProps(ctx, root, entryMutCount);
    const liveRefPropsFp = (root) => {
      if (!root || !ctx._hasRefinements) return '';
      const parts = [];
      const st = [root];
      const seen = new Set();
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.refinedProps && GEN.refinementLive(ctx, v.refinedProps)) {
          const ks = Object.keys(v.refinedProps).sort();
          if (ks.length > 0) {
            const pfx = (ctx._refinementEpoch && ctx._refinementEpoch.has(v.refinedProps)) ? '*' : '!';
            let s = pfx + '{';
            for (let ki = 0; ki < ks.length; ki++) {
              if (ki > 0) s += ',';
              s += ks[ki] + '=' + D.valueFingerprint(v.refinedProps[ks[ki]], true);
            }
            s += '}';
            parts.push(s);
          }
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) st.push(v.variants[i]);
        }
      }
      return parts.length > 0 ? parts.join('+') : '';
    };
    let liveRpTag = '';
    let rpThisPart = '';
    let rpArgParts = null;
    let rpCapParts = null;
    if (ctx._hasRefinements) {
      const rpParts = [];
      const tRp = noThisSafe ? '' : liveRefPropsFp(thisValue);
      if (tRp) { rpThisPart = 't:' + tRp; rpParts.push(rpThisPart); }
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          const aRp = liveRefPropsFp(effectiveArgs[ai]);
          if (aRp) {
            const tok = 'a' + ai + ':' + aRp;
            rpParts.push(tok);
            if (!rpArgParts) rpArgParts = new Map();
            rpArgParts.set(ai, tok);
          }
        }
      }
      if (closureCaptures) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cRp = liveRefPropsFp(closureCaptures[ci] && closureCaptures[ci].value);
          if (cRp) {
            const tok = 'c' + ci + ':' + cRp;
            rpParts.push(tok);
            if (!rpCapParts) rpCapParts = [];
            rpCapParts.push(tok);
          }
        }
      }
      if (rpParts.length > 0) liveRpTag = '|rp=' + rpParts.join(';');
    }
    const preEp = snapshotEpochs(ctx);
    const baseEpochKey = epochCacheTag(preEp, false);
    const epochKey = baseEpochKey + liveRpTag;
    const buildMaskedEpochKey = (maskStr) => {
      if (!liveRpTag) return baseEpochKey;
      const parts = [];
      if (rpThisPart) parts.push(rpThisPart);
      if (rpArgParts) {
        for (let ai = 0; ai < maskStr.length; ai++) {
          if (maskStr[ai] === '1') {
            const tok = rpArgParts.get(ai);
            if (tok) parts.push(tok);
          }
        }
      }
      if (rpCapParts) {
        for (let ci = 0; ci < rpCapParts.length; ci++) parts.push(rpCapParts[ci]);
      }
      return parts.length > 0 ? (baseEpochKey + '|rp=' + parts.join(';')) : baseEpochKey;
    };
    const parentBranchTestSyms = ctx._branchTestSyms || null;
    const projectPathKeyForSyms = (p, symSet) => {
      if (!p || !symSet || symSet.size === 0) return '';
      if (p.incompatible) return null;
      const pSorts = p.sorts;
      if (pSorts) {
        let intersects = false;
        for (const s of symSet) {
          if (Object.prototype.hasOwnProperty.call(pSorts, s)) { intersects = true; break; }
        }
        if (!intersects) return '';
      }
      const root = SMT.astOf(p);
      if (!root) return null;
      const conjs = [];
      const stk = [root];
      while (stk.length > 0) {
        const cur = stk.pop();
        if (!cur) continue;
        if (cur.op === 'and' && Array.isArray(cur.args)) {
          for (let i = cur.args.length - 1; i >= 0; i--) stk.push(cur.args[i]);
        } else {
          conjs.push(cur);
        }
      }
      const cSyms = new Array(conjs.length);
      for (let i = 0; i < conjs.length; i++) {
        const syms = [];
        const ws = [conjs[i]];
        while (ws.length > 0) {
          const n = ws.pop();
          if (!n) continue;
          if (n.sym !== undefined) syms.push(n.sym);
          else if (Array.isArray(n.args)) {
            for (let ai = 0; ai < n.args.length; ai++) ws.push(n.args[ai]);
          }
        }
        cSyms[i] = syms;
      }
      const active = new Set(symSet);
      const picked = new Uint8Array(conjs.length);
      let anyPicked = false;
      let changed = true;
      while (changed) {
        changed = false;
        for (let i = 0; i < conjs.length; i++) {
          if (picked[i]) continue;
          const syms = cSyms[i];
          let hit = false;
          for (let si = 0; si < syms.length; si++) {
            if (active.has(syms[si])) { hit = true; break; }
          }
          if (hit) {
            picked[i] = 1;
            anyPicked = true;
            changed = true;
            for (let si = 0; si < syms.length; si++) active.add(syms[si]);
          }
        }
      }
      if (!anyPicked) return '';
      const parts = [];
      for (let i = 0; i < conjs.length; i++) {
        if (picked[i]) parts.push(SMT.serializeSmtAst(conjs[i]));
      }
      parts.sort();
      return parts.join('\x02');
    };
    const pathProjOk = (entry) => {
      if (!entry || !entry.testedSyms || entry.testedSyms.size === 0) return true;
      const pk = projectPathKeyForSyms(callerPath, entry.testedSyms);
      return pk !== null && pk === entry.projPathKey;
    };
    const pureCacheKey = (heapIndependentInputs && !elemAliasTag)
      ? ('b=' + calleeFn.id + '|a=' + pureArgsFp + '|p=' + pathKey + epochKey)
      : null;
    const pureAnyPathKey = (heapIndependentInputs && !elemAliasTag)
      ? ('b=' + calleeFn.id + '|a=' + pureArgsFp + '|p=*' + epochKey)
      : null;
    const baseCacheKey = 'b=' + calleeFn.id + '|a=' + cacheArgsFp + '|h=' + heapTag + '|p=' + pathKey + epochKey;
    const siteCacheKey = baseCacheKey + '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
    const fpBaseKey = 'fp=' + calleeFn.id + '|a=' + cacheArgsFp + '|p=' + pathKey + epochKey;
    const fpSiteKey = fpBaseKey + '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
    const fpAnyPBaseKey = 'fp=' + calleeFn.id + '|a=' + cacheArgsFp + '|p=*' + epochKey;
    const fpAnyPSiteKey = fpAnyPBaseKey + '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
    const parentReadLog = state.heap ? state.heap._readLog : undefined;
    const rawPreCallHeap = D.overlayWithoutReadLog(calleeInit.heap);

    // Structural canonicalization for freshly allocated plain Object/Array
    // arguments (`f({ a, b })` at different literal/call sites): alpha-rename
    // non-captured, non-global plain data `objId`s to `$A0, $A1, ...` + cell
    // fingerprint so read-only callees (e.g. error formatters / helpers) hit
    // the summary cache across distinct literal allocation sites while
    // preserving exact ECMA-262 §7.2.15 reference aliasing (`f(x, x)` vs `f(x, y)`).
    let structCanon = undefined;
    const getStructCanon = () => {
      if (structCanon !== undefined) return structCanon;
      structCanon = null;
      if (heapIndependentInputs || elemAliasTag || !rawPreCallHeap) return null;
      const capObjIds = new Set();
      if (closureCaptures && closureCaptures.length > 0) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (!cap || cap.innerReg == null) continue;
          const cv = D.getReg(calleeInit, cap.innerReg);
          if (!cv) continue;
          for (const vv of D.disjunctVariants(cv)) {
            if (vv && vv.kind === D.V.OBJECT && vv.objId) capObjIds.add(vv.objId);
          }
        }
      }
      const oidToCanon = new Map();
      const canonOids = [];
      const canonCells = [];
      const tryAddOid = (oid) => {
        if (typeof oid !== 'string' || oidToCanon.has(oid) || capObjIds.has(oid)) return;
        if (oid.startsWith('builtin:') || oid.startsWith('dom:') || oid.startsWith('env:')) return;
        const c = D.overlayGetRaw(rawPreCallHeap, oid);
        if (!c || (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array')) return;
        if (c.getters || c.setters || D.cellMeta(c, 'hasAccessor')) return;
        oidToCanon.set(oid, '$A' + canonOids.length);
        canonOids.push(oid);
        canonCells.push(c);
      };
      const scanArg = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return;
        if (v.kind === D.V.OBJECT && v.objId) tryAddOid(v.objId);
      };
      if (eff.usesThis && thisValue) scanArg(thisValue);
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          scanArg(effectiveArgs[ai]);
        }
      }
      if (canonOids.length === 0) return null;
      let stArgsFp = eff.usesThis ? cacheArgsFp : recFpParts.noThis;
      for (let i = 0; i < canonOids.length; i++) {
        const oid = canonOids[i];
        const tag = '$A' + i + '@' + D.cellCacheFingerprint(canonCells[i]);
        stArgsFp = stArgsFp.split(oid).join(tag);
      }
      structCanon = {
        oidToCanon,
        canonOids,
        canonCells,
        structKey: 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=' + pathKey + epochKey,
        structAnyPKey: 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=*' + epochKey,
      };
      return structCanon;
    };
    // Alpha-canonicalization of unconstrained SMT symbol names in summary keys:
    // two calls whose inputs differ only by arbitrary fresh symbol names
    // unconstrained by `callerPath` (e.g. `data.0_16` vs `data.1_25`) share the
    // exact same summary — including pure/read-only outputs whose formulas only
    // mention direct unconstrained input symbols (renamed via `SMT.renameSymbols`)
    // — while preserving exact symbol aliasing (`f(x, x)` vs `f(x, y)`), SMT
    // sorts, and root provenance classes.
    const renameValFormulas = (root, symMap, forFp) => {
      if (!root || root.kind === D.V.BOTTOM || !symMap || symMap.size === 0) return root;
      const memo = new Map();
      const walk = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return v;
        if (memo.has(v)) return memo.get(v);
        // Break cycles conservatively by storing identity first.
        memo.set(v, v);
        let out = v;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          let changed = false;
          const nextVars = new Array(v.variants.length);
          for (let i = 0; i < v.variants.length; i++) {
            const nv = walk(v.variants[i]);
            nextVars[i] = nv;
            if (nv !== v.variants[i]) changed = true;
          }
          let nf = v.formula;
          if (nf) {
            const rf = SMT.renameSymbols(nf, symMap);
            if (rf !== nf) { nf = rf; changed = true; }
          }
          if (changed) {
            out = forFp
              ? Object.freeze(Object.assign({}, v, { variants: nextVars, formula: nf }))
              : (nf !== v.formula
                ? Object.freeze(Object.assign({}, D.disjunct(nextVars, v.provenance, ctx.typeDB), { formula: nf }))
                : D.disjunct(nextVars, v.provenance, ctx.typeDB));
          }
        } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures) && v.captures.length > 0) {
          let changed = false;
          const nextCaps = new Array(v.captures.length);
          for (let i = 0; i < v.captures.length; i++) {
            const c = v.captures[i];
            if (c && c.value) {
              const nv = walk(c.value);
              if (nv !== c.value) {
                changed = true;
                nextCaps[i] = Object.freeze(Object.assign({}, c, { value: nv }));
                continue;
              }
            }
            nextCaps[i] = c;
          }
          if (changed) out = Object.freeze(Object.assign({}, v, { captures: nextCaps }));
        } else {
          let patch = null;
          if (v.formula) {
            const nf = SMT.renameSymbols(v.formula, symMap);
            if (nf !== v.formula) patch = { formula: nf };
          }
          if (v.kind === D.V.OPAQUE) {
            if (v.resolutionValue) {
              const nr = walk(v.resolutionValue);
              if (nr !== v.resolutionValue) { if (!patch) patch = {}; patch.resolutionValue = nr; }
            }
            if (v.rejectionValue) {
              const nj = walk(v.rejectionValue);
              if (nj !== v.rejectionValue) { if (!patch) patch = {}; patch.rejectionValue = nj; }
            }
          }
          if (patch) out = Object.freeze(Object.assign({}, v, patch));
        }
        memo.set(v, out);
        return out;
      };
      return walk(root);
    };
    const renamePatchFormulas = (patch, symMap) => {
      if (!patch || !symMap || symMap.size === 0) return patch;
      let nextPatch = null;
      for (const [cid, cell] of patch) {
        if (!cell) continue;
        let mapPatch = null;
        for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
          const mName = D.CELL_VALUE_MAPS[mi];
          const m = cell[mName];
          if (!m) continue;
          let sub = null;
          for (const fk in m) {
            const ov = m[fk];
            const nv = renameValFormulas(ov, symMap);
            if (nv !== ov) {
              if (!sub) sub = Object.create(null);
              sub[fk] = nv;
            }
          }
          if (sub) {
            if (!mapPatch) mapPatch = Object.create(null);
            mapPatch[mName] = sub;
          }
        }
        if (mapPatch) {
          if (!nextPatch) nextPatch = new Map(patch);
          nextPatch.set(cid, D.cellPatchMaps(cell, mapPatch));
        }
      }
      return nextPatch || patch;
    };
    const renameFieldPatchFormulas = (fPatch, symMap) => {
      if (!fPatch || !symMap || symMap.size === 0) return fPatch;
      let nextFP = null;
      for (const [cid, delta] of fPatch) {
        if (!delta || !delta.entries) continue;
        let changed = false;
        const nextEntries = new Array(delta.entries.length);
        for (let ei = 0; ei < delta.entries.length; ei++) {
          const ent = delta.entries[ei];
          if (ent && ent.hasVal && ent.val) {
            const nv = renameValFormulas(ent.val, symMap);
            if (nv !== ent.val) {
              changed = true;
              nextEntries[ei] = Object.assign({}, ent, { val: nv });
              continue;
            }
          }
          nextEntries[ei] = ent;
        }
        if (changed) {
          if (!nextFP) nextFP = new Map(fPatch);
          nextFP.set(cid, Object.assign({}, delta, { entries: nextEntries }));
        }
      }
      return nextFP || fPatch;
    };
    let _alphaScan = undefined;
    const getAlphaScan = () => {
      if (_alphaScan !== undefined) return _alphaScan;
      _alphaScan = null;
      const pathSorts = (callerPath && callerPath.sorts) || null;
      const unconstrainedSet = new Set();
      const symSortMap = new Map();
      const conflictedSyms = new Set();
      const st = [];
      const paramCount = calleeFn.params ? calleeFn.params.length : 0;
      if (calleeFn.params) {
        for (let i = 0; i < paramCount; i++) {
          if (isArgDeadForRec(i)) continue;
          const pv = D.getReg(calleeInit, calleeFn.params[i]);
          if (pv) st.push(pv);
        }
      }
      if (effectiveArgs && effectiveArgs.length > paramCount) {
        for (let ai = paramCount; ai < effectiveArgs.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          if (effectiveArgs[ai]) st.push(effectiveArgs[ai]);
        }
      }
      if (closureCaptures) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const c = closureCaptures[ci];
          const cv = c ? (c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : c.value) : null;
          if (cv) st.push(cv);
        }
      }
      if (!noThisSafe && thisValue) st.push(thisValue);
      const scanFormulaSorts = (f, markConflicted) => {
        if (!f) return;
        const fStack = [f];
        const fSeen = new Set();
        while (fStack.length > 0) {
          const cf = fStack.pop();
          if (!cf || fSeen.has(cf)) continue;
          fSeen.add(cf);
          if (cf.sorts) {
            for (const sn in cf.sorts) {
              if (markConflicted) {
                conflictedSyms.add(sn);
              } else if (!pathSorts || !Object.prototype.hasOwnProperty.call(pathSorts, sn)) {
                const srt = cf.sorts[sn];
                if (symSortMap.has(sn) && symSortMap.get(sn) !== srt) {
                  conflictedSyms.add(sn);
                } else {
                  symSortMap.set(sn, srt);
                  unconstrainedSet.add(sn);
                }
              }
            }
          }
          if (cf._indexOfZero) {
            if (cf._indexOfZero.haystack) fStack.push(cf._indexOfZero.haystack);
            if (cf._indexOfZero.needle) fStack.push(cf._indexOfZero.needle);
          }
          if (cf._lastIndexOfZero) {
            if (cf._lastIndexOfZero.haystack) fStack.push(cf._lastIndexOfZero.haystack);
            if (cf._lastIndexOfZero.needle) fStack.push(cf._lastIndexOfZero.needle);
          }
        }
      };
      const markValSymsConflicted = (rv) => {
        if (!rv) return;
        const rs = [rv];
        const rSeen = new Set();
        while (rs.length > 0) {
          const x = rs.pop();
          if (!x || rSeen.has(x)) continue;
          rSeen.add(x);
          if (x.formula) scanFormulaSorts(x.formula, true);
          if (x.kind === D.V.DISJUNCT && Array.isArray(x.variants)) {
            for (let i = 0; i < x.variants.length; i++) if (x.variants[i]) rs.push(x.variants[i]);
          } else if (x.kind === D.V.OPAQUE) {
            if (x.resolutionValue) rs.push(x.resolutionValue);
            if (x.rejectionValue) rs.push(x.rejectionValue);
          }
        }
      };
      const seenV = new Set();
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seenV.has(v)) continue;
        seenV.add(v);
        if (v.formula) scanFormulaSorts(v.formula, false);
        if (v.refinedProps && ctx._hasRefinements && GEN.refinementLive(ctx, v.refinedProps)) {
          for (const rk in v.refinedProps) markValSymsConflicted(v.refinedProps[rk]);
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) if (v.variants[i]) st.push(v.variants[i]);
        } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
          for (let i = 0; i < v.captures.length; i++) {
            const cv = v.captures[i] && v.captures[i].value;
            if (cv) st.push(cv);
          }
        } else if (v.kind === D.V.OPAQUE) {
          if (v.resolutionValue) st.push(v.resolutionValue);
          if (v.rejectionValue) st.push(v.rejectionValue);
        }
      }
      for (const sn of conflictedSyms) unconstrainedSet.delete(sn);
      if (unconstrainedSet.size === 0) return null;
      const symTable = (ctx && ctx._symbolTable) || null;
      const clsCache = new Map();
      const symRootClass = (sn) => {
        const hit = clsCache.get(sn);
        if (hit !== undefined) return hit;
        let cls = '';
        if (symTable && symTable[sn]) {
          let cur = sn;
          let meta = symTable[cur];
          const guard = new Set();
          while (meta && meta.parent && symTable[meta.parent] && !guard.has(cur)) {
            guard.add(cur);
            const pMeta = symTable[meta.parent];
            if (pMeta.splitRoot && typeof meta.splitIndex === 'number' && meta.splitIndex > 0) {
              cls = meta.parent + '#' + meta.splitIndex + (pMeta.jsonEncoded ? ':J' : '');
              clsCache.set(sn, cls);
              return cls;
            }
            cur = meta.parent;
            meta = pMeta;
          }
          cls = cur + (meta && meta.jsonEncoded ? ':J' : '');
        }
        clsCache.set(sn, cls);
        return cls;
      };
      _alphaScan = { unconstrainedSet, symSortMap, symRootClass };
      return _alphaScan;
    };
    const buildAlphaCanonFor = (maskStr, allowPure, epKeyStr) => {
      const scan = getAlphaScan();
      if (!scan) return null;
      const { unconstrainedSet, symSortMap, symRootClass } = scan;
      const symToIdx = new Map();
      const idxToSym = [];
      const canonSymMap = new Map();
      const registerSym = (raw) => {
        if (!unconstrainedSet.has(raw)) return false;
        let idx = symToIdx.get(raw);
        if (idx === undefined) {
          idx = idxToSym.length;
          symToIdx.set(raw, idx);
          idxToSym.push(raw);
          canonSymMap.set(raw, '$U' + idx + '<' + symRootClass(raw) + ':' + (symSortMap.get(raw) || '') + '>');
        }
        return true;
      };
      const collectFormulaSyms = (f) => {
        if (!f) return false;
        let hit = false;
        if (f.expr) {
          const matches = f.expr.match(/\|[^|]+\||"(?:""|[^"])*"|[^\s()|"]+/g);
          if (matches) {
            for (let mi = 0; mi < matches.length; mi++) {
              const tok = matches[mi];
              if (tok[0] === '"') continue;
              const raw = (tok[0] === '|' && tok[tok.length - 1] === '|') ? tok.slice(1, -1) : tok;
              if (registerSym(raw)) hit = true;
            }
          }
        }
        if (f.sorts) {
          for (const sn in f.sorts) {
            if (registerSym(sn)) hit = true;
          }
        }
        if (f._indexOfZero) {
          if (collectFormulaSyms(f._indexOfZero.haystack)) hit = true;
          if (collectFormulaSyms(f._indexOfZero.needle)) hit = true;
        }
        if (f._lastIndexOfZero) {
          if (collectFormulaSyms(f._lastIndexOfZero.haystack)) hit = true;
          if (collectFormulaSyms(f._lastIndexOfZero.needle)) hit = true;
        }
        return hit;
      };
      const collectValSyms = (root) => {
        if (!root || root.kind === D.V.BOTTOM) return false;
        let hit = false;
        const seen = new Set();
        const st = [root];
        while (st.length > 0) {
          const v = st.pop();
          if (!v || v.kind === D.V.BOTTOM || seen.has(v)) continue;
          seen.add(v);
          if (v.formula && collectFormulaSyms(v.formula)) hit = true;
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
            for (let i = v.variants.length - 1; i >= 0; i--) {
              if (v.variants[i]) st.push(v.variants[i]);
            }
          } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
            for (let i = v.captures.length - 1; i >= 0; i--) {
              const cv = v.captures[i] && v.captures[i].value;
              if (cv) st.push(cv);
            }
          } else if (v.kind === D.V.OPAQUE) {
            if (v.rejectionValue) st.push(v.rejectionValue);
            if (v.resolutionValue) st.push(v.resolutionValue);
          }
        }
        return hit;
      };
      const paramCount = calleeFn.params ? calleeFn.params.length : 0;
      const paramVals = paramCount > 0 ? new Array(paramCount) : null;
      const paramHits = paramCount > 0 ? new Uint8Array(paramCount) : null;
      for (let i = 0; i < paramCount; i++) {
        if ((maskStr && maskStr[i] !== '1') || isArgDeadForRec(i)) continue;
        const pv = D.getReg(calleeInit, calleeFn.params[i]);
        paramVals[i] = pv;
        if (collectValSyms(pv)) paramHits[i] = 1;
      }
      let extraHits = null;
      const usesExtraArgs = !!(calleeFn && (calleeFn.usesArguments || calleeFn.hasDirectEval || calleeFn.restParamIndex != null));
      if (!maskStr && usesExtraArgs && effectiveArgs && effectiveArgs.length > paramCount) {
        const extraLen = effectiveArgs.length - paramCount;
        extraHits = new Uint8Array(extraLen);
        for (let i = 0; i < extraLen; i++) {
          if (collectValSyms(effectiveArgs[paramCount + i])) extraHits[i] = 1;
        }
      }
      let capVals = null;
      let capAnyHit = false;
      if (closureCaptures && closureCaptures.length > 0) {
        capVals = new Array(closureCaptures.length);
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const c = closureCaptures[ci];
          if (!c) continue;
          const cv = c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : null;
          capVals[ci] = cv;
          if (collectValSyms(cv)) capAnyHit = true;
        }
      }
      const thisHit = (!noThisSafe && thisValue) ? collectValSyms(thisValue) : false;
      if (symToIdx.size === 0) return null;
      const fpRenamed = (v) => D.valueFingerprint(renameValFormulas(v, canonSymMap, true), true);
      const parts = [];
      if (maskStr) {
        parts.push('pm=', maskStr, '|p=');
        for (let i = 0; i < paramCount; i++) {
          if (maskStr[i] !== '1') parts.push('*', ',');
          else parts.push(paramHits[i] ? fpRenamed(paramVals[i]) : recFpParts.paramFps[i], ',');
        }
      } else {
        if (paramCount > 0) {
          parts.push('p=');
          for (let i = 0; i < paramCount; i++) {
            parts.push(paramHits[i] ? fpRenamed(paramVals[i]) : recFpParts.paramFps[i], ',');
          }
        }
        if (extraHits) {
          let anyExtra = false;
          for (let i = 0; i < extraHits.length; i++) if (extraHits[i]) { anyExtra = true; break; }
          if (anyExtra) {
            parts.push('|ea=');
            for (let i = 0; i < extraHits.length; i++) {
              const ev = effectiveArgs[paramCount + i];
              parts.push(extraHits[i] ? fpRenamed(ev) : D.valueFingerprint(ev, true), ',');
            }
          } else if (recFpParts.extraArgsPart) {
            parts.push(recFpParts.extraArgsPart);
          }
        }
      }
      if (capVals) {
        if (capAnyHit) {
          parts.push('|c=');
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            if (!closureCaptures[ci]) continue;
            parts.push(fpRenamed(capVals[ci]), ',');
          }
        } else if (recFpParts.capsPart) {
          parts.push(recFpParts.capsPart);
        }
      }
      if (!noThisSafe && thisValue) {
        parts.push(thisHit ? ('|t=' + fpRenamed(thisValue)) : recFpParts.thisPart);
      }
      if (extraArgsTag) parts.push(extraArgsTag);
      const alphaCacheArgsFp = parts.join('');
      const alphaPureFp = allowPure ? alphaCacheArgsFp : null;
      const aFpBase = 'afp=' + calleeFn.id + '|a=' + alphaCacheArgsFp + '|p=' + pathKey + epKeyStr;
      const aFpAnyP = 'afp=' + calleeFn.id + '|a=' + alphaCacheArgsFp + '|p=*' + epKeyStr;
      const siteSfx = '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
      return {
        symToIdx,
        idxToSym,
        symSet: new Set(symToIdx.keys()),
        pureKey: alphaPureFp ? ('ab=' + calleeFn.id + '|a=' + alphaPureFp + '|p=' + pathKey + epKeyStr) : null,
        pureAnyPKey: alphaPureFp ? ('ab=' + calleeFn.id + '|a=' + alphaPureFp + '|p=*' + epKeyStr) : null,
        fpBaseKey: aFpBase,
        fpSiteKey: aFpBase + siteSfx,
        fpAnyPBaseKey: aFpAnyP,
        fpAnyPSiteKey: aFpAnyP + siteSfx,
      };
    };
    let alphaCanon = undefined;
    const getAlphaCanon = () => {
      if (alphaCanon !== undefined) return alphaCanon;
      alphaCanon = buildAlphaCanonFor(
        null,
        !!(heapIndependentInputs && !extraArgsTag),
        epochKey
      );
      return alphaCanon;
    };

    let flowInputKeyCache = null;
    const getFlowInputKey = () => {
      if (flowInputKeyCache !== null) return flowInputKeyCache;
      const parts = [
        ctx._currentHandlerContext || '',
        (ctx._stateAssumptionIds && ctx._stateAssumptionIds.length > 0) ? ctx._stateAssumptionIds.join(',') : '',
        thisValue ? valueFlowMetaSig(thisValue) : '',
      ];
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          const s = valueFlowMetaSig(effectiveArgs[ai]);
          if (s) parts.push('a' + ai + '=' + s);
        }
      }
      if (closureCaptures) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cv = closureCaptures[ci] && closureCaptures[ci].value;
          const s = cv ? valueFlowMetaSig(cv) : '';
          if (s) parts.push('c' + ci + '=' + s);
        }
      }
      flowInputKeyCache = parts.join('\x1f');
      return flowInputKeyCache;
    };
    const exactFlowOk = (e) => {
      if (!e || !e.exactFlowOnly) return true;
      if (e.exactFlowRollbackEpoch !== (ctx._recRollbackEpoch || 0)) return false;
      if (e.exactFlowTaintArr !== ctx.taintFlows) return false;
      if (e.exactFlowTaintEnabled !== (ctx.taintEnabled !== false)) return false;
      return e.exactFlowInputKey === getFlowInputKey();
    };
    let calleeResult = null;
    let cacheHit = false;
    let hitKind = null;
    let isFpHit = false;
    let isStructHit = false;
    let isAlphaHit = false;
    let hitAlphaCanon = null;
    let missReason = null;
    let missDetail = null;
    const trackMiss = !!(ctx && ctx.profiler);
    const needHeapDetail = trackMiss && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'heapCellDiff');
    const needPassDetail = trackMiss && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'passMetaDiff');
    const needDynDetail = trackMiss && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'dynIdxBypass');
    const needGuardDetail = trackMiss && profilerNeedsMissDetail(ctx.profiler, calleeFn, 'guard');
    ({
      cacheHit, calleeResult, hitAlphaCanon, hitKind,
      isAlphaHit, isFpHit, isStructHit, missDetail, missReason,
    } = lookupCallSummary({
      callerShadowsLiveSlot, isObjIdDeadGarbage, activeForInKey, baseCacheKey, buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, cacheAllowed, cacheArgsFp, cacheHit, calleeFn, calleeResult, callerFinalSlots, callerLiveBindings, canParamMask, ctx, dynIdxBypassCache, dynIdxBypassDetail, entryDynCellChecks, epochKey, exactFlowOk, extraArgsTag, fpAnyPBaseKey, fpAnyPSiteKey, fpBaseKey, fpSiteKey, getAlphaCanon, getCallerCapturedKeys, getStructCanon, hitAlphaCanon, hitKind, instr, isAlphaHit, isFpHit, isStructHit, loc, matchSlotReadSnap, missDetail, missReason, needDynDetail, needGuardDetail, needHeapDetail, needPassDetail, parentBranchTestSyms, parentCalledFns, parentReadLog, parentRootHeapUsedFns, parentSlotReadLog, pathKey, pathProjOk, preEp, pureAnyPathKey, pureCacheKey, rawPreCallHeap, renameFieldPatchFormulas, renamePatchFormulas, renameValFormulas, siteCacheKey, state, structCanon, trackMiss
    }));

    if ((!calleeFn.params || calleeFn.params.length === 0) &&
        (!effectiveArgs || effectiveArgs.length === 0)) {
      if (!ctx._syncInvokedZeroArgFns) ctx._syncInvokedZeroArgFns = new Set();
      ctx._syncInvokedZeroArgFns.add(calleeFn.id);
    }
    // Functions the analysed code itself calls (see entry points: a
    // function published on the global object is an entry point only
    // while nothing analysed calls it).
    if (!ctx._invokedFns) ctx._invokedFns = new Set();
    ctx._invokedFns.add(calleeFn.id);
    calleeInit = D.pushCallStack(calleeInit, recursionFrame);

    const calleeEnvCellId = currentEnvCellId(calleeInit, calleeFn.id);
    const nextEnvCells = Object.assign(Object.create(null), ctx._envCells || null);
    if (closureCaptures && closureCaptures.length > 0) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || !cap.slotKey) continue;
        const colonIdx = cap.slotKey.indexOf(':');
        if (colonIdx <= 0) continue;
        const fnKey = cap.slotKey.slice(0, colonIdx);
        if (cap.envCellId) {
          nextEnvCells[fnKey] = cap.envCellId;
        } else if (cap.envCellIds && cap.envCellIds.size > 0) {
          // Prefer a deterministic representative when a joined closure spans multiple env cells.
          let firstId = null;
          for (const eid of cap.envCellIds) {
            if (firstId === null || eid < firstId) firstId = eid;
          }
          if (firstId) nextEnvCells[fnKey] = firstId;
        }
      }
    }
    nextEnvCells[calleeFn.id] = calleeEnvCellId;
    const genYieldBag = calleeFn.isGenerator ? { items: [], exact: true } : null;
    let hasDiscriminatedExitSplits = !!(cacheHit && calleeResult &&
      Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.length >= 2);
    let callerWantsExitSplits = hasDiscriminatedExitSplits;
    let splitDiscPropPairs = null;
    let splitChangedParamIndices = null;
    let hasParamCallabilitySplit = false;
    let calleeDeadGcObjIds = null;
    let calleeStackAllocObjIds = null;
    let calleeShrunkArrLength = false;
    if (!cacheHit) {
      const mergedLiveSlots = buildMergedLiveSlots(ctx, state, instr, slotFilterKeys);
      const calleeSlotReadLog = (cacheAllowed || parentSlotReadLog) ? new Set() : null;
      // An arrow function has no `this` of its own: one that reads
      // `this` directly (rather than through its host's lexical
      // register) sits at the top level, where `this` is the global.
      const calleeReadLog = (cacheAllowed || parentReadLog !== undefined) ? D.createReadLog() : null;
      if (calleeReadLog) {
        calleeInit = D.withHeap(calleeInit, D.overlayWithReadLog(rawPreCallHeap, calleeReadLog));
      }
      const calleeCalledFns = new Set();
      const calleeRootHeapUsedFns = new Set();
      const framePatch = {
        _activeForInKey: null,
        _currentThisValue: calleeFn.isArrow ? null : (thisValue || null),
        _currentNewTarget: callNewTarget,
        _liveSlots: mergedLiveSlots,
        _slotReadLog: calleeSlotReadLog,
        _branchTestSyms: new Set(),
        _calleeCalledFns: calleeCalledFns,
        _ancRootHeapUsedFns: calleeRootHeapUsedFns,
        _envCells: nextEnvCells,
        _currentEffectiveArgs: effectiveArgs,
        _frameArgsIds: null,
        _currentRestEntry: restEntryObjId ? { objId: restEntryObjId, cell: restEntryCell } : null,
        _sameValRegPairs: calleeSameValPairs,
        _deadGcObjIds: null,
        _stackAllocObjIds: null,
        _frameShrunkArrLength: false,
        _lenReadShrinkEpoch: null,
      };
      const calleeBranchSyms = framePatch._branchTestSyms;
      if (calleeFn.isGenerator) framePatch._currentGeneratorYields = genYieldBag;
      const ownRecFixpoint = recursionFrame.recFixpoint;
      const ancestorRecFrame = existingRecRoot;
      let ancCutoffSnap = snapshotAncestorRecCutoffs(state.callStack);
      const recPassSnap = ownRecFixpoint ? snapshotCtxForRecPass(ctx) : null;
      const snapshotCtxSideEffects = () => {
        let pwLens = null;
        if (ctx._protoWrites && ctx._protoWrites.size > 0) {
          pwLens = new Map();
          for (const [k, arr] of ctx._protoWrites) pwLens.set(k, arr ? arr.length : 0);
        }
        return {
          bpTouched: !!ctx._builtinProtoTouched,
          opaqueMeta: !!ctx._opaqueMetaMutated,
          opaqueNonEnum: !!ctx._opaqueNonEnumMutated,
          opaqueToStringTag: !!ctx._opaqueToStringTagMutated,
          opaqueArrayNonIdx: !!ctx._opaqueArrayNonIdxMutated,
          opaqueArraySparse: !!ctx._opaqueArraySparseMutated,
          opaqueJsonProp: !!ctx._opaqueJsonPropMutated,
          opaqueJsonTree: !!ctx._opaqueJsonTreeMutated,
          opaqueJsonOrProto: !!ctx._opaqueJsonOrProtoMutated,
          jsonEscIds: ctx._jsonEscapedObjIds && ctx._jsonEscapedObjIds.size > 0 ? new Set(ctx._jsonEscapedObjIds) : null,
          jsonProtoEscIds: ctx._jsonOrProtoEscapedObjIds && ctx._jsonOrProtoEscapedObjIds.size > 0 ? new Set(ctx._jsonOrProtoEscapedObjIds) : null,
          pwLens,
        };
      };
      let sideEffBefore = snapshotCtxSideEffects();
      let flowsBefore = ctx._flowEmitCount || 0;
      let flowsChangedBefore = ctx._flowChangedCount || 0;
      let taintEscapesBefore = ctx.taintEscapes ? ctx.taintEscapes.length : 0;
      let innerHtmlBefore = ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0;
      let cbsBefore = ctx._registeredCallbacks ? ctx._registeredCallbacks.length : 0;
      let pathObsBefore = ctx._pathObsSeq || 0;
      let pathPrunedBefore = ctx._pathPrunedSeq || 0;
      let sinkObsBefore = ctx._sinkObsSeq || 0;
      let calleeFreshArgsIds = null;
      let calleeHitEntryDynIdx = false;
      const runCalleeWalk = async (isSpecPass1) => {
        const savedCallFrame = pushFrameEnv(ctx, framePatch);
        const savedEntryDynKeys = ctx._entryDynIdxKeys;
        const savedEntryDynHit = ctx._entryDynIdxHit;
        ctx._entryDynIdxKeys = entryDynKeys;
        ctx._entryDynIdxHit = false;
        calleeHitEntryDynIdx = false;
        if (isSpecPass1) ctx._inRecPass1 = (ctx._inRecPass1 || 0) + 1;
        let pushedSregKeys = null;
        let mintedVid = false;
        let savedValIdBaseHeap = ctx._valIdBaseHeap;
        if (!ctx._callerRegsStack) ctx._callerRegsStack = [];
        ctx._callerRegsStack.push({ regs: state.regs, thisVal: thisValue, args: effectiveArgs });
        try {
          const analyse = getAnalyseFunction(ctx);
          let mintParamIndices = null;
          if (!calleeFn.usesArguments && !calleeFn.hasDirectEval &&
              !calleeFn.isGenerator && !calleeFn.isAsync &&
              Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
            for (let pi = 0; pi < calleeFn.params.length; pi++) {
              if (pi === calleeFn.restParamIndex || isArgDeadForRec(pi)) continue;
              const pReg = calleeFn.params[pi];
              if (pReg == null) continue;
              if (shouldMintParamValId(D.getReg(calleeInit, pReg))) {
                if (!mintParamIndices) mintParamIndices = [];
                mintParamIndices.push(pi);
              }
            }
          }
          const needPreAct = !!(((entryKeyOwnerRel || entryParamSregBindings) && Array.isArray(calleeFn.params)) || mintParamIndices);
          let res;
          let mintedVidPrefix = null;
          let walkBaseHeap = null;
          if (needPreAct) {
            const preActId = ++ctx._fnActSeq;
            if (entryParamSregBindings && entryParamSregBindings.length > 0) {
              if (!ctx._fnParamSregMap) ctx._fnParamSregMap = new Map();
              pushedSregKeys = [];
              const sPrefix = 'sreg:' + calleeFn.id + '#' + preActId + ':';
              for (let bi = 0; bi < entryParamSregBindings.length; bi++) {
                const [pReg, callerSTok] = entryParamSregBindings[bi];
                const k = sPrefix + pReg;
                ctx._fnParamSregMap.set(k, callerSTok);
                pushedSregKeys.push(k);
              }
            }
            let walkInit = calleeInit;
            if (entryKeyOwnerRel) {
              const entryTokMap = new Map();
              for (const [cTok, pis] of entryKeyOwnerRel.tokToParamIndices) {
                const reps = [cTok];
                for (let k = 0; k < pis.length; k++) {
                  const pReg = calleeFn.params[pis[k]];
                  if (pReg != null) reps.push('reg:' + calleeFn.id + '#' + preActId + ':' + pReg);
                }
                entryTokMap.set(cTok, reps);
              }
              if (entryKeyOwnerRel.inBTokToParamIndices) {
                for (const [ibTok, pis] of entryKeyOwnerRel.inBTokToParamIndices) {
                  const reps = [ibTok];
                  for (let k = 0; k < pis.length; k++) {
                    const pReg = calleeFn.params[pis[k]];
                    if (pReg != null) reps.push('sreg:' + calleeFn.id + '#' + preActId + ':' + pReg);
                  }
                  entryTokMap.set(ibTok, reps);
                }
              }
              const entrySeOpt = { keepEpoch: (ctx && ctx._arrShrinkEpoch) || 0 };
              for (let i = 0; i < entryKeyOwnerRel.argIndices.length; i++) {
                const ai = entryKeyOwnerRel.argIndices[i];
                const pReg = calleeFn.params[ai];
                if (pReg == null) continue;
                const curV = D.getReg(walkInit, pReg);
                const nextV = remapValKeyOwners(curV, entryTokMap, null, null, entrySeOpt);
                if (nextV !== curV) walkInit = D.refineReg(walkInit, pReg, nextV);
              }
            }
            if (mintParamIndices && mintParamIndices.length > 0) {
              mintedVidPrefix = 'vid:' + preActId + ':';
              for (let mi = 0; mi < mintParamIndices.length; mi++) {
                const pi = mintParamIndices[mi];
                const pReg = calleeFn.params[pi];
                const curV = D.getReg(walkInit, pReg);
                const nextV = attachParamValId(curV, mintedVidPrefix + pi);
                if (nextV !== curV) walkInit = D.refineReg(walkInit, pReg, nextV);
              }
              walkBaseHeap = D.overlayWithoutReadLog(walkInit.heap);
              if (ctx._liveValIdCount === 0) ctx._valIdBaseHeap = walkBaseHeap;
              ctx._liveValIdCount++;
              mintedVid = true;
            }
            res = await analyse(ctx.module, calleeFn, walkInit, ctx, { actId: preActId });
          } else {
            res = await analyse(ctx.module, calleeFn, calleeInit, ctx);
          }
          if (mintedVidPrefix && res) {
            const stripHeap = (h) => {
              if (!h) return h;
              const rl = h._readLog;
              const raw = D.overlayWithoutReadLog(h);
              if (!raw || raw === walkBaseHeap) return h;
              const dk = D.overlaysDelta(walkBaseHeap, raw).keys;
              if (!dk || dk.size === 0) return h;
              const nextRaw = remapValIdInHeapKeys(raw, dk, null, mintedVidPrefix);
              if (nextRaw === raw) return h;
              return rl !== undefined ? D.overlayWithReadLog(nextRaw, rl) : nextRaw;
            };
            const stripDynIdx = (di) => {
              if (!di) return di;
              let out = null;
              for (const dk in di) {
                const e = di[dk];
                if (!e || !e.val) continue;
                const nv = remapValIdInVal(e.val, null, mintedVidPrefix);
                if (nv !== e.val) {
                  if (!out) out = Object.assign(Object.create(null), di);
                  out[dk] = Object.freeze(Object.assign({}, e, { val: nv }));
                }
              }
              return out ? Object.freeze(out) : di;
            };
            const stripExitState = (st) => {
              if (!st) return st;
              let cur = st;
              const origDynIdx = cur.dynIdx;
              if (cur.heap) {
                const nH = stripHeap(cur.heap);
                if (nH !== cur.heap) cur = D.withHeap(cur, nH);
              }
              if (calleeFn.params && calleeFn.params.length > 0) {
                for (let pi = 0; pi < calleeFn.params.length; pi++) {
                  const pr = calleeFn.params[pi];
                  const pv = D.getReg(cur, pr);
                  if (!pv) continue;
                  const npv = remapValIdInVal(pv, null, mintedVidPrefix);
                  if (npv !== pv) cur = D.setReg(cur, pr, npv);
                }
              }
              if (calleeFn._finalSlotRegs) {
                for (const sk in calleeFn._finalSlotRegs) {
                  const sr = calleeFn._finalSlotRegs[sk];
                  const sv = D.getReg(cur, sr);
                  if (!sv) continue;
                  const nsv = remapValIdInVal(sv, null, mintedVidPrefix);
                  if (nsv !== sv) cur = D.setReg(cur, sr, nsv);
                }
              }
              if (origDynIdx) {
                const ndi = stripDynIdx(origDynIdx);
                if (ndi !== cur.dynIdx) cur = Object.freeze(Object.assign({}, cur, { dynIdx: ndi }));
              }
              return cur;
            };
            let patched = null;
            const nRet = remapValIdInVal(res.returnValue, null, mintedVidPrefix);
            if (nRet !== res.returnValue) patched = Object.assign({}, res, { returnValue: nRet });
            if (res.thrownValue) {
              const nThr = remapValIdInVal(res.thrownValue, null, mintedVidPrefix);
              if (nThr !== res.thrownValue) {
                patched = patched || Object.assign({}, res);
                patched.thrownValue = nThr;
              }
            }
            if (res.exitState) {
              const nES = stripExitState(res.exitState);
              if (nES !== res.exitState) {
                patched = patched || Object.assign({}, res);
                patched.exitState = nES;
              }
            }
            if (res.thrownState && res.thrownState.heap) {
              const nTH = stripHeap(res.thrownState.heap);
              if (nTH !== res.thrownState.heap) {
                patched = patched || Object.assign({}, res);
                patched.thrownState = D.withHeap(res.thrownState, nTH);
              }
            }
            if (Array.isArray(res.exitVariants) && res.exitVariants.length > 0) {
              let nEvs = null;
              for (let vi = 0; vi < res.exitVariants.length; vi++) {
                const ev = res.exitVariants[vi];
                if (!ev) continue;
                const nEv = stripExitState(ev);
                if (nEv !== ev) {
                  if (!nEvs) nEvs = res.exitVariants.slice();
                  nEvs[vi] = nEv;
                }
              }
              if (nEvs) {
                patched = patched || Object.assign({}, res);
                patched.exitVariants = nEvs;
              }
            }
            if (Array.isArray(res.exitVariantReturns) && res.exitVariantReturns.length > 0) {
              let nEvR = null;
              for (let vi = 0; vi < res.exitVariantReturns.length; vi++) {
                const rv = res.exitVariantReturns[vi];
                const nrv = remapValIdInVal(rv, null, mintedVidPrefix);
                if (nrv !== rv) {
                  if (!nEvR) nEvR = res.exitVariantReturns.slice();
                  nEvR[vi] = nrv;
                }
              }
              if (nEvR) {
                patched = patched || Object.assign({}, res);
                patched.exitVariantReturns = nEvR;
              }
            }
            if (patched) res = patched;
          }
          return res;
        } finally {
          if (mintedVid) {
            ctx._liveValIdCount = Math.max(0, (ctx._liveValIdCount || 1) - 1);
            if (ctx._liveValIdCount === 0) ctx._valIdBaseHeap = null;
            else ctx._valIdBaseHeap = savedValIdBaseHeap;
          }
          ctx._callerRegsStack.pop();
          if (pushedSregKeys && ctx._fnParamSregMap) {
            for (let bi = 0; bi < pushedSregKeys.length; bi++) {
              ctx._fnParamSregMap.delete(pushedSregKeys[bi]);
            }
          }
          const usedDeadGc = ctx._deadGcObjIds;
          calleeDeadGcObjIds = (usedDeadGc && usedDeadGc.size > 0) ? Array.from(usedDeadGc) : null;
          const usedStackAlloc = ctx._stackAllocObjIds;
          calleeStackAllocObjIds = (usedStackAlloc && usedStackAlloc.size > 0) ? Array.from(usedStackAlloc) : null;
          if (ctx._frameShrunkArrLength) calleeShrunkArrLength = true;
          calleeHitEntryDynIdx = !!ctx._entryDynIdxHit;
          ctx._entryDynIdxKeys = savedEntryDynKeys;
          ctx._entryDynIdxHit = savedEntryDynHit || (calleeHitEntryDynIdx && !!savedEntryDynKeys);
          calleeFreshArgsIds = ctx._frameArgsIds ? ctx._frameArgsIds.slice() : null;
          if (isSpecPass1) ctx._inRecPass1 = Math.max(0, (ctx._inRecPass1 || 1) - 1);
          popFrameEnv(ctx, savedCallFrame);
          if (calleeShrunkArrLength) ctx._frameShrunkArrLength = true;
          if (calleeDeadGcObjIds && calleeDeadGcObjIds.length > 0) {
            if (!ctx._deadGcObjIds) ctx._deadGcObjIds = new Set();
            for (let di = 0; di < calleeDeadGcObjIds.length; di++) {
              ctx._deadGcObjIds.add(calleeDeadGcObjIds[di]);
            }
          }
          if (calleeStackAllocObjIds && calleeStackAllocObjIds.length > 0) {
            if (!ctx._stackAllocObjIds) ctx._stackAllocObjIds = new Set();
            for (let si = 0; si < calleeStackAllocObjIds.length; si++) {
              ctx._stackAllocObjIds.add(calleeStackAllocObjIds[si]);
            }
          }
        }
      };
      const hasAncestorInPass1Cutoff = () => {
        if (!Array.isArray(state.callStack)) return false;
        for (let ci = 0; ci < state.callStack.length; ci++) {
          const fr = state.callStack[ci];
          if (fr && fr.recFixpoint && !fr.recFixpoint.delegatedTo &&
              fr.recFixpoint.pass === 1 && fr.recFixpoint.cutoffHit &&
              (fr.recFixpoint.cutoffUsedRet || fr.recFixpoint.cutoffUsedArgObj)) {
            return true;
          }
        }
        return false;
      };
      calleeResult = await runCalleeWalk(!!ownRecFixpoint);
      let deferredOwnRecFixpoint = false;
      if (ownRecFixpoint && ownRecFixpoint.delegatedTo) {
        const targetHead = resolveEffectiveHeadRf(ownRecFixpoint);
        if (targetHead && calleeResult) {
          const mKey = ownRecFixpoint.delegatedMemberKey || recMemberKey;
          const delExitHeap = calleeResult.exitState
            ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
            : null;
          const mObs = getOrCreateSccObs(targetHead, mKey);
          recordRecPassObservation(
            mObs, rawPreCallHeap, delExitHeap,
            thisValue, effectiveArgs, calleeResult.returnValue,
            !!calleeResult.alwaysThrows, ctx.typeDB
          );
          if (ownRecFixpoint.obs) mergeRecPassObs(mObs, ownRecFixpoint.obs, ctx.typeDB);
          targetHead.obsCount = (targetHead.obsCount || 0) + 1;
        }
      } else if (ownRecFixpoint && ownRecFixpoint.cutoffHit &&
          (ownRecFixpoint.cutoffUsedRet || ownRecFixpoint.cutoffUsedArgObj)) {
        if (hasAncestorInPass1Cutoff()) {
          deferredOwnRecFixpoint = true;
        } else {
        const p1ExitHeap = (calleeResult && calleeResult.exitState)
          ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
          : null;
        recordRecPassObservation(
          ownRecFixpoint.obs, rawPreCallHeap, p1ExitHeap,
          thisValue, effectiveArgs,
          calleeResult ? calleeResult.returnValue : null,
          !!(calleeResult && calleeResult.alwaysThrows), ctx.typeDB
        );
        let p1Unsafe = !!ownRecFixpoint.obs.unsafeMeta;
        if (!p1Unsafe && ownRecFixpoint.sccObs && ownRecFixpoint.sccObs.size > 0) {
          for (const [, mObs] of ownRecFixpoint.sccObs) {
            if (mObs && mObs.unsafeMeta) { p1Unsafe = true; break; }
          }
        }
        if (p1Unsafe) {
          if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, 1, false, 'unsafeMeta');
          ownRecFixpoint.pass = 6;
        } else {
          ownRecFixpoint.summary = ownRecFixpoint.obs;
          if (ownRecFixpoint.sccMembers && ownRecFixpoint.sccMembers.size > 0) {
            const nextSccSums = new Map();
            if (ownRecFixpoint.sccObs) {
              for (const [mk, mObs] of ownRecFixpoint.sccObs) nextSccSums.set(mk, mObs);
            }
            ownRecFixpoint.sccSummaries = nextSccSums;
          }
          ownRecFixpoint.pass = 2;
        }
        while (ownRecFixpoint.pass <= 6) {
          if (checkBudget(ctx.budget, calleeFn, null, false)) {
            if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, ownRecFixpoint.pass, false, 'budget');
            break;
          }
          if (hasAncestorInPass1Cutoff()) { deferredOwnRecFixpoint = true; break; }
          rollbackCtxForRecPass(ctx, recPassSnap);
          ownRecFixpoint.obs = createRecPassObs();
          ownRecFixpoint.sccObs = ownRecFixpoint.sccMembers ? new Map() : null;
          ownRecFixpoint.sccMemberAddedThisPass = false;
          ownRecFixpoint.obsCount = 0;
          ownRecFixpoint.unseenArgKindHit = false;
          ownRecFixpoint.passCache = new Map();
          ancCutoffSnap = snapshotAncestorRecCutoffs(state.callStack);
          if (calleeReadLog) {
            calleeReadLog.clear();
            if (calleeReadLog._full) calleeReadLog._full.clear();
            if (calleeReadLog._fields) calleeReadLog._fields.clear();
            delete calleeReadLog._fullScan;
          }
          if (calleeSlotReadLog) calleeSlotReadLog.clear();
          calleeBranchSyms.clear();
          calleeCalledFns.clear();
          calleeRootHeapUsedFns.clear();
          sideEffBefore = snapshotCtxSideEffects();
          flowsBefore = ctx._flowEmitCount || 0;
          flowsChangedBefore = ctx._flowChangedCount || 0;
          taintEscapesBefore = ctx.taintEscapes ? ctx.taintEscapes.length : 0;
          innerHtmlBefore = ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0;
          cbsBefore = ctx._registeredCallbacks ? ctx._registeredCallbacks.length : 0;
          pathObsBefore = ctx._pathObsSeq || 0;
          pathPrunedBefore = ctx._pathPrunedSeq || 0;
          sinkObsBefore = ctx._sinkObsSeq || 0;
          calleeResult = await runCalleeWalk(false);
          if (ownRecFixpoint.pass >= 6) {
            if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, 6, false, 'pass6TopFallback');
            break;
          }
          const curExitHeap = (calleeResult && calleeResult.exitState)
            ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
            : null;
          recordRecPassObservation(
            ownRecFixpoint.obs, rawPreCallHeap, curExitHeap,
            thisValue, effectiveArgs,
            calleeResult ? calleeResult.returnValue : null,
            !!(calleeResult && calleeResult.alwaysThrows), ctx.typeDB
          );
          const subDiag = ctx.profiler ? { reason: null } : null;
          let jointConverged = !ownRecFixpoint.unseenArgKindHit &&
            !ownRecFixpoint.sccMemberAddedThisPass &&
            recSummarySubsumes(ownRecFixpoint.obs, ownRecFixpoint.summary, ctx.typeDB, subDiag);
          if (jointConverged && ownRecFixpoint.sccObs && ownRecFixpoint.sccObs.size > 0) {
            for (const [mk, mObs] of ownRecFixpoint.sccObs) {
              const prevS = ownRecFixpoint.sccSummaries ? ownRecFixpoint.sccSummaries.get(mk) : null;
              const mDiag = subDiag ? { reason: null } : null;
              if (!prevS || !recSummarySubsumes(mObs, prevS, ctx.typeDB, mDiag)) {
                if (subDiag) subDiag.reason = 'scc:' + mk + ':' + (mDiag && mDiag.reason ? mDiag.reason : 'noSummary');
                jointConverged = false;
                break;
              }
            }
          }
          if (jointConverged) {
            if (ctx.profiler) profilerRecordRecFixpoint(ctx.profiler, calleeFn, ownRecFixpoint.pass, true, 'ok');
            break;
          }
          if (ctx.profiler) {
            const failR = ownRecFixpoint.unseenArgKindHit ? 'unseenArgKind'
              : (ownRecFixpoint.sccMemberAddedThisPass ? 'sccMemberAdded' : (subDiag && subDiag.reason));
            profilerRecordRecFixpoint(ctx.profiler, calleeFn, ownRecFixpoint.pass, false, failR);
          }
          if (ownRecFixpoint.pass < 5) {
            ownRecFixpoint.summary = widenRecSummary(ownRecFixpoint.summary, ownRecFixpoint.obs, ctx.typeDB);
            let anyUnsafe = !!ownRecFixpoint.summary.unsafeMeta;
            if (ownRecFixpoint.sccMembers && ownRecFixpoint.sccMembers.size > 0) {
              const nextSccSums = new Map();
              if (ownRecFixpoint.sccSummaries) {
                for (const [mk, ps] of ownRecFixpoint.sccSummaries) nextSccSums.set(mk, ps);
              }
              if (ownRecFixpoint.sccObs) {
                for (const [mk, mObs] of ownRecFixpoint.sccObs) {
                  const prevS = nextSccSums.get(mk);
                  const widened = prevS ? widenRecSummary(prevS, mObs, ctx.typeDB) : mObs;
                  if (widened && widened.unsafeMeta) anyUnsafe = true;
                  nextSccSums.set(mk, widened);
                }
              }
              ownRecFixpoint.sccSummaries = nextSccSums;
            }
            ownRecFixpoint.pass = anyUnsafe ? 6 : (ownRecFixpoint.pass + 1);
          } else {
            ownRecFixpoint.pass = 6;
          }
        }
        }
      }
      let ancestorCutoffsClean = true;
      let passCacheStoreRf = null;
      let passCacheHitList = null;
      if (ancCutoffSnap) {
        for (let ai = 0; ai < ancCutoffSnap.length; ai++) {
          const sn = ancCutoffSnap[ai];
          const cutoffInc = sn.rf.cutoffCount !== sn.count;
          const obsInc = (sn.rf.obsCount || 0) !== sn.obsCount;
          if (cutoffInc || obsInc) {
            ancestorCutoffsClean = false;
            if (!passCacheHitList) passCacheHitList = [];
            let sccObsSnap = null;
            if (obsInc && sn.rf.sccObs && sn.rf.sccObs.size > 0) {
              sccObsSnap = new Map();
              for (const [mk, mObs] of sn.rf.sccObs) sccObsSnap.set(mk, cloneRecPassObs(mObs));
            }
            passCacheHitList.push({
              rf: sn.rf,
              funcId: sn.funcId,
              argFnKey: sn.argFnKey,
              pass: sn.rf.pass,
              summary: sn.rf.summary,
              sccSummaries: sn.rf.sccSummaries || null,
              sccMemberCount: sn.rf.sccMembers ? sn.rf.sccMembers.size : 0,
              cutoffInc,
              obsInc,
              obsSnap: obsInc ? cloneRecPassObs(sn.rf.obs) : null,
              sccObsSnap,
              flags: cutoffInc ? {
                hit: sn.rf.cutoffHit,
                usedRet: sn.rf.cutoffUsedRet,
                usedArgObj: sn.rf.cutoffUsedArgObj,
                unseenKind: sn.rf.unseenArgKindHit,
                sccMemberAdded: !!sn.rf.sccMemberAddedThisPass,
              } : null,
            });
            // Store on the OUTERMOST affected ancestor recFixpoint so transient
            // inner frames (e.g. loop-iteration callbacks) don't drop reusable
            // summaries on return; obsInc entries replay `obsSnap` onto live rfs.
            if (!passCacheStoreRf) passCacheStoreRf = sn.rf;
          }
        }
      }
      if (deferredOwnRecFixpoint && ancestorCutoffsClean) {
        ancestorCutoffsClean = false;
        if (Array.isArray(state.callStack)) {
          for (let ci = 0; ci < state.callStack.length; ci++) {
            const fr = state.callStack[ci];
            if (fr && fr.recFixpoint && !fr.recFixpoint.delegatedTo &&
                fr.recFixpoint.pass === 1 && fr.recFixpoint.cutoffHit &&
                (fr.recFixpoint.cutoffUsedRet || fr.recFixpoint.cutoffUsedArgObj)) {
              passCacheStoreRf = fr.recFixpoint;
              passCacheHitList = [{
                rf: fr.recFixpoint,
                funcId: fr.funcId,
                argFnKey: fr.argFnKey || '',
                pass: fr.recFixpoint.pass,
                summary: fr.recFixpoint.summary,
                sccSummaries: fr.recFixpoint.sccSummaries || null,
                sccMemberCount: fr.recFixpoint.sccMembers ? fr.recFixpoint.sccMembers.size : 0,
                cutoffInc: false,
                obsInc: false,
                flags: null,
              }];
              break;
            }
          }
        }
      }
      if (parentCalledFns && calleeCalledFns.size > 0) {
        for (const fid of calleeCalledFns) parentCalledFns.add(fid);
      }
      if (parentRootHeapUsedFns && calleeRootHeapUsedFns.size > 0) {
        for (const fid of calleeRootHeapUsedFns) parentRootHeapUsedFns.add(fid);
      }
      if (parentBranchTestSyms && calleeBranchSyms.size > 0) {
        for (const sn of calleeBranchSyms) parentBranchTestSyms.add(sn);
      }
      const flowsAfter = ctx._flowEmitCount || 0;
      const flowsChangedAfter = ctx._flowChangedCount || 0;
      const taintEscapesAfter = ctx.taintEscapes ? ctx.taintEscapes.length : 0;
      const innerHtmlAfter = ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0;
      const cbsAfter = ctx._registeredCallbacks ? ctx._registeredCallbacks.length : 0;
      let rawExitHeap = (calleeResult && calleeResult.exitState)
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      let rawThrownHeap = (calleeResult && calleeResult.thrownHeap)
        ? D.overlayWithoutReadLog(calleeResult.thrownHeap)
        : null;
      if (calleeResult && calleeResult._actId != null && !calleeResult.alwaysThrows &&
          !calleeFn.isAsync && !calleeFn.isGenerator) {
        const calleeActPrefix = 'reg:' + calleeFn.id + '#' + calleeResult._actId + ':';
        const calleeToCanon = new Map();
        if (Array.isArray(calleeFn.params)) {
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            if (pi === calleeFn.restParamIndex) continue;
            const pr = calleeFn.params[pi];
            if (pr != null) {
              calleeToCanon.set(calleeActPrefix + pr, 'p:' + pi);
              calleeToCanon.set('s' + calleeActPrefix + pr, 'sp:' + pi);
            }
          }
        }
        const canonHit = { mapped: false };
        const storeSeOpt = { fromEpoch: (ctx && ctx._arrShrinkEpoch) || 0, toTag: 'EXIT' };
        const nextRet = remapValKeyOwners(calleeResult.returnValue, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
        let nextRawExitHeap = rawExitHeap;
        if (rawExitHeap && rawExitHeap !== rawPreCallHeap) {
          const dKeys = D.overlaysDelta(rawPreCallHeap, rawExitHeap).keys;
          if (dKeys && dKeys.size > 0) {
            nextRawExitHeap = remapHeapDeltaKeyOwners(rawExitHeap, dKeys, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
          }
        }
        let nextEvs = null;
        if (Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length > 0) {
          for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
            const ev = calleeResult.exitVariants[vi];
            if (!ev || !ev.heap) continue;
            const rawVh = D.overlayWithoutReadLog(ev.heap);
            if (!rawVh || rawVh === rawPreCallHeap) continue;
            const dKeys = D.overlaysDelta(rawPreCallHeap, rawVh).keys;
            if (!dKeys || dKeys.size === 0) continue;
            const nextVh = remapHeapDeltaKeyOwners(rawVh, dKeys, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
            if (nextVh !== rawVh) {
              if (!nextEvs) nextEvs = calleeResult.exitVariants.slice();
              nextEvs[vi] = D.withHeap(ev, nextVh);
            }
          }
        }
        let nextEvRets = null;
        if (Array.isArray(calleeResult.exitVariantReturns) && calleeResult.exitVariantReturns.length > 0) {
          for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
            const rv = calleeResult.exitVariantReturns[vi];
            const nrv = remapValKeyOwners(rv, calleeToCanon, calleeActPrefix, canonHit, storeSeOpt);
            if (nrv !== rv) {
              if (!nextEvRets) nextEvRets = calleeResult.exitVariantReturns.slice();
              nextEvRets[vi] = nrv;
            }
          }
        }
        if (nextRet !== calleeResult.returnValue || nextRawExitHeap !== rawExitHeap ||
            nextEvs || nextEvRets || canonHit.mapped) {
          rawExitHeap = nextRawExitHeap;
          const patchRes = {};
          if (nextRet !== calleeResult.returnValue) patchRes.returnValue = nextRet;
          if (calleeResult.exitState && nextRawExitHeap && nextRawExitHeap !== calleeResult.exitState.heap) {
            patchRes.exitState = D.withHeap(calleeResult.exitState, nextRawExitHeap);
          }
          if (nextEvs) patchRes.exitVariants = nextEvs;
          if (nextEvRets) patchRes.exitVariantReturns = nextEvRets;
          if (canonHit.mapped) patchRes.hasCanonKeyOwners = true;
          calleeResult = Object.assign({}, calleeResult, patchRes);
        }
      }
      let freshEnvSnapshot = null;
      if (calleeResult && calleeResult.exitState && calleeFn._finalSlotRegs) {
        const capturedKeys = getCapturedSlotKeySet(ctx);
        for (const sk in calleeFn._finalSlotRegs) {
          if (capturedKeys && !capturedKeys.has(sk)) continue;
          const v = D.getReg(calleeResult.exitState, calleeFn._finalSlotRegs[sk]);
          if (v && v.kind !== D.V.BOTTOM) {
            if (!freshEnvSnapshot) freshEnvSnapshot = Object.create(null);
            freshEnvSnapshot[sk] = v;
          }
        }
      }
      // Drop dead `freshEnvSnapshot` for non-escaping inner callbacks (e.g.
      // `arr.forEach(k => ...)` / `.map` / `.filter` / `.replace`): when no
      // closure capturing `calleeEnvCellId` escapes via return/thrown values,
      // mutated heap cells, exit variants, dynIdx, registered callbacks,
      // promises, or async/generator suspension, `calleeEnvCellId` is
      // unreachable on return — freeing local temporaries and unlocking split
      // and site-free summary caching.
      // Only dynIdx entries that `rebindDynIdx` / `cachedExitDynIdx` can carry
      // across the callee exit boundary (c:, p:, callee `this` rp:, or callee
      // param regs, excluding intraprocedural opaque-JSON entries) can keep
      // callee-local closures or fresh heap cells observable to the caller.
      const calleeExitThisPrefix = calleeThisDynKey != null ? ('rp:' + calleeThisDynKey + ':') : null;
      let calleeExitParamDynKeys = null;
      if (Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
        calleeExitParamDynKeys = new Set();
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (calleeFn.params[pi] != null) calleeExitParamDynKeys.add('r:' + calleeFn.params[pi]);
        }
      }
      const isExportableExitDynPart = (part) => (
        part.startsWith('c:') || part.startsWith('p:') ||
        (calleeExitThisPrefix !== null && part.startsWith(calleeExitThisPrefix)) ||
        !!(calleeExitParamDynKeys && calleeExitParamDynKeys.has(part))
      );
      const isExportableExitDynEntry = (dk, de) => {
        if (!de || (!de.specialOnly && (!de.val || de.val.kind === D.V.BOTTOM))) return false;
        const sep = dk.indexOf('\0');
        if (sep === -1) return false;
        if (!isExportableExitDynPart(dk.slice(0, sep)) || !isExportableExitDynPart(dk.slice(sep + 1))) return false;
        if (de.coveredObjIds && (de.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
            de.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) return false;
        return true;
      };
      if (freshEnvSnapshot &&
          cbsAfter === cbsBefore &&
          !calleeFn.isGenerator && !calleeFn.isAsync &&
          (ctx._promiseEpoch || 0) === preEp.promiseEpoch &&
          !D.overlayGetRaw(rawPreCallHeap, calleeEnvCellId)) {
        const envSeenVals = new Set();
        const envSeenCells = new Set();
        let envEscapes = false;
        const scanForEnvEscape = (rootVal, heapForScan) => {
          if (envEscapes || !rootVal) return;
          const st = [rootVal];
          while (st.length > 0) {
            const v = st.pop();
            if (!v || envSeenVals.has(v)) continue;
            envSeenVals.add(v);
            if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
              for (let ci = 0; ci < v.captures.length; ci++) {
                const cap = v.captures[ci];
                if (!cap) continue;
                if (cap.envCellId === calleeEnvCellId ||
                    (cap.envCellIds && cap.envCellIds.has(calleeEnvCellId))) {
                  envEscapes = true;
                  return;
                }
                if (cap.value) st.push(cap.value);
              }
            }
            if (v.boundCall) {
              if (v.boundCall.callee) st.push(v.boundCall.callee);
              if (v.boundCall.target) st.push(v.boundCall.target);
              if (v.boundCall.thisArg) st.push(v.boundCall.thisArg);
              if (v.boundCall.boundThis) st.push(v.boundCall.boundThis);
              if (Array.isArray(v.boundCall.args)) {
                for (let ai = 0; ai < v.boundCall.args.length; ai++) st.push(v.boundCall.args[ai]);
              }
              if (Array.isArray(v.boundCall.boundArgs)) {
                for (let ai = 0; ai < v.boundCall.boundArgs.length; ai++) st.push(v.boundCall.boundArgs[ai]);
              }
            }
            if (v.refinedProps && typeof v.refinedProps === 'object') {
              for (const pk in v.refinedProps) {
                if (pk !== '_epoch') st.push(v.refinedProps[pk]);
              }
            }
            if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
              for (let vi = 0; vi < v.variants.length; vi++) st.push(v.variants[vi]);
            } else if (v.kind === D.V.OPAQUE) {
              if (v.resolutionValue) st.push(v.resolutionValue);
              if (v.rejectionValue) st.push(v.rejectionValue);
            }
            const oid = (v.kind === D.V.OBJECT && v.objId) ? v.objId : (v.fnCell || v.domCell || (v._promiseBox && v._promiseBox.objId) || null);
            if (oid && oid !== calleeEnvCellId && heapForScan && !envSeenCells.has(oid)) {
              envSeenCells.add(oid);
              const c = D.overlayGetRaw(heapForScan, oid);
              if (c) {
                for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                  const m = c[D.CELL_VALUE_MAPS[mi]];
                  if (!m) continue;
                  for (const fk in m) st.push(m[fk]);
                }
              }
            }
          }
        };
        const scanHeapDeltaForEnv = (h) => {
          if (envEscapes || !h || h === rawPreCallHeap) return;
          const dKeys = D.overlaysDelta(rawPreCallHeap, h).keys;
          for (const dk of dKeys) {
            if (dk === calleeEnvCellId) continue;
            const c = D.overlayGetRaw(h, dk);
            if (!c) continue;
            // Only cells that existed pre-call or are global/dom/builtin/env can
            // escape directly without being referenced from return/thrown values.
            const directlyEscapes = dk.startsWith('builtin:') || dk.startsWith('dom:') || dk.startsWith('env:') ||
              D.overlayGetRaw(rawPreCallHeap, dk) !== undefined;
            if (!directlyEscapes) continue;
            if (envSeenCells.has(dk)) continue;
            envSeenCells.add(dk);
            for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
              const m = c[D.CELL_VALUE_MAPS[mi]];
              if (!m) continue;
              for (const fk in m) {
                scanForEnvEscape(m[fk], h);
                if (envEscapes) return;
              }
            }
          }
        };
        scanForEnvEscape(calleeResult.returnValue, rawExitHeap);
        scanForEnvEscape(calleeResult.thrownValue, rawThrownHeap || rawExitHeap);
        if (!envEscapes && calleeResult.exitState && calleeResult.exitState.dynIdx) {
          for (const dk in calleeResult.exitState.dynIdx) {
            const de = calleeResult.exitState.dynIdx[dk];
            if (!isExportableExitDynEntry(dk, de)) continue;
            if (de.val) scanForEnvEscape(de.val, rawExitHeap);
            if (envEscapes) break;
          }
        }
        scanHeapDeltaForEnv(rawExitHeap);
        scanHeapDeltaForEnv(rawThrownHeap);
        if (!envEscapes && Array.isArray(calleeResult.exitVariantReturns)) {
          for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
            const ev = calleeResult.exitVariants && calleeResult.exitVariants[vi];
            const evH = (ev && ev.heap) ? D.overlayWithoutReadLog(ev.heap) : rawExitHeap;
            scanForEnvEscape(calleeResult.exitVariantReturns[vi], evH);
            scanHeapDeltaForEnv(evH);
            if (envEscapes) break;
          }
        }
        if (!envEscapes) freshEnvSnapshot = null;
      }
      // ECMA-262 §10.4.4 & garbage-collectible local temporaries: any
      // activation-local `Arguments` cell (`!isActive && !isEscaped`) or freshly
      // allocated local cell (`preVal === undefined`, non-builtin/dom/env) that
      // is unreachable from the return value, thrown value, env snapshot,
      // exitVariants, dynIdx, or any surviving modified heap cell is dead on
      // return. Reclaiming it prevents dead temporaries (e.g. `let n = []` or
      // `arguments`) from leaking into caller heaps and poisoning summary cache
      // footprints (`localAllocOnly`, `siteFreeEntry`, `passCache`).
      if (calleeResult && (rawExitHeap || rawThrownHeap)) {
        const canReclaimFresh = !!(
          cbsAfter === cbsBefore &&
          !calleeFn.isGenerator &&
          !calleeFn.isAsync &&
          (ctx._promiseEpoch || 0) === preEp.promiseEpoch
        );
        const exitDeltaKeys = (rawExitHeap && rawExitHeap !== rawPreCallHeap)
          ? D.overlaysDelta(rawPreCallHeap, rawExitHeap).keys
          : null;
        const thrownDeltaKeys = (rawThrownHeap && rawThrownHeap !== rawPreCallHeap)
          ? D.overlaysDelta(rawPreCallHeap, rawThrownHeap).keys
          : null;
        const freshArgsSet = new Set();
        if (calleeFreshArgsIds && calleeFreshArgsIds.length > 0) {
          for (let ai = 0; ai < calleeFreshArgsIds.length; ai++) {
            const aid = calleeFreshArgsIds[ai];
            if (ctx._activeArgsCount && ctx._activeArgsCount.get(aid) > 0) continue;
            if (ctx._escapedArgsIds && ctx._escapedArgsIds.has(aid)) continue;
            if (D.overlayGetRaw(rawPreCallHeap, aid) !== undefined) continue;
            freshArgsSet.add(aid);
          }
        }
        const candDead = new Set(freshArgsSet);
        const rootIds = [];
        const liveIds = new Set();
        const markLiveId = (id) => {
          if (typeof id === 'string' && !liveIds.has(id)) {
            liveIds.add(id);
            rootIds.push(id);
          }
        };
        const classifyDelta = (dKeys, postH) => {
          if (!dKeys || !postH) return;
          for (const dk of dKeys) {
            if (freshArgsSet.has(dk)) continue;
            const preVal = D.overlayGetRaw(rawPreCallHeap, dk);
            const postVal = D.overlayGetRaw(postH, dk);
            const isFreshLocal = canReclaimFresh && preVal === undefined && postVal &&
              !dk.startsWith('builtin:') && !dk.startsWith('dom:') && !dk.startsWith('env:') &&
              !dk.startsWith('O:fn:') && !dk.startsWith('O:bfn:') && !dk.startsWith('O:cls:') &&
              !dk.endsWith(':proto') &&
              postVal.kind !== 'ClosureCell' && postVal.kind !== 'Env' && postVal.kind !== 'Generator' &&
              !(ctx._activeArgsCount && ctx._activeArgsCount.get(dk) > 0) &&
              !(ctx._escapedArgsIds && ctx._escapedArgsIds.has(dk));
            if (isFreshLocal) {
              candDead.add(dk);
            } else {
              markLiveId(dk);
            }
          }
        };
        classifyDelta(exitDeltaKeys, rawExitHeap);
        classifyDelta(thrownDeltaKeys, rawThrownHeap);
        if (candDead.size > 0) {
          // Every `dk` in `candDead` was absent from `rawPreCallHeap`.
          // If its implicit `:proto` sibling already existed in `rawPreCallHeap`,
          // that pre-existing cell is live in the caller so `dk` must stay live.
          for (const dk of candDead) {
            if (dk.endsWith(':proto')) {
              const baseId = dk.slice(0, -6);
              if (D.overlayGetRaw(rawPreCallHeap, baseId) !== undefined) markLiveId(dk);
            } else if (D.overlayGetRaw(rawPreCallHeap, dk + ':proto') !== undefined) {
              markLiveId(dk);
            }
          }
          const seenVals = new Set();
          const scanLiveVal = (root) => {
            if (!root || seenVals.has(root)) return;
            const stk = [root];
            while (stk.length > 0) {
              const v = stk.pop();
              if (!v || seenVals.has(v)) continue;
              seenVals.add(v);
              if (v.objId) markLiveId(v.objId);
              if (v.fnCell) markLiveId(v.fnCell);
              if (v.domCell) markLiveId(v.domCell);
              if (v.boundCall) {
                if (v.boundCall.target) stk.push(v.boundCall.target);
                if (v.boundCall.thisArg) stk.push(v.boundCall.thisArg);
                const bArgs = v.boundCall.boundArgs || v.boundCall.args;
                if (Array.isArray(bArgs)) {
                  for (let bi = 0; bi < bArgs.length; bi++) stk.push(bArgs[bi]);
                }
              }
              if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                for (let vi = 0; vi < v.variants.length; vi++) if (v.variants[vi]) stk.push(v.variants[vi]);
              } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
                for (let ci = 0; ci < v.captures.length; ci++) {
                  const cap = v.captures[ci];
                  if (cap) {
                    if (cap.envCellId) markLiveId(cap.envCellId);
                    if (cap.envCellIds) {
                      for (const eid of cap.envCellIds) markLiveId(eid);
                    }
                    if (cap.value) stk.push(cap.value);
                  }
                }
              } else if (v.kind === D.V.OPAQUE) {
                if (v.resolutionValue) stk.push(v.resolutionValue);
                if (v.rejectionValue) stk.push(v.rejectionValue);
              }
            }
          };
          scanLiveVal(calleeResult.returnValue);
          scanLiveVal(calleeResult.thrownValue);
          if (calleeResult.exitState && calleeResult.exitState.throws) {
            scanLiveVal(calleeResult.exitState.throws.pending);
          }
          scanLiveVal(thisValue);
          if (Array.isArray(effectiveArgs)) {
            for (let ai = 0; ai < effectiveArgs.length; ai++) scanLiveVal(effectiveArgs[ai]);
          }
          if (Array.isArray(closureCaptures)) {
            for (let ci = 0; ci < closureCaptures.length; ci++) {
              const cap = closureCaptures[ci];
              if (!cap) continue;
              if (cap.envCellId) markLiveId(cap.envCellId);
              if (cap.envCellIds) {
                for (const eid of cap.envCellIds) markLiveId(eid);
              }
              if (cap.value) scanLiveVal(cap.value);
              if (cap.innerReg != null) scanLiveVal(D.getReg(calleeInit, cap.innerReg));
            }
          }
          if (freshEnvSnapshot) {
            for (const sk in freshEnvSnapshot) scanLiveVal(freshEnvSnapshot[sk]);
          }
          if (Array.isArray(calleeResult.exitVariantReturns)) {
            for (let ri = 0; ri < calleeResult.exitVariantReturns.length; ri++) scanLiveVal(calleeResult.exitVariantReturns[ri]);
          }
          if (Array.isArray(calleeResult.exitVariants)) {
            const pRegs = Array.isArray(calleeFn.params) ? calleeFn.params : null;
            for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
              const ev = calleeResult.exitVariants[vi];
              if (!ev) continue;
              if (ev.throws) scanLiveVal(ev.throws.pending);
              if (pRegs) {
                for (let pi = 0; pi < pRegs.length; pi++) {
                  if (pRegs[pi] != null) scanLiveVal(D.getReg(ev, pRegs[pi]));
                }
              }
            }
          }
          if (ctx._dispatchedEvents && ctx._dispatchedEvents.size > 0) {
            for (const evVal of ctx._dispatchedEvents.values()) scanLiveVal(evVal);
          }
          if (ctx._channelMessages && ctx._channelMessages.size > 0) {
            for (const msgList of ctx._channelMessages.values()) {
              if (Array.isArray(msgList)) {
                for (let mi = 0; mi < msgList.length; mi++) scanLiveVal(msgList[mi]);
              }
            }
          }
          if (ctx._generatorMeta && ctx._generatorMeta.size > 0) {
            for (const [gid, gm] of ctx._generatorMeta) {
              markLiveId(gid);
              if (gm) {
                scanLiveVal(gm.thisValue);
                if (Array.isArray(gm.args)) {
                  for (let gi = 0; gi < gm.args.length; gi++) scanLiveVal(gm.args[gi]);
                }
                if (Array.isArray(gm.captures)) {
                  for (let ci = 0; ci < gm.captures.length; ci++) {
                    const cap = gm.captures[ci];
                    if (cap) {
                      if (cap.envCellId) markLiveId(cap.envCellId);
                      if (cap.value) scanLiveVal(cap.value);
                    }
                  }
                }
              }
            }
          }
          const scanLiveDyn = (dm) => {
            if (!dm) return;
            for (const dk in dm) {
              const de = dm[dk];
              if (!isExportableExitDynEntry(dk, de)) continue;
              scanLiveVal(de.val);
              scanLiveVal(de.obj);
              scanLiveVal(de.key);
              if (Array.isArray(de.objIds)) {
                for (let oi = 0; oi < de.objIds.length; oi++) markLiveId(de.objIds[oi]);
              }
              if (Array.isArray(de.coveredObjIds)) {
                for (let oi = 0; oi < de.coveredObjIds.length; oi++) markLiveId(de.coveredObjIds[oi]);
              }
              if (de.cells) {
                for (const cid in de.cells) markLiveId(cid);
              }
            }
          };
          if (calleeResult.exitState) scanLiveDyn(calleeResult.exitState.dynIdx);
          if (Array.isArray(calleeResult.exitVariants)) {
            for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
              const ev = calleeResult.exitVariants[vi];
              if (ev) scanLiveDyn(ev.dynIdx);
            }
          }
          const scanCellObj = (c) => {
            if (!c) return;
            const ps = D.cellProtos(c);
            for (let pi = 0; pi < ps.length; pi++) if (typeof ps[pi] === 'string') markLiveId(ps[pi]);
            if (Array.isArray(c.classChain)) {
              for (let ci = 0; ci < c.classChain.length; ci++) if (typeof c.classChain[ci] === 'string') markLiveId(c.classChain[ci]);
            }
            D.forEachCellValue(c, scanLiveVal);
          };
          for (let qi = 0; qi < rootIds.length; qi++) {
            const id = rootIds[qi];
            // Implicit `:proto` sibling cell pairing (ECMA-262 constructor/class
            // `.prototype` cells live at `<id>:proto` and inherit class methods
            // from `<id>` without an explicit `fields.prototype` pointer).
            if (id.endsWith(':proto')) {
              const baseId = id.slice(0, -6);
              if (candDead.has(baseId)) markLiveId(baseId);
            } else {
              const protoId = id + ':proto';
              if (candDead.has(protoId)) markLiveId(protoId);
            }
            // Any cell identical to its frozen `rawPreCallHeap` snapshot cannot
            // reference a fresh cell in `candDead` (absent from `rawPreCallHeap`),
            // and every modified pre-entry cell is already seeded in `rootIds`.
            const preC = D.overlayGetRaw(rawPreCallHeap, id);
            const ec = rawExitHeap ? D.overlayGetRaw(rawExitHeap, id) : undefined;
            const tc = rawThrownHeap ? D.overlayGetRaw(rawThrownHeap, id) : undefined;
            if (ec && ec !== preC) scanCellObj(ec);
            if (tc && tc !== ec && tc !== preC) scanCellObj(tc);
            if (Array.isArray(calleeResult.exitVariants)) {
              for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
                const ev = calleeResult.exitVariants[vi];
                const vc = (ev && ev.heap) ? D.overlayGetRaw(ev.heap, id) : undefined;
                if (vc && vc !== ec && vc !== tc && vc !== preC) scanCellObj(vc);
              }
            }
          }
          const deadIds = [];
          for (const dk of candDead) {
            if (!liveIds.has(dk)) deadIds.push(dk);
          }
          if (deadIds.length > 0) {
            const restoreDeadInHeap = (h) => {
              if (!h || h === rawPreCallHeap) return h;
              let out = h;
              for (let di = 0; di < deadIds.length; di++) {
                const dk = deadIds[di];
                const preVal = D.overlayGetRaw(rawPreCallHeap, dk);
                const curVal = D.overlayGetRaw(out, dk);
                if (curVal !== preVal) {
                  out = preVal === undefined ? D.overlayDelete(out, dk) : D.overlaySet(out, dk, preVal);
                }
              }
              if (out !== rawPreCallHeap && D.overlaysDelta(rawPreCallHeap, out).keys.size === 0) {
                return rawPreCallHeap;
              }
              return out;
            };
            rawExitHeap = restoreDeadInHeap(rawExitHeap);
            rawThrownHeap = restoreDeadInHeap(rawThrownHeap);
            if (calleeReadLog) {
              for (let di = 0; di < deadIds.length; di++) {
                calleeReadLog.delete(deadIds[di]);
                if (calleeReadLog._full) calleeReadLog._full.delete(deadIds[di]);
                if (calleeReadLog._fields) calleeReadLog._fields.delete(deadIds[di]);
              }
            }
            if (Array.isArray(calleeResult.exitVariants)) {
              let nextEvs = null;
              for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
                const ev = calleeResult.exitVariants[vi];
                if (!ev || !ev.heap) continue;
                const rawVh = D.overlayWithoutReadLog(ev.heap);
                const cleanedVh = restoreDeadInHeap(rawVh);
                if (cleanedVh !== rawVh) {
                  if (!nextEvs) nextEvs = calleeResult.exitVariants.slice();
                  nextEvs[vi] = D.withHeap(ev, cleanedVh);
                }
              }
              if (nextEvs) {
                calleeResult = Object.assign({}, calleeResult, { exitVariants: nextEvs });
              }
            }
          }
        }
      }
      if (calleeReadLog && parentReadLog !== undefined) {
        if (calleeReadLog._fullScan) {
          parentReadLog._fullScan = true;
        } else {
          for (const rk of calleeReadLog) {
            parentReadLog.add(rk);
            if (!parentReadLog._full) continue;
            const isFull = !calleeReadLog._full || calleeReadLog._full.has(rk);
            if (isFull) {
              parentReadLog._full.add(rk);
            } else if (!parentReadLog._full.has(rk)) {
              const srcFields = calleeReadLog._fields && calleeReadLog._fields.get(rk);
              if (srcFields) {
                let dstFields = parentReadLog._fields.get(rk);
                if (!dstFields) {
                  dstFields = new Set();
                  parentReadLog._fields.set(rk, dstFields);
                }
                for (const fn of srcFields) dstFields.add(fn);
              } else {
                parentReadLog._full.add(rk);
              }
            }
          }
        }
      }
      if (calleeSlotReadLog && parentSlotReadLog && calleeSlotReadLog.size > 0) {
        const ck = getCallerCapturedKeys();
        for (const sk of calleeSlotReadLog) {
          if (!callerShadowsLiveSlot(state, callerLiveBindings, callerFinalSlots, ck, sk)) {
            parentSlotReadLog.add(sk);
          }
        }
      }
      if (calleeResult) {
        if (ancestorRecFrame && ancestorRecFrame.recFixpoint) {
          const effRf = resolveEffectiveHeadRf(ancestorRecFrame.recFixpoint);
          const targetObs = (effRf && effRf !== ancestorRecFrame.recFixpoint)
            ? getOrCreateSccObs(effRf, ancestorRecFrame.recFixpoint.delegatedMemberKey || recMemberKey)
            : (effRf && effRf.obs);
          if (effRf && targetObs) {
            recordRecPassObservation(
              targetObs, rawPreCallHeap, rawExitHeap,
              thisValue, effectiveArgs, calleeResult.returnValue,
              !!calleeResult.alwaysThrows, ctx.typeDB
            );
            effRf.obsCount = (effRf.obsCount || 0) + 1;
          }
        } else if (enclosingSccHead) {
          const effRf = resolveEffectiveHeadRf(enclosingSccHead);
          if (effRf) {
            recordRecPassObservation(
              getOrCreateSccObs(effRf, recMemberKey), rawPreCallHeap, rawExitHeap,
              thisValue, effectiveArgs, calleeResult.returnValue,
              !!calleeResult.alwaysThrows, ctx.typeDB
            );
            effRf.obsCount = (effRf.obsCount || 0) + 1;
          }
        }
      }
      let freshExitPath, freshThrownPath, freshHasThrown, freshParamAddedSan, freshParamTruth;
      ({
        callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit,
        splitChangedParamIndices, splitDiscPropPairs,
        freshExitPath, freshThrownPath, freshHasThrown, freshParamAddedSan, freshParamTruth,
      } = computeFreshExitSplits({
        isEmptyOverlayOver, calleeFn, calleeResult, calleeThisDynKey, callerFn, callerThisArgReg, callerThisDynKey, ctx, effectiveArgs, callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, isRecursive, origCallerEffectiveArgs, paramToCallerDyn, rawExitHeap, rawPreCallHeap, rawThrownHeap, rebindDynIdx, restEntryCell, restEntryObjId, splitChangedParamIndices, splitDiscPropPairs, spreadTail, state, thisObjIdForDyn
      }));
      let cachedExitDynIdx = null;
      let exitDynBlocksCache = false;
      if (!calleeFn.isAsync && !calleeFn.isGenerator &&
          calleeResult && !calleeResult.alwaysThrows &&
          calleeResult.exitState && calleeResult.exitState.dynIdx) {
        const exitDm = calleeResult.exitState.dynIdx;
        const calleeThisPrefix = calleeThisDynKey != null ? ('rp:' + calleeThisDynKey + ':') : null;
        let paramKeySet = null;
        if (Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
          paramKeySet = new Set();
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            if (calleeFn.params[pi] != null) paramKeySet.add('r:' + calleeFn.params[pi]);
          }
        }
        const isRebindablePart = (part) => (
          part.startsWith('c:') || part.startsWith('p:') ||
          (calleeThisPrefix !== null && part.startsWith(calleeThisPrefix)) ||
          !!(paramKeySet && paramKeySet.has(part))
        );
        let kept = null;
        for (const dk in exitDm) {
          if (entryDynEntryByKey && entryDynEntryByKey.has(dk) && exitDm[dk] === entryDynEntryByKey.get(dk)) continue;
          const sep = dk.indexOf('\0');
          if (sep === -1) continue;
          if (!isRebindablePart(dk.slice(0, sep)) || !isRebindablePart(dk.slice(sep + 1))) continue;
          const e = exitDm[dk];
          if (!e || (!e.specialOnly && (!e.val || e.val.kind === D.V.BOTTOM))) continue;
          if (e.coveredObjIds && (e.coveredObjIds.indexOf(D.OPAQUE_JSON_COV_ID) !== -1 ||
              e.coveredObjIds.indexOf(D.OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) continue;
          if (!kept) kept = Object.create(null);
          kept[dk] = e;
        }
        if (kept) {
          if (entryCanonToVid && entryCanonToVid.length > 0) {
            exitDynBlocksCache = true;
          } else {
            cachedExitDynIdx = Object.freeze(kept);
          }
        }
      }
      const exactNoOpFlowReplay = !!(
        flowsAfter !== flowsBefore &&
        flowsChangedAfter === flowsChangedBefore &&
        taintEscapesAfter === taintEscapesBefore &&
        innerHtmlAfter === innerHtmlBefore &&
        !ctx._inRecPass1
      );
      storeCallSummary({
        isEmptyOverlayOver, readLiveSlotFrame, activeForInKey, ancestorCutoffsClean, baseCacheKey, baseEpochKey, buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, cacheAllowed, cacheArgsFp, cachedExitDynIdx, calleeBranchSyms, calleeCalledFns, calleeDeadGcObjIds, calleeFn, calleeHitEntryDynIdx, calleeInit, calleeReadLog, calleeResult, calleeRootHeapUsedFns, calleeShrunkArrLength, calleeSlotReadLog, calleeStackAllocObjIds, calleeThisDynKey, callerPath, callerThisArgReg, callerThisDynKey, canParamMask, cbsAfter, cbsBefore, closureCaptures, ctx, deferredOwnRecFixpoint, dynIdxBypassCache, eff, effectiveArgs, epochKey, exactNoOpFlowReplay, exitDynBlocksCache, extraArgsTag, flowsAfter, flowsBefore, fpAnyPBaseKey, fpAnyPSiteKey, fpBaseKey, fpSiteKey, freshEnvSnapshot, freshExitPath, freshHasThrown, freshParamAddedSan, freshParamTruth, freshThrownPath, getAlphaCanon, getFlowInputKey, getStructCanon, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, loc, mergedLiveSlots, noThisSafe, paramToCallerDyn, passCacheHitList, passCacheStoreRf, pathKey, pathObsBefore, pathPrunedBefore, preEp, projectPathKeyForSyms, pureAnyPathKey, pureCacheKey, rawExitHeap, rawPreCallHeap, rawThrownHeap, rebindDynIdx, recFpParts, renameFieldPatchFormulas, renamePatchFormulas, renameValFormulas, sideEffBefore, sinkObsBefore, siteCacheKey, splitChangedParamIndices, splitDiscPropPairs, state, staticUsedParams, thisObjIdForDyn, thisValue, valHasRefinedProps, valueHasHeapHandle
      });
      if (calleeResult) {
        calleeResult = Object.assign({}, calleeResult, {
          exitHeap: rawExitHeap,
          thrownHeap: rawThrownHeap,
          exitPath: freshExitPath,
          thrownPath: freshThrownPath,
          paramAddedSan: freshParamAddedSan,
          paramTruth: freshParamTruth,
          envSnapshot: freshEnvSnapshot,
        });
      }
    }
    const calleeExitPath = (calleeResult && calleeResult.exitPath) ||
      (calleeResult && calleeResult.exitState && calleeResult.exitState.path) || null;
    const calleeThrownPath = (calleeResult && calleeResult.thrownPathDelta)
      ? (callerPath ? SMT.mkAnd(callerPath, calleeResult.thrownPathDelta) : calleeResult.thrownPathDelta)
      : ((calleeResult && calleeResult.thrownPath) || null);
    const hasCalleeThrown = !!(calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM);
    const hasStrongerExitPath = !!(
      !calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows && hasCalleeThrown &&
      calleeExitPath !== null &&
      calleeExitPath !== callerPath &&
      !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(calleeExitPath)))
    );
    const paramAddedSan = (!calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows && calleeResult.paramAddedSan) || null;
    const hasParamSanPostCond = !!(
      paramAddedSan && origCallerEffectiveArgs && instr && Array.isArray(instr.args) &&
      !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
      paramAddedSan.some((f, pi) => f && pi < instr.args.length &&
        instr.args[pi] != null && D.getReg(state, instr.args[pi]) === origCallerEffectiveArgs[pi])
    );
    const paramTruth = (!calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows && calleeResult.paramTruth) || null;
    let paramTruthArgMap = null;
    if (paramTruth && callerFn && callerFn._defs && origCallerEffectiveArgs && instr && Array.isArray(instr.args)) {
      const spreadList = (instr.spreadAt && instr.spreadAt.length > 0)
        ? instr.spreadAt
        : ((instr.spreadIndices && instr.spreadIndices.length > 0) ? instr.spreadIndices : null);
      if (!spreadList) {
        for (let pi = 0; pi < paramTruth.length && pi < instr.args.length; pi++) {
          const t = paramTruth[pi];
          if ((t === true || t === false) && instr.args[pi] != null &&
              D.getReg(state, instr.args[pi]) === origCallerEffectiveArgs[pi]) {
            if (!paramTruthArgMap) paramTruthArgMap = new Map();
            paramTruthArgMap.set(pi, { reg: instr.args[pi] });
          }
        }
      } else {
        const spreadSet = new Set(spreadList);
        const curRest = ctx._currentRestEntry || null;
        let effIdx = 0;
        for (let ai = 0; ai < instr.args.length; ai++) {
          const argReg = instr.args[ai];
          if (!spreadSet.has(ai)) {
            const t = paramTruth[effIdx];
            if ((t === true || t === false) && argReg != null &&
                D.getReg(state, argReg) === origCallerEffectiveArgs[effIdx]) {
              if (!paramTruthArgMap) paramTruthArgMap = new Map();
              paramTruthArgMap.set(effIdx, { reg: argReg });
            }
            effIdx++;
          } else {
            const sv = argReg != null ? D.getReg(state, argReg) : null;
            if (!sv || sv.kind !== D.V.OBJECT || !sv.objId) break;
            const sc = D.overlayGet(state.heap, sv.objId);
            if (!sc || sc.kind !== 'Array' || sc.isSummary || !sc.fields ||
                !sc.fields.length || sc.fields.length.kind !== D.V.CONCRETE ||
                typeof sc.fields.length.value !== 'number' ||
                D.cellMeta(sc, 'widened') || D.cellMeta(sc, 'any') ||
                (sc.maybeAbsentFields && sc.maybeAbsentFields.size > 0)) {
              break;
            }
            const slen = sc.fields.length.value;
            const isUntouchedRest = !!(curRest && curRest.objId === sv.objId && curRest.cell === sc);
            if (isUntouchedRest) {
              for (let k = 0; k < slen; k++) {
                const t = paramTruth[effIdx + k];
                if ((t === true || t === false) && sc.fields[String(k)] === effectiveArgs[effIdx + k]) {
                  if (!paramTruthArgMap) paramTruthArgMap = new Map();
                  paramTruthArgMap.set(effIdx + k, { spreadObjId: sv.objId, spreadIndex: k });
                }
              }
            }
            effIdx += slen;
          }
        }
      }
    }
    const hasParamTruthPostCond = !!(paramTruthArgMap && paramTruthArgMap.size > 0);
    // Adopt the callee's heap writes so method-body side
    // effects on `this` are visible to the caller. We only
    // replace the heap if the callee actually wrote something
    // — if the callee's exit heap is an empty overlay whose
    // parent is the caller's original heap (or a heapClean
    // pure cache hit), there are no new writes and we keep
    // the caller's heap reference unchanged.
    const applyFieldDeltaMapToHeap = (baseHeap, fPatch) => {
      if (!fPatch || fPatch.size === 0) return baseHeap;
      let updates = null;
      for (const [fk, delta] of fPatch) {
        const curC = D.overlayGetRaw(baseHeap, fk);
        const nextC = D.applyCellFieldDeltaPatch(curC, delta);
        if (nextC !== curC) {
          if (!updates) updates = new Map();
          updates.set(fk, nextC);
        }
      }
      return updates ? D.overlayMergeMap(baseHeap, updates) : baseHeap;
    };
    const mayHaveThrownHeap = !!(
      !calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows &&
      (calleeResult.mayThrow || hasCalleeThrown) &&
      ((isFpHit && ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
          (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0))) ||
        (calleeResult.thrownHeap && calleeResult.thrownHeap !== state.heap))
    );
    const preCallState = (callerWantsExitSplits || hasStrongerExitPath || hasParamSanPostCond || hasParamTruthPostCond || mayHaveThrownHeap) ? D.freezeState(state) : null;
    const preCallHeap = state.heap;
    if (cacheHit && calleeResult) {
      const se = calleeResult.ctxSideEffects;
      if (se) {
        if (se.bpTouched) ctx._builtinProtoTouched = true;
        if (se.opaqueMeta) ctx._opaqueMetaMutated = true;
        if (se.opaqueNonEnum) ctx._opaqueNonEnumMutated = true;
        if (se.opaqueToStringTag) ctx._opaqueToStringTagMutated = true;
        if (se.opaqueArrayNonIdx) ctx._opaqueArrayNonIdxMutated = true;
        if (se.opaqueArraySparse) ctx._opaqueArraySparseMutated = true;
        if (se.opaqueJsonProp) ctx._opaqueJsonPropMutated = true;
        if (se.opaqueJsonTree) ctx._opaqueJsonTreeMutated = true;
        if (se.opaqueJsonOrProto) ctx._opaqueJsonOrProtoMutated = true;
        if (se.jsonEscDelta && se.jsonEscDelta.length > 0 && ctx._jsonEscapedObjIds) {
          for (let ji = 0; ji < se.jsonEscDelta.length; ji++) {
            const oid = se.jsonEscDelta[ji];
            ctx._jsonEscapedObjIds.add(oid);
            if (ctx._jsonEscapedLastCell) ctx._jsonEscapedLastCell.delete(oid);
          }
        }
        if (se.jsonProtoEscDelta && se.jsonProtoEscDelta.length > 0 && ctx._jsonOrProtoEscapedObjIds) {
          for (let ji = 0; ji < se.jsonProtoEscDelta.length; ji++) {
            const oid = se.jsonProtoEscDelta[ji];
            ctx._jsonOrProtoEscapedObjIds.add(oid);
            if (ctx._jsonOrProtoEscapedLastCell) ctx._jsonOrProtoEscapedLastCell.delete(oid);
          }
        }
        if (se.pwDelta && se.pwDelta.length > 0) {
          if (!ctx._protoWrites) ctx._protoWrites = new Map();
          let anyAdded = false;
          for (let pi = 0; pi < se.pwDelta.length; pi++) {
            const [pk, entries] = se.pwDelta[pi];
            let list = ctx._protoWrites.get(pk);
            if (!list) { list = []; list._ver = 0; ctx._protoWrites.set(pk, list); }
            for (let ei = 0; ei < entries.length; ei++) {
              const ent = entries[ei];
              if (list.indexOf(ent) === -1) {
                list.push(ent);
                list._ver = (list._ver || 0) + 1;
                anyAdded = true;
              }
            }
          }
          if (anyAdded && ctx._protoReadCache) ctx._protoReadCache.clear();
        }
      }
      if (calleeResult.writtenHeapKeys) {
        for (let wi = 0; wi < calleeResult.writtenHeapKeys.length; wi++) {
          const wk = calleeResult.writtenHeapKeys[wi];
          if (typeof wk === 'string' && wk.startsWith('builtin:')) ctx._builtinProtoTouched = true;
          if (ctx._singletonObjIds && ctx._singletonObjIds.size > 0 && D.overlayGetRaw(preCallHeap, wk)) {
            ctx._singletonObjIds.delete(wk);
            if (!ctx._multiAllocObjIds) ctx._multiAllocObjIds = new Set();
            ctx._multiAllocObjIds.add(wk);
          }
        }
      }
      if (ctx._singletonFnCells && ctx._singletonFnCells.size > 0) {
        const dropFnCellsFromVal = (root) => {
          if (!root || root.kind === D.V.BOTTOM) return;
          const vs = D.disjunctVariants(root);
          for (let vi = 0; vi < vs.length; vi++) {
            const vv = vs[vi];
            if (vv && vv.kind === D.V.CLOSURE && vv.fnCell && ctx._singletonFnCells.has(vv.fnCell)) {
              ctx._singletonFnCells.delete(vv.fnCell);
              if (ctx._multiAllocFnCells) ctx._multiAllocFnCells.add(vv.fnCell);
            }
          }
        };
        if (calleeResult.returnValue) dropFnCellsFromVal(calleeResult.returnValue);
        if (calleeResult.thrownValue) dropFnCellsFromVal(calleeResult.thrownValue);
        if (calleeResult.splitSummaries) {
          for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
            dropFnCellsFromVal(calleeResult.splitSummaries[bi].value);
          }
        }
        if (calleeResult.writtenPatch) {
          for (const cell of calleeResult.writtenPatch.values()) {
            if (cell && cell.fields) {
              for (const fk in cell.fields) dropFnCellsFromVal(cell.fields[fk]);
            }
          }
        }
        if (calleeResult.writtenFieldPatch) {
          for (const delta of calleeResult.writtenFieldPatch.values()) {
            if (delta && delta.entries) {
              for (let ei = 0; ei < delta.entries.length; ei++) {
                if (delta.entries[ei].hasVal) dropFnCellsFromVal(delta.entries[ei].val);
              }
            }
          }
        }
      }
    }
    if (calleeResult && calleeResult.hasCanonKeyOwners) {
      const canonToCaller = new Map();
      if (directArgRegs && Array.isArray(calleeFn.params)) {
        for (let pi = 0; pi < directArgRegs.length; pi++) {
          const aReg = directArgRegs[pi];
          if (aReg == null || pi === calleeFn.restParamIndex) continue;
          const toks = [];
          const cTok = resolveOwnKeyRefToken(ctx, state, aReg, true);
          if (cTok) toks.push(cTok);
          const av = effectiveArgs && effectiveArgs[pi];
          if (av && av.kind === D.V.OBJECT && av.objId && state.heap) {
            const ac = D.overlayGet(state.heap, av.objId);
            if (!ac || !ac.isSummary) {
              if (toks.indexOf(av.objId) === -1) toks.push(av.objId);
            }
          }
          if (toks.length > 0) canonToCaller.set('p:' + pi, toks);
          const sToks = [];
          const csTok = resolveSummaryArrRegToken(ctx, aReg);
          if (csTok) sToks.push(csTok);
          if (av && av.kind === D.V.OBJECT && av.objId && state.heap) {
            const ac = D.overlayGet(state.heap, av.objId);
            if (!ac || !ac.isSummary) {
              if (sToks.indexOf(av.objId) === -1) sToks.push(av.objId);
            }
          }
          if (sToks.length > 0) canonToCaller.set('sp:' + pi, sToks);
        }
      }
      const hitSeOpt = { fromTag: 'EXIT', toEpoch: (ctx && ctx._arrShrinkEpoch) || 0 };
      const remapPatchMap = (pm) => {
        if (!pm || pm.size === 0) return pm;
        let out = null;
        for (const [k, cell] of pm) {
          const nc = remapCellKeyOwners(cell, canonToCaller, 'p:', null, hitSeOpt);
          if (nc !== cell) {
            if (!out) out = new Map(pm);
            out.set(k, nc);
          }
        }
        return out || pm;
      };
      const remapFieldPatchMap = (fpm) => {
        if (!fpm || fpm.size === 0) return fpm;
        let out = null;
        for (const [k, delta] of fpm) {
          const nd = remapFieldDeltaKeyOwners(delta, canonToCaller, 'p:', null, hitSeOpt);
          if (nd !== delta) {
            if (!out) out = new Map(fpm);
            out.set(k, nd);
          }
        }
        return out || fpm;
      };
      const resPatch = {};
      let resChanged = false;
      const nRet = remapValKeyOwners(calleeResult.returnValue, canonToCaller, 'p:', null, hitSeOpt);
      if (nRet !== calleeResult.returnValue) { resPatch.returnValue = nRet; resChanged = true; }
      const nWP = remapPatchMap(calleeResult.writtenPatch);
      if (nWP !== calleeResult.writtenPatch) { resPatch.writtenPatch = nWP; resChanged = true; }
      const nWFP = remapFieldPatchMap(calleeResult.writtenFieldPatch);
      if (nWFP !== calleeResult.writtenFieldPatch) { resPatch.writtenFieldPatch = nWFP; resChanged = true; }
      const baseH = D.overlayWithoutReadLog(state.heap);
      if (calleeResult.exitHeap && !calleeResult.heapClean) {
        const dKeys = calleeResult.writtenHeapKeys || D.overlaysDelta(baseH, calleeResult.exitHeap).keys;
        const nEH = remapHeapDeltaKeyOwners(calleeResult.exitHeap, dKeys, canonToCaller, 'p:', null, hitSeOpt);
        if (nEH !== calleeResult.exitHeap) { resPatch.exitHeap = nEH; resChanged = true; }
      }
      if (calleeResult.exitState && calleeResult.exitState.heap && !calleeResult.heapClean) {
        const rawSH = D.overlayWithoutReadLog(calleeResult.exitState.heap);
        const dKeys = calleeResult.writtenHeapKeys || D.overlaysDelta(baseH, rawSH).keys;
        const nSH = remapHeapDeltaKeyOwners(rawSH, dKeys, canonToCaller, 'p:', null, hitSeOpt);
        if (nSH !== rawSH) { resPatch.exitState = D.withHeap(calleeResult.exitState, nSH); resChanged = true; }
      }
      if (Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.length > 0) {
        let nSplits = null;
        for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
          const sb = calleeResult.splitSummaries[bi];
          if (!sb) continue;
          const nv = remapValKeyOwners(sb.value, canonToCaller, 'p:', null, hitSeOpt);
          const nsp = remapPatchMap(sb.writtenPatch);
          const nsfp = remapFieldPatchMap(sb.writtenFieldPatch);
          let nsh = sb.heap;
          if (sb.heap) {
            const dKeys = D.overlaysDelta(baseH, sb.heap).keys;
            nsh = remapHeapDeltaKeyOwners(sb.heap, dKeys, canonToCaller, 'p:', null, hitSeOpt);
          }
          if (nv !== sb.value || nsp !== sb.writtenPatch || nsfp !== sb.writtenFieldPatch || nsh !== sb.heap) {
            if (!nSplits) nSplits = calleeResult.splitSummaries.slice();
            nSplits[bi] = Object.assign({}, sb, { value: nv, writtenPatch: nsp, writtenFieldPatch: nsfp, heap: nsh });
          }
        }
        if (nSplits) { resPatch.splitSummaries = nSplits; resChanged = true; }
      }
      if (Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length > 0) {
        let nEvs = null;
        for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
          const ev = calleeResult.exitVariants[vi];
          if (!ev || !ev.heap) continue;
          const rawVh = D.overlayWithoutReadLog(ev.heap);
          const dKeys = D.overlaysDelta(baseH, rawVh).keys;
          const nVh = remapHeapDeltaKeyOwners(rawVh, dKeys, canonToCaller, 'p:', null, hitSeOpt);
          if (nVh !== rawVh) {
            if (!nEvs) nEvs = calleeResult.exitVariants.slice();
            nEvs[vi] = D.withHeap(ev, nVh);
          }
        }
        if (nEvs) { resPatch.exitVariants = nEvs; resChanged = true; }
      }
      if (Array.isArray(calleeResult.exitVariantReturns) && calleeResult.exitVariantReturns.length > 0) {
        let nEvRets = null;
        for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
          const rv = calleeResult.exitVariantReturns[vi];
          const nrv = remapValKeyOwners(rv, canonToCaller, 'p:', null, hitSeOpt);
          if (nrv !== rv) {
            if (!nEvRets) nEvRets = calleeResult.exitVariantReturns.slice();
            nEvRets[vi] = nrv;
          }
        }
        if (nEvRets) { resPatch.exitVariantReturns = nEvRets; resChanged = true; }
      }
      if (resChanged) {
        calleeResult = Object.assign({}, calleeResult, resPatch);
      }
    }
    if (entryCanonToVid && entryCanonToVid.length > 0) {
      thisValue = origCallerThisValue;
      effectiveArgs = origCallerEffectiveArgs;
    }
    if (calleeResult && entryCanonToVid && entryCanonToVid.length > 0) {
      const canonBackMap = new Map();
      for (let vi = 0; vi < entryCanonToVid.length; vi++) {
        canonBackMap.set('$v' + vi, entryCanonToVid[vi]);
      }
      const remapVidPatchMap = (pm) => {
        if (!pm || pm.size === 0) return pm;
        let out = null;
        for (const [k, cell] of pm) {
          const nc = remapValIdInCell(cell, canonBackMap, null);
          if (nc !== cell) {
            if (!out) out = new Map(pm);
            out.set(k, nc);
          }
        }
        return out || pm;
      };
      const remapVidFieldPatchMap = (fpm) => {
        if (!fpm || fpm.size === 0) return fpm;
        let out = null;
        for (const [k, delta] of fpm) {
          const nd = remapValIdInFieldDelta(delta, canonBackMap, null);
          if (nd !== delta) {
            if (!out) out = new Map(fpm);
            out.set(k, nd);
          }
        }
        return out || fpm;
      };
      const remapVidHeap = (h, knownKeys) => {
        if (!h) return h;
        const rl = h._readLog;
        const raw = D.overlayWithoutReadLog(h);
        let keysToRemap = null;
        if (entryValIdCellKeys && entryValIdCellKeys.length > 0) {
          keysToRemap = new Set(entryValIdCellKeys);
        }
        const dk = knownKeys || (raw !== rawPreCallHeap ? D.overlaysDelta(rawPreCallHeap, raw).keys : null);
        if (dk) {
          if (!keysToRemap) keysToRemap = dk;
          else { for (const k of dk) keysToRemap.add(k); }
        }
        if (!keysToRemap) return h;
        const nextRaw = remapValIdInHeapKeys(raw, keysToRemap, canonBackMap, null);
        if (nextRaw === raw) return h;
        return rl !== undefined ? D.overlayWithReadLog(nextRaw, rl) : nextRaw;
      };
      const remapVidDynIdx = (di) => {
        if (!di) return di;
        let out = null;
        for (const dk in di) {
          const e = di[dk];
          if (!e || !e.val) continue;
          const nv = remapValIdInVal(e.val, canonBackMap, null);
          if (nv !== e.val) {
            if (!out) out = Object.assign(Object.create(null), di);
            out[dk] = Object.freeze(Object.assign({}, e, { val: nv }));
          }
        }
        return out ? Object.freeze(out) : di;
      };
      const remapVidExitState = (st, remapHeap) => {
        if (!st) return st;
        let cur = st;
        const origDynIdx = cur.dynIdx;
        if (remapHeap && cur.heap) {
          const nh = remapVidHeap(cur.heap, null);
          if (nh !== cur.heap) cur = D.withHeap(cur, nh);
        }
        if (calleeFn.params && calleeFn.params.length > 0) {
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            const pr = calleeFn.params[pi];
            const pv = D.getReg(cur, pr);
            if (!pv) continue;
            const npv = remapValIdInVal(pv, canonBackMap, null);
            if (npv !== pv) cur = D.setReg(cur, pr, npv);
          }
        }
        if (calleeFn._finalSlotRegs) {
          for (const sk in calleeFn._finalSlotRegs) {
            const sr = calleeFn._finalSlotRegs[sk];
            const sv = D.getReg(cur, sr);
            if (!sv) continue;
            const nsv = remapValIdInVal(sv, canonBackMap, null);
            if (nsv !== sv) cur = D.setReg(cur, sr, nsv);
          }
        }
        if (origDynIdx) {
          const ndi = remapVidDynIdx(origDynIdx);
          if (ndi !== cur.dynIdx) cur = Object.freeze(Object.assign({}, cur, { dynIdx: ndi }));
        }
        return cur;
      };
      const vPatch = {};
      let vChanged = false;
      const nvRet = remapValIdInVal(calleeResult.returnValue, canonBackMap, null);
      if (nvRet !== calleeResult.returnValue) { vPatch.returnValue = nvRet; vChanged = true; }
      if (calleeResult.thrownValue) {
        const nvThr = remapValIdInVal(calleeResult.thrownValue, canonBackMap, null);
        if (nvThr !== calleeResult.thrownValue) { vPatch.thrownValue = nvThr; vChanged = true; }
      }
      const nvWP = remapVidPatchMap(calleeResult.writtenPatch);
      if (nvWP !== calleeResult.writtenPatch) { vPatch.writtenPatch = nvWP; vChanged = true; }
      const nvWFP = remapVidFieldPatchMap(calleeResult.writtenFieldPatch);
      if (nvWFP !== calleeResult.writtenFieldPatch) { vPatch.writtenFieldPatch = nvWFP; vChanged = true; }
      const nvTP = remapVidPatchMap(calleeResult.thrownPatch);
      if (nvTP !== calleeResult.thrownPatch) { vPatch.thrownPatch = nvTP; vChanged = true; }
      const nvTFP = remapVidFieldPatchMap(calleeResult.thrownFieldPatch);
      if (nvTFP !== calleeResult.thrownFieldPatch) { vPatch.thrownFieldPatch = nvTFP; vChanged = true; }
      if (calleeResult.exitHeap && !calleeResult.heapClean) {
        const nvEH = remapVidHeap(calleeResult.exitHeap, calleeResult.writtenHeapKeys);
        if (nvEH !== calleeResult.exitHeap) { vPatch.exitHeap = nvEH; vChanged = true; }
      }
      if (calleeResult.exitState) {
        const nvES = remapVidExitState(calleeResult.exitState, !calleeResult.heapClean);
        if (nvES !== calleeResult.exitState) { vPatch.exitState = nvES; vChanged = true; }
      }
      if (calleeResult.thrownHeap) {
        const nvTH = remapVidHeap(calleeResult.thrownHeap, null);
        if (nvTH !== calleeResult.thrownHeap) { vPatch.thrownHeap = nvTH; vChanged = true; }
      }
      if (calleeResult.thrownState && calleeResult.thrownState.heap) {
        const nvTSH = remapVidHeap(calleeResult.thrownState.heap, null);
        if (nvTSH !== calleeResult.thrownState.heap) { vPatch.thrownState = D.withHeap(calleeResult.thrownState, nvTSH); vChanged = true; }
      }
      if (Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.length > 0) {
        let nvSplits = null;
        for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
          const sb = calleeResult.splitSummaries[bi];
          if (!sb) continue;
          const nv = remapValIdInVal(sb.value, canonBackMap, null);
          const nsp = remapVidPatchMap(sb.writtenPatch);
          const nsfp = remapVidFieldPatchMap(sb.writtenFieldPatch);
          const nsh = sb.heap ? remapVidHeap(sb.heap, null) : sb.heap;
          const np0 = sb.param0 ? remapValIdInVal(sb.param0, canonBackMap, null) : sb.param0;
          let npn = sb.paramNarrowings;
          if (Array.isArray(sb.paramNarrowings) && sb.paramNarrowings.length > 0) {
            let nextPN = null;
            for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
              const pn = sb.paramNarrowings[ni];
              const nnv = pn && pn.val ? remapValIdInVal(pn.val, canonBackMap, null) : pn && pn.val;
              if (pn && nnv !== pn.val) {
                if (!nextPN) nextPN = sb.paramNarrowings.slice();
                nextPN[ni] = { pi: pn.pi, val: nnv };
              }
            }
            if (nextPN) npn = nextPN;
          }
          if (nv !== sb.value || nsp !== sb.writtenPatch || nsfp !== sb.writtenFieldPatch ||
              nsh !== sb.heap || np0 !== sb.param0 || npn !== sb.paramNarrowings) {
            if (!nvSplits) nvSplits = calleeResult.splitSummaries.slice();
            nvSplits[bi] = Object.assign({}, sb, {
              value: nv,
              writtenPatch: nsp,
              writtenFieldPatch: nsfp,
              heap: nsh,
              param0: np0,
              paramNarrowings: npn,
            });
          }
        }
        if (nvSplits) { vPatch.splitSummaries = nvSplits; vChanged = true; }
      }
      if (Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length > 0) {
        let nvEvs = null;
        for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
          const ev = calleeResult.exitVariants[vi];
          if (!ev) continue;
          const nev = remapVidExitState(ev, !calleeResult.heapClean);
          if (nev !== ev) {
            if (!nvEvs) nvEvs = calleeResult.exitVariants.slice();
            nvEvs[vi] = nev;
          }
        }
        if (nvEvs) { vPatch.exitVariants = nvEvs; vChanged = true; }
      }
      if (Array.isArray(calleeResult.exitVariantReturns) && calleeResult.exitVariantReturns.length > 0) {
        let nvEvR = null;
        for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
          const rv = calleeResult.exitVariantReturns[vi];
          const nrv = remapValIdInVal(rv, canonBackMap, null);
          if (nrv !== rv) {
            if (!nvEvR) nvEvR = calleeResult.exitVariantReturns.slice();
            nvEvR[vi] = nrv;
          }
        }
        if (nvEvR) { vPatch.exitVariantReturns = nvEvR; vChanged = true; }
      }
      if (vChanged) {
        calleeResult = Object.assign({}, calleeResult, vPatch);
      }
    }
    if (calleeResult && !calleeResult.heapClean) {
      if (isFpHit && (calleeResult.writtenPatch || calleeResult.writtenFieldPatch || calleeResult.deletedKeys)) {
        let patchedHeap = state.heap;
        const writtenKeys = state.dynIdx ? new Set() : null;
        if (calleeResult.writtenPatch && calleeResult.writtenPatch.size > 0) {
          patchedHeap = D.overlayMergeMap(patchedHeap, calleeResult.writtenPatch);
          if (writtenKeys) {
            for (const wk of calleeResult.writtenPatch.keys()) writtenKeys.add(wk);
          }
        }
        if (calleeResult.writtenFieldPatch && calleeResult.writtenFieldPatch.size > 0) {
          patchedHeap = applyFieldDeltaMapToHeap(patchedHeap, calleeResult.writtenFieldPatch);
          if (writtenKeys) {
            for (const wk of calleeResult.writtenFieldPatch.keys()) writtenKeys.add(wk);
          }
        }
        if (calleeResult.deletedKeys) {
          for (let di = 0; di < calleeResult.deletedKeys.length; di++) {
            const dk = calleeResult.deletedKeys[di];
            patchedHeap = D.overlayDelete(patchedHeap, dk);
            if (writtenKeys) writtenKeys.add(dk);
          }
        }
        const nextDyn = state.dynIdx
          ? D.invalidateDynIdxForHeap(state.dynIdx, state.heap, patchedHeap, writtenKeys)
          : null;
        if (patchedHeap !== state.heap || nextDyn !== state.dynIdx) {
          state = D.deriveState(state, { heap: patchedHeap, dynIdx: nextDyn });
        }
      } else {
        const calleeExitHeap = calleeResult.exitHeap || (calleeResult.exitState && calleeResult.exitState.heap) || null;
        if (calleeExitHeap && !isEmptyOverlayOver(calleeExitHeap, state.heap)) {
          const nextHeap = parentReadLog !== undefined
            ? D.overlayWithReadLog(calleeExitHeap, parentReadLog)
            : calleeExitHeap;
          let nextDyn = state.dynIdx;
          if (nextDyn) {
            const writtenKeys = calleeResult.writtenHeapKeys
              ? new Set(calleeResult.writtenHeapKeys)
              : D.overlaysDelta(state.heap, calleeExitHeap).keys;
            nextDyn = D.invalidateDynIdxForHeap(nextDyn, state.heap, nextHeap, writtenKeys);
          }
          state = nextDyn !== state.dynIdx
            ? D.deriveState(state, { heap: nextHeap, dynIdx: nextDyn })
            : D.withHeap(state, nextHeap);
        }
      }
    }
    if (cacheHit && calleeResult) {
      if (existingRecRoot && existingRecRoot.recFixpoint) {
        const effRf = resolveEffectiveHeadRf(existingRecRoot.recFixpoint);
        const targetObs = (effRf && effRf !== existingRecRoot.recFixpoint)
          ? getOrCreateSccObs(effRf, existingRecRoot.recFixpoint.delegatedMemberKey || recMemberKey)
          : (effRf && effRf.obs);
        if (effRf && targetObs) {
          recordRecPassObservation(
            targetObs,
            D.overlayWithoutReadLog(preCallHeap),
            D.overlayWithoutReadLog(state.heap),
            thisValue, effectiveArgs, calleeResult.returnValue,
            !!calleeResult.alwaysThrows, ctx.typeDB
          );
          effRf.obsCount = (effRf.obsCount || 0) + 1;
        }
      } else if (enclosingSccHead) {
        const effRf = resolveEffectiveHeadRf(enclosingSccHead);
        if (effRf) {
          recordRecPassObservation(
            getOrCreateSccObs(effRf, recMemberKey),
            D.overlayWithoutReadLog(preCallHeap),
            D.overlayWithoutReadLog(state.heap),
            thisValue, effectiveArgs, calleeResult.returnValue,
            !!calleeResult.alwaysThrows, ctx.typeDB
          );
          effRf.obsCount = (effRf.obsCount || 0) + 1;
        }
      }
    }
    let reboundExitDyn = null;
    const rawExitDyn = calleeResult && (
      (calleeResult.exitState && calleeResult.exitState.dynIdx) ||
      calleeResult.exitDynIdx || null
    );
    if (!calleeFn.isAsync && !calleeFn.isGenerator && calleeResult && !calleeResult.alwaysThrows && rawExitDyn) {
      const exitDyn = rebindDynIdx(rawExitDyn, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn);
      if (exitDyn && exitDyn.length > 0) {
        reboundExitDyn = exitDyn;
        for (let di = 0; di < exitDyn.length; di++) {
          state = D.setDynIdx(state, exitDyn[di].key, exitDyn[di].entry);
        }
      }
    }
    // Persist final values of any lexical slots in `calleeFn` that are captured
    // by inner closures, so closures that escape `calleeFn` (UMD/IIFE factories,
    // hoisted functions capturing later declarations, or reassigned bindings)
    // observe the live post-initialization lexical environment on `state.heap`.
    if (calleeResult && calleeResult.envSnapshot) {
      const existingEnv = D.overlayGet(state.heap, calleeEnvCellId);
      const envFields = existingEnv && existingEnv.fields
        ? Object.assign(Object.create(null), existingEnv.fields)
        : Object.create(null);
      for (const sk in calleeResult.envSnapshot) {
        const v = calleeResult.envSnapshot[sk];
        envFields[sk] = envFields[sk] ? D.join(envFields[sk], v) : v;
      }
      const envCell = Object.freeze({
        kind: 'Env',
        fields: Object.freeze(envFields),
        typeName: null,
        origin: loc,
      });
      state = writeHeapCell(state, calleeEnvCellId, envCell);
    }
    const normalPostState = ((hasStrongerExitPath || hasParamSanPostCond || hasParamTruthPostCond || mayHaveThrownHeap) && !callerWantsExitSplits) ? D.freezeState(state) : null;
    // Merge only cells/fields that were actually created or modified along the
    // callee's throw path (relative to `preCallHeap`) so thrown error objects
    // and pre-throw mutations stay visible to enclosing `catch` blocks without
    // reverting strong updates performed along the callee's normal return path.
    // Track `hasThrownHeapWeakening` whenever this merge modifies an existing
    // cell in `normalPostState.heap` so synchronous callers receive a clean
    // normal/throw split rather than letting throw-path state weaken the
    // normal return heap (ECMA-262 §6.2.4 Completion Record separation).
    let hasThrownHeapWeakening = false;
    if (calleeResult && isFpHit && ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
        (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0))) {
      let heapUpdates = null;
      if (calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
        for (const [k, tc] of calleeResult.thrownPatch) {
          if (!tc) continue;
          const pc = D.overlayGet(preCallHeap, k);
          if (tc === pc) continue;
          const sc = D.overlayGet(state.heap, k);
          if (tc === sc) continue;
          if (!pc || !sc) {
            const merged = sc ? D.joinObject(sc, tc) : tc;
            if (merged !== sc) {
              if (sc) hasThrownHeapWeakening = true;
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
            hasThrownHeapWeakening = true;
            const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
            if (!heapUpdates) heapUpdates = new Map();
            heapUpdates.set(k, updated);
          }
        }
      }
      if (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) {
        for (const [k, delta] of calleeResult.thrownFieldPatch) {
          const sc = D.overlayGetRaw(state.heap, k);
          if (!sc) continue;
          const res = D.applyThrownFieldDeltaPatch(sc, delta, ctx.typeDB);
          if (res.weakened) {
            hasThrownHeapWeakening = true;
            if (!heapUpdates) heapUpdates = new Map();
            heapUpdates.set(k, res.cell);
          }
        }
      }
      if (heapUpdates) state = D.withHeap(state, D.overlayMergeMap(state.heap, heapUpdates));
    } else if (calleeResult && calleeResult.thrownHeap &&
        calleeResult.thrownHeap !== state.heap &&
        !isEmptyOverlayOver(calleeResult.thrownHeap, preCallHeap)) {
      const tDelta = D.overlaysDelta(calleeResult.thrownHeap, preCallHeap);
      let heapUpdates = null;
      for (const k of tDelta.keys) {
        const tc = D.overlayGet(calleeResult.thrownHeap, k);
        if (!tc) continue;
        const pc = D.overlayGet(preCallHeap, k);
        if (tc === pc) continue;
        const sc = D.overlayGet(state.heap, k);
        if (tc === sc) continue;
        if (!pc || !sc) {
          const merged = sc ? D.joinObject(sc, tc) : tc;
          if (merged !== sc) {
            if (sc) hasThrownHeapWeakening = true;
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
          hasThrownHeapWeakening = true;
          const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
          if (!heapUpdates) heapUpdates = new Map();
          heapUpdates.set(k, updated);
        }
      }
      if (heapUpdates) state = D.withHeap(state, D.overlayMergeMap(state.heap, heapUpdates));
    }

    // Generator functions return an iterable Generator object carrying all
    // yielded (and `yield*`-delegated) values, its exact step cursor, and its
    // return value; `ctx._generatorMeta` retains invocation context so two-way
    // `gen.next(arg)` / `gen.throw(err)` can re-walk with consumer-supplied values.
    if (calleeFn.isGenerator) {
      let genRet = (calleeResult && calleeResult.returnValue) || null;
      if (!genRet && calleeFn.returns && calleeFn.returns.length > 0 && calleeResult && calleeResult.exitState) {
        for (const retReg of calleeFn.returns) {
          const v = D.getReg(calleeResult.exitState, retReg);
          if (v) genRet = genRet ? D.join(genRet, v) : v;
        }
      }
      const genId = siteObjId(ctx, state, instr, 'gen');
      const gEntries = Object.create(null);
      const items = genYieldBag ? genYieldBag.items : [];
      for (let i = 0; i < items.length; i++) {
        gEntries[String(i)] = items[i];
      }
      const gMeta = Object.create(null);
      gMeta.genCursor = D.concrete(0, 'number', loc);
      if (genRet && genRet.kind !== D.V.BOTTOM) gMeta.genReturn = genRet;
      // The body runs when the generator is CONSUMED, so what it throws
      // surfaces at `next()` / `for…of` / spread, not at this call.
      const genThrown = calleeResult && calleeResult.thrownValue;
      if (genThrown && genThrown.kind !== D.V.BOTTOM) gMeta.genThrown = genThrown;
      if (genYieldBag && !genYieldBag.exact) {
        gMeta.widened = D.concrete(true, 'boolean', loc);
      }
      const genCellObj = {
        kind: 'Generator',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze(gMeta),
        typeName: 'Generator',
        origin: loc,
      };
      if (items.length > 0) genCellObj.entries = Object.freeze(gEntries);
      state = writeHeapCell(state, genId, Object.freeze(genCellObj));
      if (!ctx._generatorMeta) ctx._generatorMeta = new Map();
      ctx._generatorMeta.set(genId, {
        callee: calleeVariant,
        calleeFn,
        thisValue: thisValue || D.concrete(undefined, undefined, loc),
        args: effectiveArgs ? effectiveArgs.slice() : [],
        nextArg: null,
        throwArg: null,
        loc,
      });
      return { state, value: D.objectRef(genId, 'Generator', loc) };
    }

    // Pull the return value from the callee's exit state.
    // `fn.returns` is the list of registers that flow into
    // explicit `return` statements; their values from the
    // exit state are joined to produce the call's result.
    // If the function has no explicit returns (only the
    // implicit `return undefined`), fn.returns may be empty
    // or contain the synthesized undef register — either way,
    // we fall back to `undefined`.
    let returnValue = (calleeResult && calleeResult.returnValue) || null;
    if (cacheHit && returnValue && ((returnValue.labels && returnValue.labels.size > 0) ||
        (returnValue.assumptionIds && returnValue.assumptionIds.length > 0))) {
      // Preserve caller-side assumptionIds carried by arguments/`this` that were
      // excluded from `cacheArgsFp` so assumption provenance chains stay sound.
      const extraIds = [];
      const seenRetIds = new Set(returnValue.assumptionIds || []);
      const scanValIds = (v) => {
        if (!v) return;
        if (v.assumptionIds) {
          for (let i = 0; i < v.assumptionIds.length; i++) {
            const id = v.assumptionIds[i];
            if (!seenRetIds.has(id)) { seenRetIds.add(id); extraIds.push(id); }
          }
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) scanValIds(v.variants[vi]);
        }
      };
      if (thisValue) scanValIds(thisValue);
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) scanValIds(effectiveArgs[ai]);
      }
      if (extraIds.length > 0) {
        returnValue = D.withAssumptionIds(returnValue, (returnValue.assumptionIds || []).concat(extraIds));
      }
    }
    if (!returnValue && calleeFn.returns && calleeFn.returns.length > 0 && calleeResult.exitState) {
      for (const retReg of calleeFn.returns) {
        const v = D.getReg(calleeResult.exitState, retReg);
        if (v) {
          returnValue = returnValue ? D.join(returnValue, v) : v;
        }
      }
    }
    const thrownValue = (calleeResult && calleeResult.thrownValue) || null;
    const alwaysThrows = !!(calleeResult && calleeResult.alwaysThrows);
    const calleeMayThrow = !!(calleeResult && calleeResult.mayThrow);
    // An async function returns a Promise: `resolutionValue` carries what
    // the body returned and `rejectionValue` carries any uncaught `throw`.
    // A synchronous function propagates its uncaught `thrownValue` into
    // `state.throws.pending` so an enclosing try/catch handler binds it.
    if (calleeFn.isAsync && (returnValue || thrownValue)) {
      const adopted = (!alwaysThrows && !thrownValue)
        ? await promiseResolvedWith(ctx, state, instr, returnValue, loc, 'athn')
        : null;
      if (adopted) {
        state = adopted.state;
        returnValue = adopted.value;
      } else {
        returnValue = wrapPromiseValue(alwaysThrows ? null : returnValue, loc, thrownValue);
      }
    } else if (!calleeFn.isAsync && alwaysThrows && thrownValue && thrownValue.kind !== D.V.BOTTOM) {
      state = markDefiniteThrow(ctx, state, thrownValue, loc);
    } else if (!calleeFn.isAsync && thrownValue && thrownValue.kind !== D.V.BOTTOM) {
      state = D.addPendingThrown(state, thrownValue);
    } else if (!calleeFn.isAsync && calleeMayThrow) {
      state = markMayThrow(state);
    }
    if (!returnValue) {
      returnValue = D.concrete(undefined, undefined, loc);
    }
    markEscapedArgsValue(ctx, returnValue, true);
    if (thrownValue) markEscapedArgsValue(ctx, thrownValue, true);
    return await buildCallReturn({
      getCapturedSlotKeySet, isEmptyOverlayOver, markEscapedArgsValue, markMayThrow, writeHeapCell, applyFieldDeltaMapToHeap, cacheHit, calleeEnvCellId, calleeExitPath, calleeFn, calleeMayThrow, calleeResult, calleeThisDynKey, calleeThrownPath, callerFn, callerPath, callerThisArgReg, callerThisDynKey, callerWantsExitSplits, ctx, effectiveArgs, hasParamCallabilitySplit, hasParamSanPostCond, hasParamTruthPostCond, hasStrongerExitPath, hasThrownHeapWeakening, instr, isFpHit, loc, normalPostState, paramAddedSan, paramToCallerDyn, paramTruth, paramTruthArgMap, parentBranchTestSyms, parentReadLog, preCallHeap, preCallState, rebindDynIdx, reboundExitDyn, returnValue, splitChangedParamIndices, splitDiscPropPairs, state, thisObjIdForDyn, thisValue, thrownValue
    });
  }

  // Invoke a dynamic callee Value (used by Function.prototype.call/apply,
  // Array higher-order methods, Promise.then chaining, and Disjunct
  // callee fan-out). Returns `{ state, value }`.
  async function invokeCalleeValue(ctx, state, instr, calleeVal, thisVal, args, loc, callOpts) {
    const unwrapped = unwrapPromiseValue(calleeVal);
    if (!unwrapped || unwrapped.kind === D.V.BOTTOM) {
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    if (unwrapped.kind === D.V.DISJUNCT) {
      state = D.freezeState(state);
      // ECMA-262 §13.3.6.1 polymorphic method dispatch (`recv.m(...)`): when both
      // `thisVal` and `calleeVal` are Disjuncts at a direct method call site,
      // pair each callee variant with only the receiver variant(s) whose
      // `instr.methodName` lookup actually produces that callee (e.g.
      // `ListCache.prototype.get` runs with `ListCache`, `MapCache.prototype.get`
      // runs with `MapCache`), falling back to full `thisVal` for any Proxy,
      // getter, Opaque receiver, or unmatched callee so soundness is preserved
      // even if argument evaluation mutated the property.
      let pairedThisList = null;
      if (instr && typeof instr.methodName === 'string' && instr.thisArg != null &&
          thisVal && thisVal.kind === D.V.DISJUNCT && Array.isArray(thisVal.variants) &&
          thisVal.variants.length > 1) {
        const mName = instr.methodName;
        const propHasGetterOrProxy = (tv) => {
          if (!tv || tv.kind !== D.V.OBJECT || !tv.objId || !state.heap) return true;
          const seenP = new Set();
          const work = [tv.objId];
          while (work.length > 0) {
            const pid = work.pop();
            if (!pid || seenP.has(pid)) continue;
            seenP.add(pid);
            const c = D.overlayGet(state.heap, pid);
            if (!c) continue;
            if (c.kind === 'Proxy' || c.protoUnknown) return true;
            if (c.getters && Object.prototype.hasOwnProperty.call(c.getters, mName)) return true;
            const ps = D.cellProtoIds(c);
            for (let pi = 0; pi < ps.length; pi++) work.push(ps[pi]);
          }
          return false;
        };
        const tvProps = thisVal.variants.map((tv) => {
          if (propHasGetterOrProxy(tv)) return null;
          const pv = propLookupForVariant(ctx, state, tv, { propName: mName }, loc);
          return pv && pv.kind !== D.V.BOTTOM ? D.disjunctVariants(pv) : [];
        });
        const calleeMatchesProp = (cv, pvs) => {
          if (!pvs) return true; // Proxy / getter / Opaque receiver: conservatively matches all callees
          const ck = D.variantKey(cv);
          for (let pi = 0; pi < pvs.length; pi++) {
            const pv = pvs[pi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (D.variantKey(pv) === ck) return true;
            if (cv.kind === D.V.CLOSURE && pv.kind === D.V.CLOSURE && cv.functionId === pv.functionId) return true;
            if (cv.kind === D.V.BOUND_METHOD && pv.kind === D.V.BOUND_METHOD &&
                cv.ownerType === pv.ownerType && cv.methodName === pv.methodName) return true;
            if (pv.kind === D.V.OPAQUE && !pv.typeName && !pv.jsonDecoded) return true;
          }
          return false;
        };
        pairedThisList = unwrapped.variants.map((cv) => {
          const matched = [];
          for (let ti = 0; ti < thisVal.variants.length; ti++) {
            if (calleeMatchesProp(cv, tvProps[ti])) matched.push(thisVal.variants[ti]);
          }
          if (matched.length === 0 || matched.length === thisVal.variants.length) return thisVal;
          return matched.length === 1 ? matched[0] : D.disjunct(matched, thisVal.provenance);
        });
      }
      const savedInstrThrew = ctx._instrThrew;
      let outState = null;
      let outVal = null;
      let allThrew = unwrapped.variants.length > 0;
      let anyThrew = false;
      for (let vi = 0; vi < unwrapped.variants.length; vi++) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          outVal = D.top(loc);
          allThrew = false;
          break;
        }
        const variant = unwrapped.variants[vi];
        const variantThis = pairedThisList ? pairedThisList[vi] : thisVal;
        ctx._instrThrew = false;
        const r = await invokeCalleeValue(ctx, state, instr, variant, variantThis, args, loc, callOpts);
        const vDefThrew = !!(ctx._instrThrew || D.isDefiniteThrow(r.state));
        if (vDefThrew) anyThrew = true;
        else allThrew = false;
        outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
        if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
      }
      ctx._instrThrew = allThrew ? true : savedInstrThrew;
      if (anyThrew && !allThrew && outState) {
        outState = D.setDefiniteThrow(outState, false);
        outState = D.setMayThrow(outState, true);
      }
      return {
        state: outState || state,
        value: allThrew ? D.bottom() : (outVal || D.concrete(undefined, undefined, loc)),
      };
    }
    const bound = unwrapBoundCall(unwrapped, thisVal, args);
    const effCallee = bound.callee;
    const effThis = bound.thisValue;
    const effArgs = bound.args;
    const fwdCallOpts = (callOpts && effArgs.length === args.length) ? callOpts : null;
    if (effCallee && effCallee._proxyRevokeTarget) {
      state = writeHeapMeta(state, effCallee._proxyRevokeTarget, 'revoked', D.concrete(true, 'boolean', loc));
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    if (effCallee && effCallee.kind === D.V.OBJECT && effCallee.objId) {
      const pCell = D.overlayGet(state.heap, effCallee.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, effCallee, 'apply');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (chain.revoked) state = markMayThrow(state);
        state = D.freezeState(state);
        const savedInstrThrew = ctx._instrThrew;
        let outState = null;
        let outVal = null;
        const totalBranches = chain.traps.length + chain.targets.length;
        let allThrew = totalBranches > 0;
        let anyThrew = false;
        for (const tr of chain.traps) {
          ctx._instrThrew = false;
          const argArr = allocArrayFromValues(ctx, state, instr, 'pa', effArgs, effArgs.length, loc);
          const r = await invokeCalleeValue(
            ctx, argArr.state, instr, tr.trap, tr.handler,
            [tr.target, effThis || D.concrete(undefined, undefined, loc), argArr.ref], loc
          );
          const vDefThrew = !!(ctx._instrThrew || D.isDefiniteThrow(r.state));
          if (vDefThrew) anyThrew = true;
          else allThrew = false;
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        for (const tgt of chain.targets) {
          ctx._instrThrew = false;
          const r = await invokeCalleeValue(ctx, state, instr, tgt, effThis, effArgs, loc);
          const vDefThrew = !!(ctx._instrThrew || D.isDefiniteThrow(r.state));
          if (vDefThrew) anyThrew = true;
          else allThrew = false;
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        ctx._instrThrew = allThrew ? true : savedInstrThrew;
        if (outState) {
          if (anyThrew && !allThrew) {
            outState = D.setDefiniteThrow(outState, false);
            outState = D.setMayThrow(outState, true);
          }
          return { state: outState, value: allThrew ? D.bottom() : (outVal || D.concrete(undefined, undefined, loc)) };
        }
        const reached = collectReachableHeapTaint(state, effArgs);
        return { state, value: D.opaque(reached.chainIds, null, loc, reached.labels) };
      }
    }
    if (effCallee && (effCallee._promiseResolveToken || effCallee._promiseRejectToken) && ctx._promiseResolveBoxes) {
      const isReject = !effCallee._promiseResolveToken;
      const box = ctx._promiseResolveBoxes.get(effCallee._promiseResolveToken || effCallee._promiseRejectToken);
      if (box) {
        state = await settlePromiseBox(ctx, state, instr, box, isReject,
          effArgs[0] || D.concrete(undefined, undefined, loc), loc);
      }
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    // ECMA-262 §20.2.3: calling Function.prototype accepts any arguments and returns undefined.
    if (effCallee && effCallee.kind === D.V.OBJECT && effCallee.objId === 'builtin:Function.prototype') {
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    const synthThisReg = (instr && instr.methodName === 'call' &&
      Array.isArray(instr.args) && instr.args.length >= 1 &&
      !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
      !(instr.spreadAt && instr.spreadAt.length > 0) &&
      instr.args[0] != null && D.getReg(state, instr.args[0]) === effThis)
      ? instr.args[0]
      : null;
    const syntheticInstr = {
      _id: instr._id,
      calleeName: null,
      methodName: (effCallee && effCallee.kind === D.V.BOUND_METHOD) ? effCallee.methodName : null,
      thisArg: synthThisReg,
      args: [],
      spreadAt: null,
    };
    maybeEmitSinkFlowForCall(ctx, syntheticInstr, effThis, effArgs, loc, effCallee, false);

    if (effCallee && effCallee.kind === D.V.CLOSURE && effCallee.functionId) {
      const fn = getFunctionById(ctx.module, effCallee.functionId);
      if (fn && fn.cfg) {
        return await invokeUserFunction(ctx, state, instr, effCallee, fn, effThis, effArgs, loc, fwdCallOpts);
      }
    }
    // Detached Object.prototype.toString / hasOwnProperty, Function.prototype.toString,
    // Array.prototype.*, and TypeDB static namespace methods (`Object.getPrototypeOf`, `Array.isArray`, ...).
    if (effCallee && effCallee.kind === D.V.BOUND_METHOD) {
      const bmRes = await dispatchBuiltinBoundMethod(ctx, state, syntheticInstr, effCallee, effThis, effArgs, loc);
      if (bmRes) {
        if (bmRes.threw) {
          const nextSt = markDefiniteThrow(
            ctx, bmRes.state, bmRes.thrownValue || D.opaque([], 'TypeError', loc), loc
          );
          return { state: nextSt, value: D.bottom() };
        }
        let nextSt = bmRes.state;
        if (bmRes.mayThrow) nextSt = markMayThrow(nextSt);
        if (bmRes.splitOutputs && bmRes.splitOutputs.length >= 2) {
          return { state: nextSt, value: bmRes.value, splitOutputs: bmRes.splitOutputs };
        }
        return { state: nextSt, value: bmRes.value };
      }
    }
    if (effCallee && TDB.builtinNameOf(ctx.typeDB, effCallee)) {
      const gRes = await applyBuiltinMethodCall(ctx, state, syntheticInstr, effThis, effArgs, loc, effCallee);
      if (gRes) {
        if (gRes.threw) {
          const nextSt = markDefiniteThrow(
            ctx, gRes.state, gRes.thrownValue || D.opaque([], 'TypeError', loc), loc
          );
          return { state: nextSt, value: D.bottom() };
        }
        let nextSt = gRes.state;
        if (gRes.mayThrow) nextSt = markMayThrow(nextSt);
        return { state: nextSt, value: gRes.value };
      }
    }
    const tdbRes = resolveCallReturnViaDB(ctx, state, syntheticInstr, effThis, effArgs, loc, effCallee, false);
    if (tdbRes) {
      // A TypeDB-described method reached indirectly
      // (`[].forEach.call(nodeList, fn)`, `el.addEventListener.call(el, …)`)
      // invokes / registers its callback arguments just as a direct call does.
      if (effCallee && effCallee.kind === D.V.BOUND_METHOD && syntheticInstr.methodName) {
        await walkCallbackArgs(ctx, state, syntheticInstr, effThis, effArgs, loc, effCallee);
      }
      const nextState = applyCallWrites(ctx, state, effThis, effArgs, tdbRes.desc, loc);
      return { state: nextState, value: tdbRes.value };
    }
    if (isDefinitelyNotCallable(ctx, state, syntheticInstr, effCallee, effThis)) {
      const nextState = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state: nextState, value: D.bottom() };
    }
    const reached = collectReachableHeapTaint(state, effThis ? [effThis, ...effArgs] : effArgs);
    // A callee value the analysis cannot see into, invoked indirectly
    // (`f.call(x, v)`, a stored callback): same contract as a direct
    // unresolved call.
    const chain = reached.chainIds.slice();
    const isUnknownCallable = !!(effCallee && (effCallee.kind === D.V.TOP ||
      (effCallee.kind === D.V.OPAQUE && !effCallee.unknownMemberOf &&
       (!effCallee.typeName || effCallee.typeName === 'Function' || effCallee.typeName === 'Object'))));
    if (isUnknownCallable) {
      if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'CALL_INDIRECT', effCallee);
      const a = ctx.assumptions.raise(
        REASONS.OPAQUE_CALL,
        'indirect call to an unresolved or unanalysed callee — return value conservatively inherits all argument labels',
        loc,
        { chain: chain.length > 0 ? chain : undefined }
      );
      chain.push(a.id);
      for (let ai = 0; ai < effArgs.length; ai++) {
        const av = effArgs[ai];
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
      recordCallTaintEscapes(ctx, state, syntheticInstr, loc, effCallee, effThis, effArgs,
        unresolvedCalleeReason(ctx, effCallee), a.id);
      const argPool = effThis ? [effThis, ...effArgs] : effArgs;
      state = applyOpaqueCallArgEffects(ctx, state, argPool, a.id, loc);
    }
    let retVal = D.opaque(chain, null, loc, reached.labels);
    if (effCallee && effCallee.kind === D.V.OPAQUE && effCallee.jsonOrProto &&
        !(ctx && ctx._opaqueJsonOrProtoMutated) &&
        (!effThis || valueStaysInJsonClosure(state, effThis, true)) &&
        effArgs.every(av => valueStaysInJsonClosure(state, av, true)) &&
        protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)) {
      retVal = Object.freeze(Object.assign({}, retVal, { jsonOrProto: true }));
    }
    return { state, value: retVal };
  }





  return {
    channelKeyForTarget,
    resolveCallableTargets,
    registerChannelListener,
    maybeRegisterOnEventHandler,
    walkCallbackArgs,
    defaultEventTypeFor,
    resolveCaptureValue,
    buildMergedLiveSlots,
    readLiveSlotFrame,
    registerCallable,
    registerEntryPoints,
    entryPointValue,
    entryPointLoc,
    registerEntryCallable,
    registerEntryClass,
    clearThrowRegs,
    walkCallback,
    refineEventParam,
    buildCallbackInitState,
    callbackFirstArg,
    callbackRuntimeArgs,
    walkRegisteredCallback,
    buildArgsFingerprint,
    heapIdentityTag,
    isEmptyOverlayOver,
    resolveUserFunctionByName,
    unwrapBoundCall,
    wrapPromiseValue,
    promiseBoxFor,
    promiseResolverValues,
    withPromiseBox,
    derivedPromiseBox,
    linkPromisePassThrough,
    userThenOf,
    promiseResolvedWith,
    settlePromiseBox,
    promiseBoxFingerprint,
    noteAwaitRead,
    hasStaleAwaitReads,
    promiseBoxRoots,
    invokeAccessor,
    invokeUserFunction,
    objectToStringTagSingle,
    objectToStringTag,
    dispatchBuiltinBoundMethod,
    arrayLikeView,
    invokeCalleeValue,
  };
}

module.exports = { createInterproc };
