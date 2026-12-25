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
const { getFunctionById } = require('./primitives.js');
const GEN = require('../generations.js');
const { checkBudget, profilerRecordRecNonCutoff, profilerNeedsMissDetail, profilerRecordOpaqueCall } = require('../pipeline/context.js');
const {
  computeStaticUsedParams,
  isFiniteTableDispatchKey,
  valueHasLiveEpochRefinedProps,
  valueFlowMetaSig,
  valHasKeyOwnerTokens,
  collectValIdsFromVal,
  collectValIdsFromCell,
  remapValIdInVal,
  remapValIdInHeapKeys,
} = require('./interproc/recursion-helpers.js');
const { createPromiseHelpers } = require('./interproc/promises.js');
const { createBuiltinDispatch } = require('./interproc/builtin-dispatch.js');
const { createCallbackHelpers } = require('./interproc/callbacks.js');
const { handleRecursionCutoff } = require('./interproc/recursion-cutoff.js');
const { lookupCallSummary } = require('./interproc/summary-lookup.js');
const { buildCallReturn } = require('./interproc/call-return.js');
const { buildRecursionFrame } = require('./interproc/recursion-frame.js');
const {
  rebindDynIdx,
  projectPathKeyForSyms,
  createStructCanonGetter,
  createAlphaCanonBuilders,
} = require('./interproc/alpha-canon.js');
const { runCalleeWalkAndFixpoint } = require('./interproc/callee-walk.js');
const { replayAndRemapCalleeResult, applyThrownHeapWeakening } = require('./interproc/post-call-remap.js');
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
    implicitCallInstr, applyOpaqueCallArgEffects, allocChildSym, parentScopeFromSym,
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
    if (!heap || !ctx || !ctx.alloc) return '0';
    const idMap = ctx.alloc.heapIdMap;
    const nextId = () => {
      const id = ctx.alloc.nextHeapId || 1;
      ctx.alloc.nextHeapId = id + 1;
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
  // user functions. Walks from `ctx.step.currentFnId` up its `parentId`
  // chain to `module.top`, preventing nested functions inside
  // unrelated scopes from hijacking globals or sibling calls.
  function resolveUserFunctionByName(ctx, name) {
    if (!name || !ctx || !ctx.module || !ctx.module.functions) return null;
    const fns = ctx.module.functions;
    const topId = ctx.module.top ? ctx.module.top.id : null;
    const ancestors = [];
    const seen = new Set();
    let curId = ctx.step.currentFnId != null ? ctx.step.currentFnId : topId;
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
    ctx.epochs.userInvoke = (ctx.epochs.userInvoke || 0) + 1;
    const parentCalledFns = ctx.frame.calleeCalledFns || null;
    const parentRootHeapUsedFns = ctx.frame.ancRootHeapUsedFns || null;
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
    const callerPath = ctx.frame.path || null;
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
      ? (ctx.frame.newTarget || D.concrete(undefined, undefined, loc))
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
        // re-traverse the parent forever! Likewise, keep concrete own keys of
        // a frozen finite dispatch table in `rootHeap` exact (Pigeonhole
        // Principle guarantees finite termination without collapsing module
        // loaders or static dispatch tables).
        if (isScalarWideningCandidate(pa) && isScalarWideningCandidate(ca) && !D.equals(pa, ca) &&
            !isFiniteTableDispatchKey(calleeFn, calleeInit, state, ai, ca, parentRootHeapUsedFns)) {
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
    let finiteTableKey = null;
    if (effArgsForCall && calleeFn.params && calleeFn.params.length > 0) {
      const ftkLimit = Math.min(effArgsForCall.length, calleeFn.params.length);
      for (let ai = 0; ai < ftkLimit; ai++) {
        const av = effArgsForCall[ai];
        if (av && av.kind === D.V.CONCRETE && (typeof av.value === 'number' || typeof av.value === 'string') &&
            isFiniteTableDispatchKey(calleeFn, calleeInit, state, ai, av, parentRootHeapUsedFns, true)) {
          finiteTableKey = String(av.value).replace(/[@#~:]/g, '_');
          break;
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
    if (ctx && ctx.walk.liveValIdCount > 0) {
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
      if (calleeNeedsHeapValId && ctx.walk.valIdBaseHeap && rawInitH && rawInitH !== ctx.walk.valIdBaseHeap) {
        const dk = D.overlaysDelta(ctx.walk.valIdBaseHeap, rawInitH).keys;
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

    const { activeForInKey, argObjIds, enclosingSccHead, existingRecRoot, recFp, recFpParts, recMemberKey, recursionFrame } = buildRecursionFrame({
      buildArgsFingerprintParts, calleeFn, calleeInit, capScalarMap, closureCaptures, collectReachableHeapTaint, ctx, effArgsForCall, finiteTableKey, hasFreshCapScalar, instr, isArgDeadForRec, isRecursive, parentRootHeapUsedFns, prevRecFrame, state, staticUsedParams, thisValue,
    });
    // Exact OO dual of `capScalarMap`: on a recursive method call (`prevRecFrame`)
    // where receiver `this` did not satisfy well-founded decreasing or finite-table
    // progress, widen non-subsumed scalar fields on `this` into finite lattice
    // height so stateful recursion loops (e.g. `this.n++; if (this.n < 1000) return this.go()`)
    // explore exit branches soundly and still cut off cleanly on the next step.
    if (isRecursive && prevRecFrame && !recursionFrame.hasFreshThisProgress &&
        !recursionFrame.hasOpaqueArg && prevRecFrame.thisEntryHeap &&
        recursionFrame.thisEntryHeap && thisValue && thisValue.kind === D.V.OBJECT &&
        thisValue.objId && prevRecFrame.thisVal &&
        prevRecFrame.thisVal.kind === D.V.OBJECT && prevRecFrame.thisVal.objId === thisValue.objId) {
      const thisOid = thisValue.objId;
      const prevCell = D.overlayGetRaw(prevRecFrame.thisEntryHeap, thisOid);
      const curCell = D.overlayGetRaw(calleeInit.heap, thisOid);
      if (prevCell && curCell && prevCell.fields && curCell.fields && curCell.kind !== 'Proxy') {
        let nf = null;
        let widenTag = null;
        for (const fk in curCell.fields) {
          const pv = prevCell.fields[fk];
          const cv = curCell.fields[fk];
          if (!isScalarWideningCandidate(pv) || !isScalarWideningCandidate(cv)) continue;
          if (D.leq(cv, pv, ctx.typeDB)) continue;
          const wv = widenScalarPair(pv, cv);
          if (!D.leq(wv, pv, ctx.typeDB)) {
            if (!nf) nf = Object.assign(Object.create(null), curCell.fields);
            nf[fk] = wv;
            if (!widenTag) widenTag = 'sw:' + fk + ':' + D.valueFingerprint(wv);
          }
        }
        if (nf) {
          calleeInit = writeHeapCell(calleeInit, thisOid, Object.freeze(Object.assign({}, curCell, {
            fields: Object.freeze(nf),
          })));
          recursionFrame.thisEntryHeap = D.overlayFreeze(D.overlayWithoutReadLog(calleeInit.heap));
          recursionFrame.hasFreshThisProgress = true;
          recursionFrame.thisProgressKey = widenTag;
        }
      }
    }
    const csFlags = (parentRootHeapUsedFns || (ctx && ctx.profiler))
      ? { usedRootHeap: false, recordReason: !!(ctx && ctx.profiler), nonCutoffReason: null }
      : null;
    const isStackCutoff = D.callStackContains(state, recursionFrame, csFlags);
    if (csFlags && csFlags.usedRootHeap && parentRootHeapUsedFns) parentRootHeapUsedFns.add(calleeFn.id);
    if (!isStackCutoff && csFlags && csFlags.nonCutoffReason && ctx && ctx.profiler) {
      profilerRecordRecNonCutoff(ctx.profiler, calleeFn, csFlags.nonCutoffReason);
    }
    if (isStackCutoff) {
      // Well-founded rank-1 -> rank-0 partition on recursion cutoff: when a
      // single-argument non-async/non-generator call hits recursion cutoff
      // because its Disjunct mixes heap objects (e.g. a recursive Proxy) with
      // non-heap-object values (e.g. `GlobalObjectCtor`, primitives, opaques),
      // and no ancestor frame of `calleeFn` on the stack had zero heap objects,
      // partition `arg0 = objPart ∪ nonObjPart`: handle `objPart` via the
      // recursion cutoff and evaluate `nonObjPart` cleanly at rank 0 (at most
      // once per stack) so predicate splits narrow away non-matching variants.
      const canSplitCutoffArg0 = !!(
        !calleeFn.isAsync && !calleeFn.isGenerator &&
        !(callOpts && callOpts._splitRecCutoff) &&
        effArgsForCall && effArgsForCall.length === 1 &&
        effArgsForCall[0] && effArgsForCall[0].kind === D.V.DISJUNCT &&
        Array.isArray(effArgsForCall[0].variants) && effArgsForCall[0].variants.length >= 2 &&
        state && state.callStack && state.callStack.every(f =>
          f.funcId !== calleeFn.id || (f.argObjIds && f.argObjIds.size > 0)
        )
      );
      if (canSplitCutoffArg0) {
        const objVars = [];
        const nonObjVars = [];
        for (let vi = 0; vi < effArgsForCall[0].variants.length; vi++) {
          const v = effArgsForCall[0].variants[vi];
          if (!v || v.kind === D.V.BOTTOM) continue;
          if (v.kind === D.V.OBJECT) objVars.push(v);
          else nonObjVars.push(v);
        }
        if (objVars.length > 0 && nonObjVars.length > 0) {
          const objPart = D.disjunct(objVars, effArgsForCall[0].provenance);
          const nonObjPart = D.disjunct(nonObjVars, effArgsForCall[0].provenance);
          const baseSt = D.freezeState(state);
          const arg0Reg = (instr && Array.isArray(instr.args) && instr.args.length === 1 &&
            !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
            instr.args[0] != null && D.getReg(baseSt, instr.args[0]) === effArgsForCall[0])
            ? instr.args[0] : null;
          const rCut = handleRecursionCutoff({
            ctx, state: baseSt, calleeFn, calleeVariant, thisValue,
            effArgsForCall: [objPart], loc,
            argObjIds, existingRecRoot, enclosingSccHead, recMemberKey,
            collectReachableHeapTaint, markMayThrow,
          });
          const preNonObjSt = arg0Reg != null ? D.refineReg(baseSt, arg0Reg, nonObjPart) : baseSt;
          const subOpts = callOpts ? Object.assign({}, callOpts, { _splitRecCutoff: true }) : { _splitRecCutoff: true };
          const rNonObj = await invokeUserFunction(
            ctx, preNonObjSt, instr, calleeVariant, calleeFn, thisValue, [nonObjPart], loc, subOpts
          );
          const cutVal = rCut && rCut.value ? rCut.value : D.bottom();
          const cutSt = rCut && rCut.state ? rCut.state : baseSt;
          const nonObjVal = rNonObj && rNonObj.value ? rNonObj.value : D.bottom();
          const nonObjSt = rNonObj && rNonObj.state ? rNonObj.state : baseSt;
          const joinedVal = (cutVal.kind === D.V.BOTTOM) ? nonObjVal
            : (nonObjVal.kind === D.V.BOTTOM ? cutVal : D.join(cutVal, nonObjVal, ctx.typeDB));
          let joinedSt = (cutVal.kind === D.V.BOTTOM) ? nonObjSt
            : (nonObjVal.kind === D.V.BOTTOM ? cutSt : D.joinStates(cutSt, nonObjSt, ctx.typeDB));
          if (arg0Reg != null && joinedSt !== baseSt) {
            const curA0 = D.getReg(joinedSt, arg0Reg);
            if (curA0 && curA0.kind !== D.V.BOTTOM && curA0 !== effArgsForCall[0]) {
              joinedSt = D.refineReg(joinedSt, arg0Reg, effArgsForCall[0]);
            }
          }
          if (rNonObj && Array.isArray(rNonObj.splitOutputs) && rNonObj.splitOutputs.length >= 2) {
            if (cutVal.kind === D.V.BOTTOM) {
              return { state: joinedSt, value: joinedVal, splitOutputs: rNonObj.splitOutputs };
            }
            const isBoolOnly = (v) => {
              if (!v || v.kind === D.V.BOTTOM) return false;
              const vs = D.disjunctVariants(v);
              return vs.length > 0 && vs.every(x =>
                (x.kind === D.V.CONCRETE && typeof x.value === 'boolean') ||
                (x.kind === D.V.ONE_OF && Array.isArray(x.values) && x.values.length > 0 && x.values.every(b => typeof b === 'boolean')) ||
                (x.kind === D.V.OPAQUE && !(x.typeNames && x.typeNames.size > 1) && x.typeName === 'Boolean')
              );
            };
            const cutHeapClean = isEmptyOverlayOver(
              D.overlayWithoutReadLog(cutSt.heap),
              D.overlayWithoutReadLog(baseSt.heap)
            );
            const cutTruth = D.truthiness(cutVal);
            let hasDefT = false;
            let hasDefF = false;
            for (let si = 0; si < rNonObj.splitOutputs.length; si++) {
              const sv = rNonObj.splitOutputs[si].value;
              const st = D.truthiness(sv);
              if (st === true) hasDefT = true;
              else if (st === false) hasDefF = true;
            }
            if (cutHeapClean && isBoolOnly(cutVal) && !D.isDefiniteThrow(cutSt) &&
                ((cutTruth === true && hasDefT) || (cutTruth === false && hasDefF) || (cutTruth === null && hasDefT && hasDefF))) {
              const cutMayThrow = D.mayThrow(cutSt);
              const cutPending = cutSt.throws && cutSt.throws.pending;
              const mergedSplits = rNonObj.splitOutputs.map((sp) => {
                const spTruth = D.truthiness(sp.value);
                if (cutTruth !== null && spTruth !== cutTruth) return sp;
                let st = sp.state;
                if (arg0Reg != null) {
                  const prevA0 = D.getReg(st, arg0Reg);
                  st = D.refineReg(st, arg0Reg, prevA0 && prevA0.kind !== D.V.BOTTOM ? D.join(prevA0, objPart, ctx.typeDB) : objPart);
                }
                if (cutMayThrow) st = markMayThrow(st);
                if (cutPending && cutPending.kind !== D.V.BOTTOM) st = D.addPendingThrown(st, cutPending, ctx.typeDB);
                const nextP0 = sp.param0 ? D.join(sp.param0, objPart, ctx.typeDB) : null;
                return { state: st, value: sp.value, param0: nextP0 };
              });
              return { state: joinedSt, value: joinedVal, splitOutputs: mergedSplits };
            }
            const cutArmSt = arg0Reg != null ? D.refineReg(cutSt, arg0Reg, objPart) : cutSt;
            const combinedSplits = rNonObj.splitOutputs.concat([{ state: cutArmSt, value: cutVal, param0: objPart }]);
            return { state: joinedSt, value: joinedVal, splitOutputs: combinedSplits };
          }
          return { state: joinedSt, value: joinedVal };
        }
      }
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
      if (ctx.tamper.accessorSlotKeysWildcard) {
        slotFilterKeys = null;
      } else if (ctx.tamper.accessorSlotKeys && ctx.tamper.accessorSlotKeys.size > 0) {
        const combined = new Set(slotFilterKeys);
        for (const sk of ctx.tamper.accessorSlotKeys) combined.add(sk);
        slotFilterKeys = combined;
      }
    }
    const prevLiveSlots = ctx.frame.liveSlots || null;
    const parentSlotReadLog = ctx.frame.slotReadLog || null;
    const callerLiveBindings = (instr && instr.liveBindings) || null;
    const callerFn = (ctx && ctx.module && ctx.step.currentFnId)
      ? getFunctionById(ctx.module, ctx.step.currentFnId)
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
    let heapIndependentInputs = !eff.readsGlobalHeap && !ctx.tamper.builtinProtoTouched &&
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
                const curSeEp = (ctx && ctx.epochs.arrShrink) || 0;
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
    const pathKey = ctx.frame.path ? ctx.frame.path.expr : '';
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
    // `ctx.epochs.mutCount` is strictly the `refinedProps` liveness epoch; include it
    // in `epochKey` only when the call's inputs actually carry live `refinedProps`,
    // so unrelated opaque-property writes elsewhere in the program do not bust
    // every function summary cache. On cache hits whose cached walk bumped
    // `_mutCount`, bump `_mutCount` on replay so caller `refinedProps` stay sound.
    const valHasRefinedProps = (root, entryMutCount) => valueHasLiveEpochRefinedProps(ctx, root, entryMutCount);
    const liveRefPropsFp = (root) => {
      if (!root || !ctx.gens.hasRefinements) return '';
      const parts = [];
      const st = [root];
      const seen = new Set();
      const epMap = ctx.gens.refinementEpoch;
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.refinedProps && GEN.refinementLive(ctx, v.refinedProps)) {
          const ks = Object.keys(v.refinedProps).sort();
          if (ks.length > 0) {
            const pfx = epMap.has(v.refinedProps) ? '*' : '!';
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
    const liveKeyDelFp = (root) => {
      if (!root) return '';
      const vs = D.disjunctVariants(root);
      let has = false;
      let allFresh = true;
      for (let i = 0; i < vs.length; i++) {
        const v = vs[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.keyFresh) {
          has = true;
        } else if ((v.ownKeyOf && v.ownKeyOf.size > 0) || (v.forInOf && v.forInOf.size > 0)) {
          allFresh = false;
        }
      }
      return has ? (allFresh ? 'kf1' : 'kf0') : '';
    };
    const combineInputEpochFp = (root) => {
      const rp = ctx.gens.hasRefinements ? liveRefPropsFp(root) : '';
      const kd = liveKeyDelFp(root);
      if (rp && kd) return rp + '|' + kd;
      return rp || kd;
    };
    let liveRpTag = '';
    let rpThisPart = '';
    let rpArgParts = null;
    let rpCapParts = null;
    {
      const rpParts = [];
      const tRp = noThisSafe ? '' : combineInputEpochFp(thisValue);
      if (tRp) { rpThisPart = 't:' + tRp; rpParts.push(rpThisPart); }
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          const aRp = combineInputEpochFp(effectiveArgs[ai]);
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
          const cRp = combineInputEpochFp(closureCaptures[ci] && closureCaptures[ci].value);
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
    const parentBranchTestSyms = ctx.frame.branchTestSyms || null;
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

    const getStructCanon = createStructCanonGetter({
      cacheArgsFp, calleeFn, calleeInit, closureCaptures, eff, effectiveArgs, elemAliasTag, epochKey, heapIndependentInputs, isArgDeadForRec, pathKey, rawPreCallHeap, recFpParts, thisValue,
    });
    const { buildAlphaCanonFor, getAlphaCanon } = createAlphaCanonBuilders({
      activeForInKey, calleeFn, calleeInit, callerPath, closureCaptures, ctx, effectiveArgs, epochKey, extraArgsTag, heapIndependentInputs, instr, isArgDeadForRec, noThisSafe, pathKey, recFpParts, thisValue,
    });

    let flowInputKeyCache = null;
    const getFlowInputKey = () => {
      if (flowInputKeyCache !== null) return flowInputKeyCache;
      const parts = [
        ctx.frame.handlerContext || '',
        (ctx.step.stateAssumptionIds && ctx.step.stateAssumptionIds.length > 0) ? ctx.step.stateAssumptionIds.join(',') : '',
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
      if (e.exactFlowRollbackEpoch !== (ctx.epochs.recRollback || 0)) return false;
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
      allocChildSym, parentScopeFromSym, callerShadowsLiveSlot, isObjIdDeadGarbage, activeForInKey, baseCacheKey, buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, cacheAllowed, cacheArgsFp, cacheHit, calleeFn, calleeResult, callerFinalSlots, callerLiveBindings, canParamMask, ctx, dynIdxBypassCache, dynIdxBypassDetail, entryDynCellChecks, epochKey, exactFlowOk, extraArgsTag, fpAnyPBaseKey, fpAnyPSiteKey, fpBaseKey, fpSiteKey, getAlphaCanon, getCallerCapturedKeys, getStructCanon, hitAlphaCanon, hitKind, instr, isAlphaHit, isFpHit, isStructHit, loc, matchSlotReadSnap, missDetail, missReason, needDynDetail, needGuardDetail, needHeapDetail, needPassDetail, parentBranchTestSyms, parentCalledFns, parentReadLog, parentRootHeapUsedFns, parentSlotReadLog, pathKey, pathProjOk, preEp, pureAnyPathKey, pureCacheKey, rawPreCallHeap, siteCacheKey, state, trackMiss
    }));

    if ((!calleeFn.params || calleeFn.params.length === 0) &&
        (!effectiveArgs || effectiveArgs.length === 0)) {
      if (!ctx.walk.syncInvokedZeroArgFns) ctx.walk.syncInvokedZeroArgFns = new Set();
      ctx.walk.syncInvokedZeroArgFns.add(calleeFn.id);
    }
    // Functions the analysed code itself calls (see entry points: a
    // function published on the global object is an entry point only
    // while nothing analysed calls it).
    if (!ctx.walk.invokedFns) ctx.walk.invokedFns = new Set();
    ctx.walk.invokedFns.add(calleeFn.id);
    calleeInit = D.pushCallStack(calleeInit, recursionFrame);

    const calleeEnvCellId = currentEnvCellId(calleeInit, calleeFn.id);
    const nextEnvCells = Object.assign(Object.create(null), ctx.frame.envCells || null);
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
      const discardReturn = !!(callOpts && callOpts.discardReturn);
      ({ calleeDeadGcObjIds, calleeInit, calleeResult, calleeShrunkArrLength, calleeStackAllocObjIds, callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit, splitChangedParamIndices, splitDiscPropPairs } = await runCalleeWalkAndFixpoint({
        activeForInKey, baseCacheKey, baseEpochKey, buildAlphaCanonFor, buildMaskedArgsFp, buildMaskedEpochKey, buildMergedLiveSlots, cacheAllowed, cacheArgsFp, callNewTarget, calleeDeadGcObjIds, calleeEnvCellId, calleeFn, calleeInit, calleeResult, calleeSameValPairs, calleeShrunkArrLength, calleeStackAllocObjIds, calleeThisDynKey, callerFinalSlots, callerFn, callerLiveBindings, callerPath, callerShadowsLiveSlot, callerThisArgReg, callerThisDynKey, callerWantsExitSplits, canParamMask, closureCaptures, ctx, discardReturn, dynIdxBypassCache, eff, effectiveArgs, enclosingSccHead, entryCanonToVid, entryDynEntryByKey, entryDynKeys, entryKeyOwnerRel, entryParamSregBindings, epochKey, existingRecRoot, extraArgsTag, fpAnyPBaseKey, fpAnyPSiteKey, fpBaseKey, fpSiteKey, genYieldBag, getAlphaCanon, getAnalyseFunction, getCallerCapturedKeys, getCapturedSlotKeySet, getFlowInputKey, getStructCanon, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, isArgDeadForRec, isEmptyOverlayOver, isRecursive, loc, nextEnvCells, noThisSafe, origCallerEffectiveArgs, paramToCallerDyn, parentBranchTestSyms, parentCalledFns, parentReadLog, parentRootHeapUsedFns, parentSlotReadLog, pathKey, preEp, pureAnyPathKey, pureCacheKey, rawPreCallHeap, readLiveSlotFrame, recFpParts, recMemberKey, recursionFrame, restEntryCell, restEntryObjId, siteCacheKey, slotFilterKeys, splitChangedParamIndices, splitDiscPropPairs, spreadTail, state, staticUsedParams, thisObjIdForDyn, thisValue, valHasRefinedProps, valueHasHeapHandle,
      }));
      if ((calleeResult && calleeResult.sliced) || ctx.step.instrSliced) {
        ctx.step.instrSliced = true;
        return { state, value: D.bottom(), sliced: true };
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
        const curRest = ctx.frame.restEntry || null;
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
    ({ calleeResult, effectiveArgs, state, thisValue } = replayAndRemapCalleeResult({
      applyFieldDeltaMapToHeap, cacheHit, calleeFn, calleeResult, ctx, directArgRegs, effectiveArgs, enclosingSccHead, entryCanonToVid, entryValIdCellKeys, existingRecRoot, isEmptyOverlayOver, isFpHit, origCallerEffectiveArgs, origCallerThisValue, parentReadLog, preCallHeap, rawPreCallHeap, recMemberKey, resolveOwnKeyRefToken, resolveSummaryArrRegToken, state, thisValue,
    }));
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
    ({ hasThrownHeapWeakening, state } = applyThrownHeapWeakening({
      calleeResult, ctx, hasThrownHeapWeakening, isEmptyOverlayOver, isFpHit, preCallHeap, state,
    }));

    // Generator functions return an iterable Generator object carrying all
    // yielded (and `yield*`-delegated) values, its exact step cursor, and its
    // return value; `ctx.walk.generatorMeta` retains invocation context so two-way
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
      if (!ctx.walk.generatorMeta) ctx.walk.generatorMeta = new Map();
      ctx.walk.generatorMeta.set(genId, {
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
      const savedInstrThrew = ctx.step.instrThrew;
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
        ctx.step.instrThrew = false;
        const r = await invokeCalleeValue(ctx, state, instr, variant, variantThis, args, loc, callOpts);
        if (ctx.step.instrSliced || (r && r.sliced)) {
          ctx.step.instrSliced = true;
          ctx.step.instrThrew = savedInstrThrew;
          return { state, value: D.bottom(), sliced: true };
        }
        const vDefThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r.state));
        if (vDefThrew) anyThrew = true;
        else allThrew = false;
        outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
        if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
      }
      ctx.step.instrThrew = allThrew ? true : savedInstrThrew;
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
    const fwdCallOpts = callOpts
      ? (effArgs.length === args.length ? callOpts : (callOpts.discardReturn ? { discardReturn: true } : null))
      : null;
    if (effCallee && effCallee._proxyRevokeTarget) {
      const rPid = effCallee._proxyRevokeTarget;
      const rCell = D.overlayGet(state.heap, rPid);
      const nextRev = (rCell && rCell.isSummary)
        ? D.join(D.cellMeta(rCell, 'revoked') || D.concrete(false, 'boolean', loc), D.concrete(true, 'boolean', loc))
        : D.concrete(true, 'boolean', loc);
      state = writeHeapMeta(state, rPid, 'revoked', nextRev);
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
        const savedInstrThrew = ctx.step.instrThrew;
        let outState = null;
        let outVal = null;
        const totalBranches = chain.traps.length + chain.targets.length;
        let allThrew = totalBranches > 0;
        let anyThrew = false;
        for (const tr of chain.traps) {
          ctx.step.instrThrew = false;
          const argArr = allocArrayFromValues(ctx, state, instr, 'pa', effArgs, effArgs.length, loc);
          const r = await invokeCalleeValue(
            ctx, argArr.state, instr, tr.trap, tr.handler,
            [tr.target, effThis || D.concrete(undefined, undefined, loc), argArr.ref], loc
          );
          if (ctx.step.instrSliced || (r && r.sliced)) {
            ctx.step.instrSliced = true;
            ctx.step.instrThrew = savedInstrThrew;
            return { state, value: D.bottom(), sliced: true };
          }
          const vDefThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r.state));
          if (vDefThrew) anyThrew = true;
          else allThrew = false;
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        for (const tgt of chain.targets) {
          ctx.step.instrThrew = false;
          const r = await invokeCalleeValue(ctx, state, instr, tgt, effThis, effArgs, loc);
          if (ctx.step.instrSliced || (r && r.sliced)) {
            ctx.step.instrSliced = true;
            ctx.step.instrThrew = savedInstrThrew;
            return { state, value: D.bottom(), sliced: true };
          }
          const vDefThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r.state));
          if (vDefThrew) anyThrew = true;
          else allThrew = false;
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        ctx.step.instrThrew = allThrew ? true : savedInstrThrew;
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
    if (effCallee && (effCallee._promiseResolveToken || effCallee._promiseRejectToken) && ctx.events.promiseResolveBoxes) {
      const isReject = !effCallee._promiseResolveToken;
      const box = ctx.events.promiseResolveBoxes.get(effCallee._promiseResolveToken || effCallee._promiseRejectToken);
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
      const nextState = applyCallWrites(ctx, state, effThis, effArgs, tdbRes.desc, loc, tdbRes.callName, tdbRes.value);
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
      if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'CALL_INDIRECT', effCallee, effThis, effArgs);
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
        !(ctx && ctx.opaque.jsonOrProtoMutated) &&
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
