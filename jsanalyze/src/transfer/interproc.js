// transfer/interproc.js — interprocedural call dispatch, k-CFA summary caching
// (keyed by EffectSummary + structured ctx epoch snapshots), Promise boxes,
// channels, callbacks, and entry-point registration.
//
// Strictly iterative, zero silent catches, zero circular requires (wired via
// createInterproc(deps) from transfer.js).

'use strict';

const D = require('../domain.js');
const SMT = require('../smt.js');
const { REASONS } = require('../assumptions.js');
const TDB = require('../typedb.js');
const { effectSummaryOf } = require('./effects.js');
const { getFunctionById } = require('./primitives.js');
const { addFnCtrlTaint, recordFnCallEdge } = require('../taint-sites.js');
const { checkBudget, profilerRecordRecNonCutoff, profilerRecordOpaqueCall } = require('../pipeline/context.js');
const {
  computeStaticUsedParams,
  isFiniteTableDispatchKey,
} = require('./interproc/param-analysis.js');
const {
  findValIdDiffKeys,
  collectValIdsFromVal,
  collectValIdsFromCell,
  remapValIdInVal,
  remapValIdInHeapKeys,
} = require('./interproc/param-remap.js');
const { createPromiseHelpers } = require('./interproc/promises.js');
const { createBuiltinDispatch } = require('./interproc/builtin-dispatch.js');
const { createCallbackHelpers } = require('./interproc/callbacks.js');
const { handleRecursionCutoff } = require('./interproc/recursion-cutoff.js');
const { createSummaryKeyBuilder } = require('./interproc/summary-key.js');
const { lookupCallSummary } = require('./interproc/summary-lookup.js');
const { buildCallReturn } = require('./interproc/call-return.js');
const { buildRecursionFrame } = require('./interproc/recursion-frame.js');
const { rebindDynIdx } = require('./interproc/alpha-canon.js');
const { runCalleeWalkAndFixpoint } = require('./interproc/callee-walk.js');
const { replayAndRemapCalleeResult, applyThrownHeapWeakening } = require('./interproc/post-call-remap.js');

const PRIM_SCALAR_TYPE_NAMES = new Set([
  'String', 'Number', 'Boolean', 'Undefined', 'Null', 'BigInt',
  'string', 'number', 'boolean', 'undefined', 'null', 'bigint',
]);

function isStringAtom(v) {
  return !!(v && (
    (v.kind === D.V.CONCRETE && typeof v.value === 'string') ||
    (v.kind === D.V.ONE_OF && v.typeName === 'string') ||
    (v.kind === D.V.OPAQUE && v.typeName === 'String')
  ));
}

function isStringScalar(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    const vars = v.variants;
    if (vars.length === 0) return false;
    for (let i = 0; i < vars.length; i++) if (!isStringAtom(vars[i])) return false;
    return true;
  }
  return isStringAtom(v);
}

function isBoolScalar(v) {
  return !!(v && (
    (v.kind === D.V.CONCRETE && typeof v.value === 'boolean') ||
    (v.kind === D.V.ONE_OF && v.typeName === 'boolean') ||
    (v.kind === D.V.OPAQUE && v.typeName === 'Boolean')
  ));
}

function isScalarAtom(v) {
  if (!v) return false;
  const k = v.kind;
  if (k === D.V.TOP || k === D.V.INTERVAL) return true;
  if (k === D.V.CONCRETE) {
    return v.value === undefined || v.value === null ||
      typeof v.value === 'number' || typeof v.value === 'string' || typeof v.value === 'boolean';
  }
  if (k === D.V.ONE_OF) {
    return v.typeName === 'number' || v.typeName === 'string' || v.typeName === 'boolean';
  }
  if (k === D.V.OPAQUE) {
    if (v.typeName && PRIM_SCALAR_TYPE_NAMES.has(v.typeName)) return true;
    if (!v.typeName && v.typeNames && v.typeNames.size > 0) {
      for (const tn of v.typeNames) {
        if (!PRIM_SCALAR_TYPE_NAMES.has(tn)) return false;
      }
      return true;
    }
  }
  return false;
}

function isScalarWideningCandidate(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    const vars = v.variants;
    if (vars.length === 0) return false;
    for (let i = 0; i < vars.length; i++) if (!isScalarAtom(vars[i])) return false;
    return true;
  }
  return isScalarAtom(v);
}

const PROTO_KEY_EXCLUSION_TOKENS = D.freezeSet([
  '!__proto__', '!constructor', '!prototype',
  '!str:__proto__', '!str:constructor', '!str:prototype',
]);

function stripUnstableUntaintedSanFacts(v) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  const stripAtom = (u) => {
    if (!u || u.kind !== D.V.OPAQUE || !u.sanitizedFor || u.sanitizedFor.size === 0) return u;
    if (u.labels && u.labels.size > 0) return u;
    let kept = null;
    for (const tok of u.sanitizedFor) {
      if (PROTO_KEY_EXCLUSION_TOKENS.has(tok)) {
        if (!kept) kept = new Set();
        kept.add(tok);
      }
    }
    if (kept && kept.size === u.sanitizedFor.size) return u;
    return D.withSanitizedFor(u, kept ? D.freezeSet(kept) : null);
  };
  if (v.kind === D.V.DISJUNCT) return D.disjunctMap(v, stripAtom);
  return stripAtom(v);
}

function widenScalarPair(ctx, loc, pa, ca) {
  if (D.leq(ca, pa, ctx.typeDB)) return pa;
  let wv;
  if (isStringScalar(pa) && isStringScalar(ca)) {
    const j = D.join(pa, ca, ctx.typeDB);
    wv = D.opaque(j.assumptionIds || [], 'String', loc, j.labels);
    const sp = D.commonStringPatternOfValues(D.disjunctVariants(pa).concat(D.disjunctVariants(ca)));
    if (sp) wv = Object.freeze(Object.assign({}, wv, { strPattern: sp }));
    if (j.sanitizedFor && j.sanitizedFor.size > 0) wv = D.withSanitizedFor(wv, j.sanitizedFor);
  } else if (isBoolScalar(pa) && isBoolScalar(ca)) {
    const j = D.join(pa, ca, ctx.typeDB);
    wv = D.opaque(j.assumptionIds || [], 'Boolean', loc, j.labels);
    if (j.sanitizedFor && j.sanitizedFor.size > 0) wv = D.withSanitizedFor(wv, j.sanitizedFor);
  } else {
    wv = D.widen(pa, ca, ctx.typeDB);
  }
  if (D.disjunctVariants(pa).some(v => v && v.kind === D.V.OPAQUE)) {
    wv = stripUnstableUntaintedSanFacts(wv);
  }
  return wv;
}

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
    resolveOwnKeyRefToken, resolveSummaryArrRegToken, isObjIdDeadGarbage,
    implicitCallInstr, applyOpaqueCallArgEffects, allocChildSym, parentScopeFromSym,
    invalidateAllCelDomSubtreeHtml, replayCachedTaintFlows,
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

  const { buildCallSummaryMeta } = createSummaryKeyBuilder(deps, {
    heapIdentityTag, lookupCallerLiveSlot,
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
    let capFps = null;
    if (closureCaptures && closureCaptures.length > 0) {
      capFps = new Array(closureCaptures.length);
      const cp = ['|c='];
      for (let i = 0; i < closureCaptures.length; i++) {
        const c = closureCaptures[i];
        if (!c) { capFps[i] = null; continue; }
        const v = c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : null;
        const fp = D.valueFingerprint(v, ignoreAssumptions);
        capFps[i] = fp;
        cp.push(fp, ',');
      }
      caps = cp.join('');
    }
    const thisPart = thisValue ? ('|t=' + D.valueFingerprint(thisValue, ignoreAssumptions)) : '';
    return {
      full: base + caps + thisPart,
      noCaps: base + thisPart,
      noThis: base + caps,
      paramFps,
      capFps,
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
    while (o && (!o.own || o.own.size === 0) && o.parent) o = o.parent;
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
        origTail.minLen + prepended,
        origTail.exactMaxLen != null ? origTail.exactMaxLen + prepended : undefined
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
  function invokeAccessor(ctx, state, closureValue, thisValue, args, loc) {
    const fn = closureValue && closureValue.functionId
      ? getFunctionById(ctx.module, closureValue.functionId)
      : null;
    if (!fn || !fn.cfg) return { state, value: null };
    return invokeUserFunction(
      ctx, state, implicitCallInstr(ctx, 'acc:' + fn.id), closureValue, fn,
      thisValue || null, args || [], loc
    );
  }




  // Walk a resolved user function with the given `thisValue` and
  // expanded `effectiveArgs`, returning `{ state, value }`.
  function invokeUserFunction(ctx, state, instr, calleeVariant, calleeFn, thisValue, effectiveArgs, loc, callOpts) {
    // ECMA-262 §10.2.1.2 (OrdinaryCallBindThis):
    // Strict non-arrow functions receive `thisValue` verbatim (an omitted
    // receiver in a plain call binds `this` to `undefined`, never `globalThis`).
    // Non-strict functions coerce nullish `thisValue` (`null` / `undefined`)
    // to `globalThis` and box primitive `thisValue` via ToObject(thisArgument).
    if (calleeFn && !calleeFn.isArrow) {
      if (calleeFn._strict) {
        if (!thisValue) {
          thisValue = D.concrete(undefined, undefined, loc);
        }
      } else if (thisValue) {
        if (thisValue.kind === D.V.CONCRETE &&
            (thisValue.value === null || thisValue.value === undefined) &&
            (!thisValue.labels || thisValue.labels.size === 0)) {
          thisValue = null;
        } else {
          if (calleeFn._usesThis === undefined) {
            let usesThis = !!(calleeFn.thisReg != null || calleeFn.hasDirectEval);
            if (!usesThis && calleeFn.cfg && calleeFn.cfg.blocks) {
              for (const [, blk] of calleeFn.cfg.blocks) {
                const ins = blk && blk.instructions;
                if (!ins) continue;
                for (let ii = 0; ii < ins.length; ii++) {
                  const it = ins[ii];
                  if (it && it.op === 'GetThis' && !it.isNewTarget) {
                    usesThis = true;
                    break;
                  }
                }
                if (usesThis) break;
              }
            }
            calleeFn._usesThis = usesThis;
          }
          if (calleeFn._usesThis) {
            const primBoxKindOf = (v) => {
              if (!v || v.kind === D.V.BOTTOM) return null;
              if (v.kind === D.V.CONCRETE) {
                if (typeof v.value === 'string') return 'String';
                if (typeof v.value === 'number') return 'Number';
                if (typeof v.value === 'boolean') return 'Boolean';
                if (typeof v.value === 'bigint') return 'BigInt';
                if (typeof v.value === 'symbol') return 'Symbol';
                return null;
              }
              if (v.kind === D.V.INTERVAL) return 'Number';
              if (v.kind === D.V.STR_PATTERN) return 'String';
              if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
                if (v.typeName === 'string') return 'String';
                if (v.typeName === 'number') return 'Number';
                if (v.typeName === 'boolean') return 'Boolean';
                if (v.typeName === 'bigint') return 'BigInt';
                return null;
              }
              if (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) &&
                  (v.typeName === 'String' || v.typeName === 'Number' ||
                   v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol')) {
                return v.typeName;
              }
              return null;
            };
            const tVars = D.disjunctVariants(thisValue);
            let anyBoxable = false;
            for (let ti = 0; ti < tVars.length; ti++) {
              if (primBoxKindOf(tVars[ti])) { anyBoxable = true; break; }
            }
            if (anyBoxable) {
              const globalType = (ctx.typeDB && ctx.typeDB.types && ctx.typeDB.types.NodeGlobal && !ctx.typeDB.types.Window)
                ? 'NodeGlobal' : 'Window';
              let boxedAcc = null;
              for (let ti = 0; ti < tVars.length; ti++) {
                const tv = tVars[ti];
                if (!tv || tv.kind === D.V.BOTTOM) continue;
                let sub = tv;
                const bk = primBoxKindOf(tv);
                if (bk) {
                  const bid = siteObjId(ctx, state, instr, 'tbox_' + bk);
                  const bFields = Object.create(null);
                  let bNonEnum = null;
                  let bMeta;
                  if (bk === 'String') {
                    if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
                      for (let si = 0; si < tv.value.length; si++) {
                        bFields[String(si)] = D.concrete(tv.value[si], 'string', loc, tv.labels);
                      }
                      bFields.length = D.concrete(tv.value.length, 'number', loc);
                      bNonEnum = D.freezeSet(['length']);
                      bMeta = Object.freeze({ primitiveValue: tv });
                    } else {
                      bFields.length = D.interval(0, Infinity, loc, undefined, true);
                      bNonEnum = D.freezeSet(['length']);
                      bMeta = Object.freeze({
                        any: D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels),
                        widened: D.concrete(true, 'boolean', loc),
                        primitiveValue: tv,
                      });
                    }
                  } else {
                    bMeta = Object.freeze({ primitiveValue: tv });
                  }
                  const cellObj = {
                    kind: bk,
                    builtinBase: bk,
                    fields: Object.freeze(bFields),
                    proto: 'builtin:' + bk + '.prototype',
                    typeName: bk,
                    origin: loc,
                    meta: bMeta,
                  };
                  if (bNonEnum) cellObj.nonEnum = bNonEnum;
                  state = writeHeapCell(state, bid, Object.freeze(cellObj));
                  sub = D.objectRef(bid, bk, loc, tv.labels);
                  if (tv.assumptionIds && tv.assumptionIds.length > 0) sub = D.withAssumptionIds(sub, tv.assumptionIds);
                } else if (tv.kind === D.V.CONCRETE && (tv.value === null || tv.value === undefined)) {
                  sub = D.withDomCell(D.opaque([], globalType, loc), 'dom:global:window');
                }
                boxedAcc = boxedAcc ? D.join(boxedAcc, sub, ctx.typeDB) : sub;
              }
              if (boxedAcc) thisValue = boxedAcc;
            }
          }
        }
      }
    }
    ctx.epochs.userInvoke = (ctx.epochs.userInvoke || 0) + 1;
    recordFnCallEdge(ctx, ctx.step.currentFnId, calleeFn.id);
    if (ctx.step.activeCtrlTaintLabels) {
      addFnCtrlTaint(ctx, calleeFn.id, ctx.step.activeCtrlTaintLabels);
    }
    const parentCalledFns = ctx.frame.calleeCalledFns || null;
    const parentCalledMemberKeys = ctx.frame.calleeCalledMemberKeys || null;
    const parentCalledUnknownMemberFns = ctx.frame.calleeCalledUnknownMemberFns || null;
    const parentRootHeapUsedFns = ctx.frame.ancRootHeapUsedFns || null;
    const parentRecFpUsedFns = ctx.frame.ancRecFpUsedFns || null;
    const parentNonCutoffStructFps = ctx.frame.ancNonCutoffStructFps || null;
    const parentExtraAncNeededFns = ctx.frame.ancExtraAncNeededFns || null;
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
      } else if (c.tdzAtCapture && calleeFn && calleeFn.cfg && calleeFn.cfg.blocks) {
        const entryBlk = calleeFn.cfg.blocks.get(calleeFn.cfg.entry);
        let readInEntry = false;
        if (entryBlk) {
          const ins = entryBlk.instructions || [];
          for (let ii = 0; ii < ins.length; ii++) {
            const bi = ins[ii];
            if (!bi) continue;
            if (bi.left === c.innerReg || bi.right === c.innerReg || bi.operand === c.innerReg ||
                bi.object === c.innerReg || bi.key === c.innerReg || bi.value === c.innerReg ||
                bi.callee === c.innerReg || bi.ctor === c.innerReg || bi.thisArg === c.innerReg ||
                bi.source === c.innerReg ||
                (Array.isArray(bi.args) && bi.args.indexOf(c.innerReg) !== -1)) {
              readInEntry = true;
              break;
            }
          }
          if (!readInEntry && entryBlk.terminator &&
              (entryBlk.terminator.value === c.innerReg || entryBlk.terminator.cond === c.innerReg)) {
            readInEntry = true;
          }
        }
        if (readInEntry) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'ReferenceError', loc), loc);
          return { state, value: D.bottom() };
        }
        calleeInit = markMayThrow(calleeInit);
      }
    }
    // Named FunctionExpression self-reference register.
    if (calleeFn.selfReg != null && calleeVariant) {
      calleeInit = D.setReg(calleeInit, calleeFn.selfReg, calleeVariant);
    }
    // Lexical `this` and `new.target` registers (captured by nested arrow functions).
    if (calleeFn.thisReg != null) {
      let boundLexThis = thisValue;
      if (!boundLexThis) {
        if (calleeFn._strict) {
          boundLexThis = D.concrete(undefined, undefined, loc);
        } else {
          const globalType = (ctx.typeDB && ctx.typeDB.types && ctx.typeDB.types.NodeGlobal && !ctx.typeDB.types.Window)
            ? 'NodeGlobal' : 'Window';
          boundLexThis = D.withDomCell(D.opaque([], globalType, loc), 'dom:global:window');
        }
      }
      calleeInit = D.setReg(calleeInit, calleeFn.thisReg, boundLexThis);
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
        argValue = spreadTail.exactMaxLen != null
          ? D.concrete(undefined, undefined, loc)
          : (i < spreadTail.minLen
              ? spreadTail.tail
              : D.join(spreadTail.tail, D.concrete(undefined, undefined, loc)));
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
    let curDirectArgFnIds = null;
    if (effectiveArgs && effectiveArgs.length > 0) {
      const collectDirectFnIds = (v) => {
        if (!v) return;
        if (v.boundCall && v.boundCall.callee) collectDirectFnIds(v.boundCall.callee);
        if (v.kind === D.V.CLOSURE && v.functionId) {
          if (!curDirectArgFnIds) curDirectArgFnIds = new Set();
          curDirectArgFnIds.add(v.functionId);
          return;
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) collectDirectFnIds(v.variants[vi]);
        }
      };
      for (let ai = 0; ai < effectiveArgs.length; ai++) collectDirectFnIds(effectiveArgs[ai]);
    }
    const sameHigherOrderFrame = (f) => {
      if (!curDirectArgFnIds || curDirectArgFnIds.size === 0) return true;
      if (!f.argFnIds || f.argFnIds.size === 0) return true;
      for (const fid of curDirectArgFnIds) {
        if (f.argFnIds.has(fid)) return true;
      }
      return false;
    };
    let anySameFnFrame = null;
    let prevRecFrame = null;
    if (state.callStack && state.callStack.length > 0) {
      for (let si = state.callStack.length - 1; si >= 0; si--) {
        const f = state.callStack[si];
        if (f.funcId !== calleeFn.id) continue;
        if (!sameHigherOrderFrame(f)) continue;
        if (!anySameFnFrame) anySameFnFrame = f;
        if (f.isRecursive) {
          prevRecFrame = f;
          break;
        }
      }
    }
    const isRecursive = anySameFnFrame !== null;
    let effArgsForCall = effectiveArgs;
    let didWidenAny = false;
    let didWidenNonOpaque = false;
    let widenedScalarSlots = null;
    if (prevRecFrame && prevRecFrame.argVals) {
      const prevArgs = prevRecFrame.argVals;
      const maxLen = Math.max(prevArgs.length, effectiveArgs ? effectiveArgs.length : 0);
      const widenedArgs = [];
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
          const wv = widenScalarPair(ctx, loc, pa, ca);
          widenedArgs.push(wv);
          didWidenAny = true;
          if (!widenedScalarSlots) widenedScalarSlots = [];
          widenedScalarSlots.push({ ai, wv });
          const wvMadeOpaque = !!(wv && (wv.kind === D.V.OPAQUE || wv.kind === D.V.TOP));
          if (ca.kind !== D.V.OPAQUE && ca.kind !== D.V.TOP &&
              !(ca.kind === D.V.CONCRETE && ca.value === undefined && !wvMadeOpaque)) {
            didWidenNonOpaque = true;
          }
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
          const wv = widenScalarPair(ctx, loc, prevCv, cv);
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
    let hasFreshWidenedScalar = false;
    if (widenedScalarSlots && state && state.callStack) {
      for (let wi = 0; wi < widenedScalarSlots.length; wi++) {
        const slot = widenedScalarSlots[wi];
        if (isArgDeadForRec(slot.ai)) continue;
        let ancUnion = null;
        for (let si = 0; si < state.callStack.length; si++) {
          const af = state.callStack[si];
          if (!af || af.funcId !== calleeFn.id) continue;
          const av = (af.argVals && slot.ai < af.argVals.length)
            ? af.argVals[slot.ai]
            : D.concrete(undefined, undefined, loc);
          if (av && av.kind !== D.V.BOTTOM) {
            ancUnion = ancUnion ? D.join(ancUnion, av, ctx.typeDB) : av;
          }
          const exMap = ctx && ctx.walk && ctx.walk.exploredWidenedScalars
            ? ctx.walk.exploredWidenedScalars.get(af)
            : null;
          if (exMap) {
            const exv = exMap.get(slot.ai);
            if (exv && exv.kind !== D.V.BOTTOM) {
              ancUnion = ancUnion ? D.join(ancUnion, exv, ctx.typeDB) : exv;
            }
          }
        }
        const wvCmp = D.stripKeyFreshFromValue(slot.wv);
        const ancCmp = ancUnion ? D.stripKeyFreshFromValue(ancUnion) : null;
        if (!ancCmp || !D.leq(wvCmp, ancCmp, ctx.typeDB, null, true)) {
          hasFreshWidenedScalar = true;
          break;
        }
      }
    }

    // Alpha-canonicalize any live `valId` tokens present in caller arguments,
    // `this`, captures, or modified heap cells to `$v0, $v1, ...` before
    // building fingerprints / summary-cache keys so distinct call activations
    // hit the same cached summaries while preserving exact must-equality.
    let entryCanonToVid = null;
    let entryValIdCellKeys = null;
    const origCallerThisValue = thisValue;
    const origCallerEffectiveArgs = effArgsForCall;
    const origCallerClosureCaptures = closureCaptures;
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
        const matchedKeys = findValIdDiffKeys(ctx.walk.valIdBaseHeap, rawInitH);
        if (matchedKeys.length > 1) matchedKeys.sort();
        for (let ki = 0; ki < matchedKeys.length; ki++) {
          const k = matchedKeys[ki];
          const c = D.overlayGetRaw(rawInitH, k);
          if (c && collectValIdsFromCell(c, vidToCanon, canonToVid)) {
            vidDeltaKeys.push(k);
          }
        }
      }
      if (canonToVid.length > 0) {
        let needsVidRemap = false;
        for (let vi = 0; vi < canonToVid.length; vi++) {
          if (canonToVid[vi] !== '$v' + vi) { needsVidRemap = true; break; }
        }
        if (needsVidRemap) {
          entryCanonToVid = canonToVid;
          if (vidDeltaKeys.length > 0) entryValIdCellKeys = vidDeltaKeys;
          const entryValMemo = new Map();
          const nThis = remapValIdInVal(thisValue, vidToCanon, null, entryValMemo);
          if (nThis !== thisValue) thisValue = nThis;
          if (effArgsForCall && effArgsForCall.length > 0) {
            let nextEA = null;
            for (let ai = 0; ai < effArgsForCall.length; ai++) {
              if (isArgDeadForRec(ai)) continue;
              const nv = remapValIdInVal(effArgsForCall[ai], vidToCanon, null, entryValMemo);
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
              const nv = remapValIdInVal(cap.value, vidToCanon, null, entryValMemo);
              if (nv !== cap.value) {
                if (!nextCC) nextCC = closureCaptures.slice();
                nextCC[ci] = Object.freeze(Object.assign({}, cap, { value: nv }));
              }
            }
            if (nextCC) closureCaptures = nextCC;
          }
          if (calleeInit.regs) {
            for (const [r, rv] of D.overlayEntries(calleeInit.regs)) {
              const nv = remapValIdInVal(rv, vidToCanon, null, entryValMemo);
              if (nv !== rv) calleeInit = D.setReg(calleeInit, r, nv);
            }
          }
          if (vidDeltaKeys.length > 0) {
            const nextH = remapValIdInHeapKeys(rawInitH, vidDeltaKeys, vidToCanon, null, null, entryValMemo);
            if (nextH !== rawInitH) calleeInit = D.withHeap(calleeInit, nextH);
          }
        }
      }
    }

    let anyStackSccMembers = false;
    if (!isRecursive && state && state.callStack && state.callStack.length > 0) {
      for (let si = 0; si < state.callStack.length; si++) {
        const sf = state.callStack[si];
        if (!sf || !sf.recFixpoint) continue;
        let head = sf.recFixpoint;
        while (head && head.delegatedTo) head = head.delegatedTo;
        if (head && head.sccMembers && head.sccMembers.size > 0) {
          anyStackSccMembers = true;
          break;
        }
      }
    }
    let activeForInKey;
    let argObjIds = null;
    let enclosingSccHead = null;
    let existingRecRoot = null;
    let cutoffRecRoot = null;
    let recFp;
    let recFpParts;
    let recMemberKey = null;
    let recursionFrame = null;
    let csFlags = null;
    let isStackCutoff = false;
    if (isRecursive || anyStackSccMembers) {
      ({ activeForInKey, argObjIds, cutoffRecRoot, enclosingSccHead, existingRecRoot, recFp, recFpParts, recMemberKey, recursionFrame } = buildRecursionFrame({
        buildArgsFingerprintParts, calleeFn, calleeInit, calleeVariant, capScalarMap, closureCaptures, collectReachableHeapTaint, ctx, effArgsForCall, finiteTableKey, hasFreshCapScalar, hasFreshWidenedScalar, instr, isArgDeadForRec, isRecursive, parentRootHeapUsedFns, prevRecFrame, state, staticUsedParams, thisValue,
      }));
      if (parentCalledMemberKeys && recMemberKey) parentCalledMemberKeys.add(recMemberKey);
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
            const wv = widenScalarPair(ctx, loc, pv, cv);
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
      if (isRecursive) {
        csFlags = (parentRootHeapUsedFns || parentRecFpUsedFns || parentNonCutoffStructFps || parentExtraAncNeededFns || (ctx && ctx.profiler))
          ? { usedRootHeap: false, usedRootHeapFull: false, usedRecFp: false, usedNonMonotoneFieldTag: false, nonCutoffStructFull: null, nonCutoffStructNoCaps: null, recordReason: !!(ctx && ctx.profiler), nonCutoffReason: null }
          : null;
        isStackCutoff = D.callStackContains(state, recursionFrame, csFlags);
        if (csFlags && csFlags.usedRootHeap && parentRootHeapUsedFns) {
          parentRootHeapUsedFns.add(calleeFn.id);
          if (csFlags.usedRootHeapFull) parentRootHeapUsedFns.add('full:' + calleeFn.id);
        }
        if (csFlags && csFlags.usedRecFp && parentRecFpUsedFns) parentRecFpUsedFns.add(calleeFn.id);
        if (csFlags && csFlags.nonCutoffStructFull != null && parentNonCutoffStructFps) {
          let ncSet = parentNonCutoffStructFps.get(calleeFn.id);
          if (!ncSet) { ncSet = new Set(); parentNonCutoffStructFps.set(calleeFn.id, ncSet); }
          ncSet.add('f:' + csFlags.nonCutoffStructFull);
          if (csFlags.nonCutoffStructNoCaps != null) ncSet.add('p:' + csFlags.nonCutoffStructNoCaps);
        }
        if (parentExtraAncNeededFns) {
          if (!isStackCutoff) {
            parentExtraAncNeededFns.add(calleeFn.id);
          } else {
            let firstAnc = null;
            let sameFnCount = 0;
            if (state && state.callStack) {
              for (let si = 0; si < state.callStack.length; si++) {
                const sf = state.callStack[si];
                if (!sf || sf.funcId !== calleeFn.id) continue;
                if (recursionFrame.isConstruct && !sf.isConstruct) continue;
                if (!firstAnc) firstAnc = sf;
                sameFnCount++;
              }
            }
            let checkScalars = recursionFrame.argScalars;
            let checkFrame = recursionFrame;
            if (didWidenAny && !didWidenNonOpaque && sameFnCount > 1) {
              const uwScalars = new Set();
              const addUwScalars = (v) => {
                if (!v || v.kind === D.V.BOTTOM) return;
                const vs = D.disjunctVariants(v);
                for (let vi = 0; vi < vs.length; vi++) {
                  const u = vs[vi];
                  if (u && u.kind === D.V.CONCRETE &&
                      (typeof u.value === 'string' || typeof u.value === 'number' || typeof u.value === 'boolean')) {
                    uwScalars.add(typeof u.value + ':' + String(u.value));
                  }
                }
              };
              if (recursionFrame.usesThis && thisValue) addUwScalars(thisValue);
              if (effectiveArgs) {
                for (let ai = 0; ai < effectiveArgs.length; ai++) {
                  if (!isArgDeadForRec(ai)) addUwScalars(effectiveArgs[ai]);
                }
              }
              checkScalars = uwScalars;
              checkFrame = Object.assign({}, recursionFrame, {
                argScalars: uwScalars,
                argVals: effectiveArgs ? effectiveArgs.slice() : [],
              });
            }
            let hasStrScalar = false;
            if (checkScalars && checkScalars.size > 0) {
              for (const s of checkScalars) {
                if (s.startsWith('string:')) { hasStrScalar = true; break; }
              }
            }
            const hasSplitArg0Cand = !!(
              effArgsForCall && effArgsForCall.length === 1 &&
              effArgsForCall[0] && effArgsForCall[0].kind === D.V.DISJUNCT &&
              Array.isArray(effArgsForCall[0].variants) && effArgsForCall[0].variants.length >= 2
            );
            let firstOk = !!(
              firstAnc &&
              existingRecRoot === firstAnc &&
              !didWidenNonOpaque &&
              !(csFlags && csFlags.usedNonMonotoneFieldTag) &&
              !(csFlags && csFlags.usedRecFp) &&
              !recursionFrame.multiAncSensitive &&
              !(recursionFrame.argPrimArrRoles && recursionFrame.argPrimArrRoles.indexOf(2) !== -1) &&
              (!recursionFrame.argObjIds || recursionFrame.argObjIds.size === 0 || (firstAnc.hasOpaqueArg && recursionFrame.hasOpaqueArg)) &&
              !hasStrScalar &&
              !hasSplitArg0Cand
            );
            if (firstOk && sameFnCount > 1) {
              const fFlags = { usedRootHeap: false, usedRootHeapFull: false, usedRecFp: false, usedNonMonotoneFieldTag: false };
              const cutByFirst = D.callStackContains({ callStack: [firstAnc], heap: state.heap }, checkFrame, fFlags);
              if (fFlags.usedRootHeap && parentRootHeapUsedFns) {
                parentRootHeapUsedFns.add(calleeFn.id);
                if (fFlags.usedRootHeapFull) parentRootHeapUsedFns.add('full:' + calleeFn.id);
              }
              if (fFlags.usedRecFp && parentRecFpUsedFns) parentRecFpUsedFns.add(calleeFn.id);
              if (!cutByFirst || fFlags.usedNonMonotoneFieldTag || fFlags.usedRecFp) firstOk = false;
            }
            if (!firstOk) parentExtraAncNeededFns.add(calleeFn.id);
          }
        }
      }
    } else {
      recFpParts = buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effArgsForCall, true, staticUsedParams);
      recFp = recFpParts.full;
      const rawFk = (ctx && ctx.frame && typeof ctx.frame.activeForInKey === 'string') ? ctx.frame.activeForInKey : null;
      activeForInKey = (rawFk && !rawFk.startsWith('cs:')) ? rawFk : null;
      if (activeForInKey === null && state && state.callStack && state.callStack.length > 0) {
        const topFrame = state.callStack[state.callStack.length - 1];
        if (topFrame && typeof topFrame.forInKey === 'string' && !topFrame.forInKey.startsWith('cs:')) {
          activeForInKey = topFrame.forInKey;
        }
      }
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
            argObjIds, existingRecRoot: cutoffRecRoot || existingRecRoot, enclosingSccHead, recMemberKey,
            collectReachableHeapTaint, markMayThrow, parentExtraAncNeededFns,
          });
          const preNonObjSt = arg0Reg != null ? D.refineReg(baseSt, arg0Reg, nonObjPart) : baseSt;
          const subOpts = callOpts ? Object.assign({}, callOpts, { _splitRecCutoff: true }) : { _splitRecCutoff: true };
          const finishSplitRec = (rNonObj) => {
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
          };
          const rNonObjRes = invokeUserFunction(
            ctx, preNonObjSt, instr, calleeVariant, calleeFn, thisValue, [nonObjPart], loc, subOpts
          );
          if (rNonObjRes && typeof rNonObjRes.then === 'function') return rNonObjRes.then(finishSplitRec);
          return finishSplitRec(rNonObjRes);
        }
      }
      return handleRecursionCutoff({
        ctx, state, calleeFn, calleeVariant, thisValue,
        effArgsForCall: didWidenAny ? effectiveArgs : effArgsForCall, loc,
        argObjIds, existingRecRoot: cutoffRecRoot || existingRecRoot, enclosingSccHead, recMemberKey,
        recursionFrame, collectReachableHeapTaint, markMayThrow, parentExtraAncNeededFns,
      });
    }
    effectiveArgs = effArgsForCall;

    // --- C3 (D7): state-correlated function summary cache ---
    const incResume = ctx.walk.resumeCallIn;
    const isPendingResume = !!(
      incResume && incResume.sessionBox && incResume.sessionBox.session &&
      incResume.fnId === calleeFn.id &&
      incResume.instrId === (instr && instr._id)
    );
    const isSummaryCacheEmpty = !calleeFn._summaryCache || calleeFn._summaryCache.size === 0;
    const isTrueRecursive = !!(existingRecRoot || enclosingSccHead);
    if (!isPendingResume && !isRecursive && !isTrueRecursive &&
        ctx.walk.activeScheduleItem && ctx.walk.pausedColdCalleeFns &&
        isSummaryCacheEmpty) {
      const pausedOwner = ctx.walk.pausedColdCalleeFns.get(calleeFn.id);
      if (pausedOwner && pausedOwner !== ctx.walk.activeScheduleItem &&
          pausedOwner.schedOrder < ctx.walk.activeScheduleItem.schedOrder) {
        ctx.walk.yieldedForColdCallee = calleeFn.id;
        ctx.step.instrSliced = true;
        return { state, value: D.bottom(), sliced: true };
      }
    }
    let summaryMeta;
    ({ calleeInit, meta: summaryMeta } = buildCallSummaryMeta({
      activeForInKey, callOpts, calleeFn, calleeInit, callerPath, closureCaptures, ctx,
      effectiveArgs, instr, isArgDeadForRec, isRecursive, isTrueRecursive, normalParamCount,
      origCallerEffectiveArgs, origCallerThisValue, recFp, recFpParts, state, thisValue,
    }));
    const {
      calleeThisDynKey, callerFn, callerThisArgReg, callerThisDynKey,
      directArgRegs, paramToCallerDyn, parentBranchTestSyms, parentReadLog,
      rawPreCallHeap, thisObjIdForDyn,
    } = summaryMeta;
    let cacheHit = false;
    let calleeResult = null;
    let isFpHit = false;
    if (!isPendingResume || !isSummaryCacheEmpty) {
      ({ cacheHit, calleeResult, isFpHit } = lookupCallSummary(summaryMeta, {
        activeForInKey, allocChildSym, calleeFn, callerPath, callerShadowsLiveSlot, ctx,
        enclosingSccHead, existingRecRoot, instr, isObjIdDeadGarbage, isRecursive,
        loc, parentCalledFns, parentCalledMemberKeys, parentCalledUnknownMemberFns, parentExtraAncNeededFns, parentNonCutoffStructFps, parentRecFpUsedFns, parentRootHeapUsedFns, parentScopeFromSym, recMemberKey, replayCachedTaintFlows, state, thisValue,
      }));
    }
    if (cacheHit && !recMemberKey && parentCalledUnknownMemberFns) {
      parentCalledUnknownMemberFns.add(calleeFn.id);
    }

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
    let calleeEnvCellId = null;
    let genYieldBag = null;
    let hasDiscriminatedExitSplits = !!(cacheHit && calleeResult &&
      Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.length >= 2);
    let callerWantsExitSplits = hasDiscriminatedExitSplits;
    let splitDiscPropPairs = null;
    let splitChangedParamIndices = null;
    let hasParamCallabilitySplit = false;
    let calleeDeadGcObjIds = null;
    let calleeStackAllocObjIds = null;
    let calleeShrunkArrLength = false;
    const ensureDeferredRecFrame = () => {
      if (!recursionFrame) {
        ({ enclosingSccHead, existingRecRoot, recMemberKey, recursionFrame } = buildRecursionFrame({
          buildArgsFingerprintParts, calleeFn, calleeInit, calleeVariant, capScalarMap, closureCaptures, collectReachableHeapTaint, ctx, effArgsForCall, finiteTableKey, hasFreshCapScalar, hasFreshWidenedScalar, instr, isArgDeadForRec, isRecursive, parentRootHeapUsedFns, precomputedForInKey: activeForInKey, precomputedRecFpParts: recFpParts, prevRecFrame, state, staticUsedParams, thisValue,
        }));
        if (parentCalledMemberKeys && recMemberKey) parentCalledMemberKeys.add(recMemberKey);
      }
      calleeInit = D.pushCallStack(calleeInit, recursionFrame);
      calleeEnvCellId = currentEnvCellId(calleeInit, calleeFn.id);
    };
    if (!cacheHit) {
      ensureDeferredRecFrame();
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
      genYieldBag = calleeFn.isGenerator ? { items: [], exact: true } : null;
      if (csFlags && csFlags.nonCutoffReason && ctx && ctx.profiler) {
        profilerRecordRecNonCutoff(ctx.profiler, calleeFn, csFlags.nonCutoffReason);
      }
      const discardReturn = !!(callOpts && callOpts.discardReturn);
      const applyWalkOut = (wo) => {
        ({ calleeDeadGcObjIds, calleeInit, calleeResult, calleeShrunkArrLength, calleeStackAllocObjIds, callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit, splitChangedParamIndices, splitDiscPropPairs } = wo);
        if ((calleeResult && calleeResult.sliced) || ctx.step.instrSliced) {
          ctx.step.instrSliced = true;
          return { state, value: D.bottom(), sliced: true };
        }
        if (hasFreshWidenedScalar && prevRecFrame && widenedScalarSlots &&
            (existingRecRoot || enclosingSccHead) && !(ctx.budget && ctx.budget.exceeded) &&
            ctx && ctx.walk && ctx.walk.exploredWidenedScalars) {
          let exMap = ctx.walk.exploredWidenedScalars.get(prevRecFrame);
          if (!exMap) {
            exMap = new Map();
            ctx.walk.exploredWidenedScalars.set(prevRecFrame, exMap);
          }
          for (let wi = 0; wi < widenedScalarSlots.length; wi++) {
            const slot = widenedScalarSlots[wi];
            const prevE = exMap.get(slot.ai);
            exMap.set(slot.ai, prevE ? D.join(prevE, slot.wv, ctx.typeDB) : slot.wv);
          }
        }
        return finishPostWalk();
      };
      const walkOut = runCalleeWalkAndFixpoint(summaryMeta, {
        activeForInKey, buildMergedLiveSlots, callNewTarget, calleeDeadGcObjIds, calleeEnvCellId, calleeFn, calleeInit, calleeResult, calleeShrunkArrLength, calleeStackAllocObjIds, callerPath, callerShadowsLiveSlot, callerWantsExitSplits, closureCaptures, ctx, discardReturn, effectiveArgs, enclosingSccHead, entryCanonToVid, existingRecRoot, genYieldBag, getAnalyseFunction, getCapturedSlotKeySet, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, isArgDeadForRec, isEmptyOverlayOver, isRecursive, loc, nextEnvCells, origCallerEffectiveArgs, parentCalledFns, parentCalledMemberKeys, parentCalledUnknownMemberFns, parentExtraAncNeededFns, parentNonCutoffStructFps, parentRecFpUsedFns, parentRootHeapUsedFns, readLiveSlotFrame, recFpParts, recMemberKey, recursionFrame, restEntryCell, restEntryObjId, splitChangedParamIndices, splitDiscPropPairs, spreadTail, state, staticUsedParams, thisValue,
      });
      if (walkOut && typeof walkOut.then === 'function') {
        return walkOut.then(applyWalkOut);
      }
      return applyWalkOut(walkOut);
    }
    if (calleeResult && (calleeResult.envSnapshot ||
        (Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.some(sb => sb && sb.envSnapshot)))) {
      ensureDeferredRecFrame();
    }
    return finishPostWalk();

    function finishPostWalk() {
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
            if (!sc || sc.kind !== 'Array') break;
            D.noteAuxMetaRead(state.heap, sv.objId, D.AUX_META_IS_SUMMARY);
            if (sc.isSummary || !sc.fields ||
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
      const trackParentWrites = !!(baseHeap && baseHeap._readLog !== undefined);
      let updates = null;
      for (const [fk, delta] of fPatch) {
        if (trackParentWrites) {
          if (!delta || delta.isRecencyJoinDelta || delta.isUwDelta || delta.isArrPushDelta) {
            D.noteFieldWritePoison(baseHeap, fk, null, !!(delta && delta.isRecencyJoinDelta));
          } else if (delta.entries) {
            for (let di = 0; di < delta.entries.length; di++) {
              const de = delta.entries[di];
              if (de && (de.isJoinWrite || (de.hasVal && !de.ma && !de.ao)) && de.val) {
                D.noteFieldWrite(baseHeap, fk, de.key, de.val, D.join, ctx.typeDB);
              } else if (de) {
                D.noteFieldWritePoison(baseHeap, fk, de.key);
              }
            }
          }
        }
        const curC = D.overlayGetRaw(baseHeap, fk);
        const nextC = D.applyCellFieldDeltaPatch(curC, delta, ctx.typeDB);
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
      (isFpHit
        ? ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
           (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0))
        : (calleeResult.thrownHeap && calleeResult.thrownHeap !== state.heap))
    );
    let preCallState = (callerWantsExitSplits || hasStrongerExitPath || hasParamSanPostCond || hasParamTruthPostCond || mayHaveThrownHeap) ? D.freezeState(state) : null;
    const preCallHeap = state.heap;
    ({ calleeInit, calleeResult, closureCaptures, effectiveArgs, preCallState, state, thisValue } = replayAndRemapCalleeResult({
      applyFieldDeltaMapToHeap, cacheHit, calleeFn, calleeInit, calleeResult, closureCaptures, ctx, directArgRegs, effectiveArgs, enclosingSccHead, entryCanonToVid, entryValIdCellKeys, existingRecRoot, invalidateAllCelDomSubtreeHtml, isEmptyOverlayOver, isFpHit, origCallerClosureCaptures, origCallerEffectiveArgs, origCallerThisValue, parentReadLog, preCallHeap, preCallState, rawPreCallHeap, recMemberKey, resolveOwnKeyRefToken, resolveSummaryArrRegToken, state, thisValue,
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
      const genInstType = calleeFn.isAsync ? 'AsyncGenerator' : 'Generator';
      const genProtoType = calleeFn.isAsync ? 'AsyncGeneratorProto' : 'GeneratorProto';
      const genProtoParent = calleeFn.isAsync ? 'builtin:AsyncGenerator.prototype' : 'builtin:Generator.prototype';
      let genProtoId = null;
      if (calleeVariant && calleeVariant.fnCell) {
        const fc = D.overlayGetField(state.heap, calleeVariant.fnCell, 'prototype');
        if (fc && fc.fields && fc.fields.prototype && fc.fields.prototype.kind === D.V.OBJECT && fc.fields.prototype.objId) {
          genProtoId = fc.fields.prototype.objId;
        } else {
          genProtoId = calleeVariant.fnCell + ':proto';
          if (!D.overlayGetStruct(state.heap, genProtoId)) {
            state = writeHeapCell(state, genProtoId, Object.freeze({
              kind: 'object',
              fields: Object.freeze(Object.create(null)),
              typeName: genProtoType,
              proto: genProtoParent,
              origin: loc,
            }));
          }
        }
      }
      const genCellObj = {
        kind: 'Generator',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze(gMeta),
        typeName: genInstType,
        origin: loc,
      };
      if (genProtoId) genCellObj.proto = genProtoId;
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
      ctx.epochs.generatorMeta++;
      return { state, value: D.objectRef(genId, genInstType, loc) };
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
    const finishReturn = () => {
      if (!returnValue) {
        returnValue = D.concrete(undefined, undefined, loc);
      }
      markEscapedArgsValue(ctx, returnValue, true);
      if (thrownValue) markEscapedArgsValue(ctx, thrownValue, true);
      return buildCallReturn({
        getCapturedSlotKeySet, isEmptyOverlayOver, markEscapedArgsValue, markMayThrow, writeHeapCell, applyFieldDeltaMapToHeap, cacheHit, calleeEnvCellId, calleeExitPath, calleeFn, calleeInit, calleeMayThrow, calleeResult, calleeThisDynKey, calleeThrownPath, callerFn, callerPath, callerThisArgReg, callerThisDynKey, callerWantsExitSplits, closureCaptures, ctx, effectiveArgs, hasParamCallabilitySplit, hasParamSanPostCond, hasParamTruthPostCond, hasStrongerExitPath, hasThrownHeapWeakening, instr, isFpHit, loc, normalPostState, paramAddedSan, paramToCallerDyn, paramTruth, paramTruthArgMap, parentBranchTestSyms, parentReadLog, preCallHeap, preCallState, rebindDynIdx, reboundExitDyn, returnValue, splitChangedParamIndices, splitDiscPropPairs, state, thisObjIdForDyn, thisValue, thrownValue
      });
    };
    if (calleeFn.isAsync && (returnValue || thrownValue)) {
      if (!alwaysThrows && !thrownValue) {
        const adoptedRes = promiseResolvedWith(ctx, state, instr, returnValue, loc, 'athn');
        const applyAdopted = (adopted) => {
          if (adopted) {
            state = adopted.state;
            returnValue = adopted.value;
          } else {
            returnValue = wrapPromiseValue(returnValue, loc, thrownValue);
          }
          return finishReturn();
        };
        if (adoptedRes && typeof adoptedRes.then === 'function') return adoptedRes.then(applyAdopted);
        return applyAdopted(adoptedRes);
      }
      returnValue = wrapPromiseValue(alwaysThrows ? null : returnValue, loc, thrownValue);
    } else if (!calleeFn.isAsync && alwaysThrows && thrownValue && thrownValue.kind !== D.V.BOTTOM) {
      state = markDefiniteThrow(ctx, state, thrownValue, loc);
    } else if (!calleeFn.isAsync && thrownValue && thrownValue.kind !== D.V.BOTTOM) {
      state = D.addPendingThrown(state, thrownValue);
    } else if (!calleeFn.isAsync && calleeMayThrow) {
      state = markMayThrow(state);
    }
    return finishReturn();
    }
  }

  // Invoke a dynamic callee Value (used by Function.prototype.call/apply,
  // Array higher-order methods, Promise.then chaining, and Disjunct
  // callee fan-out). Returns `{ state, value }`.
  function invokeCalleeValue(ctx, state, instr, calleeVal, thisVal, args, loc, callOpts) {
    const unwrapped = unwrapPromiseValue(calleeVal);
    if (!unwrapped || unwrapped.kind === D.V.BOTTOM) {
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    if (unwrapped.kind === D.V.DISJUNCT) {
      state = D.freezeState(state);
      const nonCallableSynthInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: null,
        thisArg: null,
        args: [],
        spreadAt: null,
      };
      const isDirectNonCallableVariant = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return false;
        if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return false;
        if (v._proxyRevokeTarget || v._promiseResolveToken || v._promiseRejectToken) return false;
        if (v.kind === D.V.OBJECT && v.objId) {
          if (v.objId === 'builtin:Function.prototype') return false;
          const c = state.heap ? D.overlayGet(state.heap, v.objId) : null;
          if (c && c.kind === 'Proxy') return false;
        }
        if (v.kind === D.V.OPAQUE && v.unknownMemberOf) return false;
        if (TDB.builtinNameOf(ctx.typeDB, v)) return false;
        return isDefinitelyNotCallable(ctx, state, nonCallableSynthInstr, v, thisVal);
      };
      const isPureUnknownCallableVariant = (v) => !!(
        v && !v.boundCall && !v._proxyRevokeTarget && !v._promiseResolveToken && !v._promiseRejectToken && (
          v.kind === D.V.TOP || (
            v.kind === D.V.OPAQUE && !v.unknownMemberOf && !v.jsonDecoded && !v.domCell &&
            !(v.typeNames && v.typeNames.size > 0) &&
            !TDB.builtinNameOf(ctx.typeDB, v) &&
            (!v.typeName || v.typeName === 'Function' || v.typeName === 'Object')
          )
        )
      );
      const mergeUnknownCallableGroup = (group, isJp) => {
        if (group.length === 1) return group[0];
        const aIdSet = new Set();
        let lblSet = null;
        let sharedType = group[0].typeName || null;
        for (let gi = 0; gi < group.length; gi++) {
          const g = group[gi];
          if (g.assumptionIds) {
            for (let ai = 0; ai < g.assumptionIds.length; ai++) aIdSet.add(g.assumptionIds[ai]);
          }
          if (g.labels && g.labels.size > 0) {
            if (!lblSet) lblSet = new Set();
            for (const l of g.labels) lblSet.add(l);
          }
          if ((g.typeName || null) !== sharedType) sharedType = null;
        }
        let rep = D.opaque(Array.from(aIdSet), sharedType, loc, lblSet);
        if (isJp) rep = Object.freeze(Object.assign({}, rep, { jsonOrProto: true }));
        return rep;
      };
      const callableVariants = [];
      let unknownGen = null;
      let unknownJp = null;
      let sawNonCallableThrow = false;
      for (let vi = 0; vi < unwrapped.variants.length; vi++) {
        const v = unwrapped.variants[vi];
        if (isDirectNonCallableVariant(v)) {
          sawNonCallableThrow = true;
        } else if (isPureUnknownCallableVariant(v)) {
          if (v.kind === D.V.OPAQUE && v.jsonOrProto) {
            if (!unknownJp) unknownJp = [v];
            else unknownJp.push(v);
          } else {
            if (!unknownGen) unknownGen = [v];
            else unknownGen.push(v);
          }
        } else {
          callableVariants.push(v);
        }
      }
      if (unknownJp) callableVariants.push(mergeUnknownCallableGroup(unknownJp, true));
      if (unknownGen) callableVariants.push(mergeUnknownCallableGroup(unknownGen, false));
      if (callableVariants.length === 0) {
        if (sawNonCallableThrow) {
          const throwSt = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          ctx.step.instrThrew = true;
          return { state: throwSt, value: D.bottom() };
        }
        return { state, value: D.concrete(undefined, undefined, loc) };
      }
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
        // Pre-index each receiver variant's looked-up property variants once
        // so pairing runs in O(T*P + C*T) with O(1) Set lookups instead of
        // calling `D.variantKey` O(C*T*P) times.
        const tvPropIdx = thisVal.variants.map((tv) => {
          if (propHasGetterOrProxy(tv)) return null;
          const pv = propLookupForVariant(ctx, state, tv, { propName: mName }, loc);
          const pvs = pv && pv.kind !== D.V.BOTTOM ? D.disjunctVariants(pv) : [];
          let hasUntypedOpq = false;
          let vKeys = null;
          let closureIds = null;
          let bmKeys = null;
          for (let pi = 0; pi < pvs.length; pi++) {
            const p = pvs[pi];
            if (!p || p.kind === D.V.BOTTOM) continue;
            if (p.kind === D.V.OPAQUE && !p.typeName && !p.jsonDecoded) {
              hasUntypedOpq = true;
              break;
            }
            if (!vKeys) vKeys = new Set();
            vKeys.add(D.variantKey(p));
            if (p.kind === D.V.CLOSURE && p.functionId) {
              if (!closureIds) closureIds = new Set();
              closureIds.add(p.functionId);
            } else if (p.kind === D.V.BOUND_METHOD) {
              if (!bmKeys) bmKeys = new Set();
              bmKeys.add((p.ownerType || '') + '\x00' + (p.methodName || ''));
            }
          }
          if (hasUntypedOpq) return null;
          return { vKeys, closureIds, bmKeys };
        });
        pairedThisList = callableVariants.map((cv) => {
          const ck = D.variantKey(cv);
          const cfid = (cv.kind === D.V.CLOSURE && cv.functionId) ? cv.functionId : null;
          const cbmk = (cv.kind === D.V.BOUND_METHOD) ? ((cv.ownerType || '') + '\x00' + (cv.methodName || '')) : null;
          const matched = [];
          for (let ti = 0; ti < thisVal.variants.length; ti++) {
            const idx = tvPropIdx[ti];
            if (!idx ||
                (idx.vKeys && idx.vKeys.has(ck)) ||
                (cfid && idx.closureIds && idx.closureIds.has(cfid)) ||
                (cbmk && idx.bmKeys && idx.bmKeys.has(cbmk))) {
              matched.push(thisVal.variants[ti]);
            }
          }
          if (matched.length === 0 || matched.length === thisVal.variants.length) return thisVal;
          return matched.length === 1 ? matched[0] : D.disjunct(matched, thisVal.provenance);
        });
      }
      const savedInstrThrew = ctx.step.instrThrew;
      let outState = sawNonCallableThrow
        ? markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc)
        : null;
      let outVal = null;
      let allThrew = true;
      let anyThrew = sawNonCallableThrow;
      const accumVariant = (r) => {
        if (ctx.step.instrSliced || (r && r.sliced)) {
          ctx.step.instrSliced = true;
          ctx.step.instrThrew = savedInstrThrew;
          return true;
        }
        const vDefThrew = !!(ctx.step.instrThrew || D.isDefiniteThrow(r.state));
        if (vDefThrew) anyThrew = true;
        else allThrew = false;
        outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
        if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
        return false;
      };
      const finishDisjunct = () => {
        ctx.step.instrThrew = allThrew ? true : savedInstrThrew;
        if (anyThrew && !allThrew && outState) {
          outState = D.setDefiniteThrow(outState, false);
          outState = D.setMayThrow(outState, true);
        }
        return {
          state: outState || state,
          value: allThrew ? D.bottom() : (outVal || D.concrete(undefined, undefined, loc)),
        };
      };
      for (let vi = 0; vi < callableVariants.length; vi++) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          outVal = D.top(loc);
          allThrew = false;
          break;
        }
        const variant = callableVariants[vi];
        const variantThis = pairedThisList ? pairedThisList[vi] : thisVal;
        ctx.step.instrThrew = false;
        const r = invokeCalleeValue(ctx, state, instr, variant, variantThis, args, loc, callOpts);
        if (r && typeof r.then === 'function') {
          return (async () => {
            if (accumVariant(await r)) return { state, value: D.bottom(), sliced: true };
            for (let vj = vi + 1; vj < callableVariants.length; vj++) {
              if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
                outVal = D.top(loc);
                allThrew = false;
                break;
              }
              const v2 = callableVariants[vj];
              const vt2 = pairedThisList ? pairedThisList[vj] : thisVal;
              ctx.step.instrThrew = false;
              if (accumVariant(await invokeCalleeValue(ctx, state, instr, v2, vt2, args, loc, callOpts))) {
                return { state, value: D.bottom(), sliced: true };
              }
            }
            return finishDisjunct();
          })();
        }
        if (accumVariant(r)) return { state, value: D.bottom(), sliced: true };
      }
      return finishDisjunct();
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
      if (rCell) D.noteAuxMetaRead(state.heap, rPid, D.AUX_META_IS_SUMMARY);
      const nextRev = (rCell && rCell.isSummary)
        ? D.join(D.cellMeta(rCell, 'revoked') || D.concrete(false, 'boolean', loc), D.concrete(true, 'boolean', loc))
        : D.concrete(true, 'boolean', loc);
      state = writeHeapMeta(state, rPid, 'revoked', nextRev);
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    if (effCallee && effCallee.kind === D.V.OBJECT && effCallee.objId) {
      const pCell = D.overlayGet(state.heap, effCallee.objId);
      if (pCell && pCell.kind === 'Proxy') {
        return (async () => {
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
        })();
      }
    }
    if (effCallee && (effCallee._promiseResolveToken || effCallee._promiseRejectToken) && ctx.events.promiseResolveBoxes) {
      if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
      const isReject = !effCallee._promiseResolveToken;
      const box = ctx.events.promiseResolveBoxes.get(effCallee._promiseResolveToken || effCallee._promiseRejectToken);
      if (box) {
        return (async () => {
          const nextSt = await settlePromiseBox(ctx, state, instr, box, isReject,
            effArgs[0] || D.concrete(undefined, undefined, loc), loc);
          return { state: nextSt, value: D.concrete(undefined, undefined, loc) };
        })();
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
    maybeEmitSinkFlowForCall(ctx, syntheticInstr, effThis, effArgs, loc, effCallee, false, state);

    if (effCallee && effCallee.kind === D.V.CLOSURE && effCallee.functionId) {
      const fn = getFunctionById(ctx.module, effCallee.functionId);
      if (fn && fn.cfg) {
        return invokeUserFunction(ctx, state, instr, effCallee, fn, effThis, effArgs, loc, fwdCallOpts);
      }
    }
    const finishBmRes = (bmRes) => {
      if (!bmRes) return null;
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
    };
    const finishGRes = (gRes) => {
      if (!gRes) return null;
      if (gRes.threw) {
        const nextSt = markDefiniteThrow(
          ctx, gRes.state, gRes.thrownValue || D.opaque([], 'TypeError', loc), loc
        );
        return { state: nextSt, value: D.bottom() };
      }
      let nextSt = gRes.state;
      if (gRes.mayThrow) nextSt = markMayThrow(nextSt);
      return { state: nextSt, value: gRes.value };
    };
    const continuePostBuiltin = (curState) => {
      const tdbRes = resolveCallReturnViaDB(ctx, curState, syntheticInstr, effThis, effArgs, loc, effCallee, false);
      if (tdbRes) {
        if (tdbRes.definiteThrow) {
          const nextState = markDefiniteThrow(
            ctx, curState, tdbRes.thrownValue || D.opaque([], 'DOMException', loc), loc
          );
          return { state: nextState, value: D.bottom() };
        }
        const finishTdb = (stAfterCb) => {
          let nextState = applyCallWrites(ctx, stAfterCb, effThis, effArgs, tdbRes.desc, loc, tdbRes.callName, tdbRes.value);
          if (tdbRes.mayThrow) {
            if (tdbRes.thrownValue) nextState = D.addPendingThrown(nextState, tdbRes.thrownValue);
            nextState = markMayThrow(nextState);
          }
          return { state: nextState, value: tdbRes.value };
        };
        // A TypeDB-described method reached indirectly
        // (`[].forEach.call(nodeList, fn)`, `el.addEventListener.call(el, …)`)
        // invokes / registers its callback arguments just as a direct call does.
        if (effCallee && effCallee.kind === D.V.BOUND_METHOD && syntheticInstr.methodName) {
          const cbRes = walkCallbackArgs(ctx, curState, syntheticInstr, effThis, effArgs, loc, effCallee);
          if (cbRes && typeof cbRes.then === 'function') {
            return cbRes.then((r) => finishTdb((r && r.state) ? r.state : curState));
          }
          return finishTdb((cbRes && cbRes.state) ? cbRes.state : curState);
        }
        return finishTdb(curState);
      }
      if (isDefinitelyNotCallable(ctx, curState, syntheticInstr, effCallee, effThis)) {
        const nextState = markDefiniteThrow(ctx, curState, D.opaque([], 'TypeError', loc), loc);
        return { state: nextState, value: D.bottom() };
      }
      const reached = collectReachableHeapTaint(curState, effThis ? [effThis, ...effArgs] : effArgs);
      // A callee value the analysis cannot see into, invoked indirectly
      // (`f.call(x, v)`, a stored callback): same contract as a direct
      // unresolved call.
      const chain = reached.chainIds.slice();
      const isUnknownCallable = !!(effCallee && (effCallee.kind === D.V.TOP ||
        (effCallee.kind === D.V.OPAQUE && !effCallee.unknownMemberOf &&
         (!effCallee.typeName || effCallee.typeName === 'Function' || effCallee.typeName === 'Object'))));
      const finishUnknown = (stAfterUnknown) => {
        let retVal = D.opaque(chain, null, loc, reached.labels);
        if (effCallee && effCallee.kind === D.V.OPAQUE && effCallee.jsonOrProto &&
            !(ctx && ctx.opaque.jsonOrProtoMutated) &&
            (!effThis || valueStaysInJsonClosure(stAfterUnknown, effThis, true)) &&
            effArgs.every(av => valueStaysInJsonClosure(stAfterUnknown, av, true)) &&
            protoCellStaysInJsonClosure(stAfterUnknown, 'builtin:Object.prototype', false, true) &&
            protoCellStaysInJsonClosure(stAfterUnknown, 'builtin:Array.prototype', false, true) &&
            protoCellStaysInJsonClosure(stAfterUnknown, 'builtin:Function.prototype', false, true) &&
            protoCellStaysInJsonClosure(stAfterUnknown, 'builtin:String.prototype', false, true) &&
            protoCellStaysInJsonClosure(stAfterUnknown, 'builtin:Number.prototype', false, true) &&
            protoCellStaysInJsonClosure(stAfterUnknown, 'builtin:Boolean.prototype', false, true)) {
          retVal = Object.freeze(Object.assign({}, retVal, { jsonOrProto: true }));
        }
        return { state: stAfterUnknown, value: retVal };
      };
      if (isUnknownCallable) {
        if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'CALL_INDIRECT', effCallee, effThis, effArgs);
        const a = ctx.assumptions.raise(
          REASONS.OPAQUE_CALL,
          'indirect call to an unresolved or unanalysed callee — return value conservatively inherits all argument labels',
          loc,
          { chain: chain.length > 0 ? chain : undefined }
        );
        chain.push(a.id);
        const cbTasks = [];
        for (let ai = 0; ai < effArgs.length; ai++) {
          const av = effArgs[ai];
          if (!av) continue;
          const cbTargets = resolveCallableTargets(ctx, curState, av, loc, { listenerObject: false }).targets;
          for (let ti = 0; ti < cbTargets.length; ti++) cbTasks.push(cbTargets[ti]);
        }
        const finishUnknownAfterCbs = () => {
          recordCallTaintEscapes(ctx, curState, syntheticInstr, loc, effCallee, effThis, effArgs,
            unresolvedCalleeReason(ctx, effCallee), a.id);
          const argPool = effThis ? [effThis, ...effArgs] : effArgs;
          const stMut = applyOpaqueCallArgEffects(ctx, curState, argPool, a.id, loc);
          return finishUnknown(stMut);
        };
        if (cbTasks.length > 0) {
          return (async () => {
            for (let ti = 0; ti < cbTasks.length; ti++) {
              const target = cbTasks[ti];
              await walkCallback(ctx, curState, target.closure, loc, null, null, null, null, true, {
                native: target.native,
                thisValue: target.hasBoundThis ? target.thisValue : null,
                boundArgs: target.boundArgs,
                opaqueCallAssumptionId: a.id,
              });
            }
            return finishUnknownAfterCbs();
          })();
        }
        return finishUnknownAfterCbs();
      }
      return finishUnknown(curState);
    };
    const continuePostBoundMethod = () => {
      if (effCallee && TDB.builtinNameOf(ctx.typeDB, effCallee)) {
        const gRes = applyBuiltinMethodCall(ctx, state, syntheticInstr, effThis, effArgs, loc, effCallee);
        if (gRes && typeof gRes.then === 'function') {
          return gRes.then((r) => finishGRes(r) || continuePostBuiltin(state));
        }
        const doneG = finishGRes(gRes);
        if (doneG) return doneG;
      }
      return continuePostBuiltin(state);
    };
    // Detached Object.prototype.toString / hasOwnProperty, Function.prototype.toString,
    // Array.prototype.*, and TypeDB static namespace methods (`Object.getPrototypeOf`, `Array.isArray`, ...).
    if (effCallee && effCallee.kind === D.V.BOUND_METHOD) {
      const bmRes = dispatchBuiltinBoundMethod(ctx, state, syntheticInstr, effCallee, effThis, effArgs, loc);
      if (bmRes && typeof bmRes.then === 'function') {
        return bmRes.then((r) => finishBmRes(r) || continuePostBoundMethod());
      }
      const doneBm = finishBmRes(bmRes);
      if (doneBm) return doneBm;
    }
    return continuePostBoundMethod();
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
