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
const { getFunctionById, noteArrayLengthShrunk, siteContextSuffix, stackHasObjId } = require('./primitives.js');
const { refineForBranch, refineClosureCellIfRead, refineImplicitProtoKeyReads } = require('../worklist/refine.js');
const { buildDefs, computeBlockLiveIn } = require('../worklist/liveness.js');
const GEN = require('../generations.js');
const { checkBudget, profilerRecordSummaryHit, profilerRecordSummaryStore, profilerRecordSummaryMiss, profilerRecordSummaryStoreSkip, profilerRecordRecFixpoint, profilerRecordRecNonCutoff, profilerNeedsMissDetail, describeCellDiffForProfile, profilerRecordOpaqueCall } = require('../pipeline/context.js');

function stackAllocMask(cs, bid) {
  if (!cs || cs.length === 0) return 0;
  if (stackHasObjId(cs, bid + '~1')) return 2;
  return stackHasObjId(cs, bid) ? 1 : 0;
}

// Demand-driven exit-split coalescing: when `destReg` in `callerFn` is ONLY
// ever consumed by equality comparisons (`===`/`!==`/`==`/`!=`) against a
// finite set of primitive constants (and optional truthiness tests) — never
// escaping to any other op, PHI, call, heap write, capture, or return — pure
// split outputs whose concrete primitive values match none of those tested
// literals are observationally identical to every downstream branch in the
// caller and can be coalesced into a single `OTHER` bucket without any loss
// of precision.
function getDestEqTestedLiterals(fn, destReg) {
  if (!fn || !fn.cfg || !fn.cfg.blocks || destReg == null) return null;
  let cache = fn._destEqLitMap;
  if (!cache) {
    cache = new Map();
    const constVals = new Map();
    const capturedSlotKeys = new Set();
    const disq = new Set();
    for (const [, block] of fn.cfg.blocks) {
      if (!block || !block.instructions) continue;
      for (let i = 0; i < block.instructions.length; i++) {
        const ins = block.instructions[i];
        if (!ins) continue;
        if (ins.op === OP.CONST && ins.dest != null) {
          const v = ins.value;
          if (v === null || (typeof v !== 'object' && typeof v !== 'function')) {
            constVals.set(ins.dest, v);
          }
        } else if (ins.op === OP.FUNC && ins.captures) {
          for (let ci = 0; ci < ins.captures.length; ci++) {
            const c = ins.captures[ci];
            if (c && c.slotKey) capturedSlotKeys.add(c.slotKey);
          }
        }
      }
    }
    const ensureEntry = (r) => {
      let e = cache.get(r);
      if (!e) { e = { lits: new Set(), hasTruthTest: false, hasLooseEq: false }; cache.set(r, e); }
      return e;
    };
    const markDisq = (r) => {
      if (typeof r === 'string') disq.add(r);
    };
    for (const [, block] of fn.cfg.blocks) {
      if (!block) continue;
      if (block.instructions) {
        for (let i = 0; i < block.instructions.length; i++) {
          const ins = block.instructions[i];
          if (!ins) continue;
          if (ins.op === OP.PHI) {
            if (Array.isArray(ins.incoming)) {
              for (let pi = 0; pi < ins.incoming.length; pi++) {
                if (ins.incoming[pi]) markDisq(ins.incoming[pi].value);
              }
            }
            continue;
          }
          if (ins.op === OP.BIN_OP) {
            const op = ins.operator;
            if ((op === '===' || op === '!==' || op === '==' || op === '!=') && ins.left !== ins.right) {
              const lConst = constVals.has(ins.left);
              const rConst = constVals.has(ins.right);
              if (rConst && !lConst && typeof ins.left === 'string') {
                const e = ensureEntry(ins.left);
                e.lits.add(constVals.get(ins.right));
                if (op === '==' || op === '!=') e.hasLooseEq = true;
                continue;
              }
              if (lConst && !rConst && typeof ins.right === 'string') {
                const e = ensureEntry(ins.right);
                e.lits.add(constVals.get(ins.left));
                if (op === '==' || op === '!=') e.hasLooseEq = true;
                continue;
              }
            }
            markDisq(ins.left);
            markDisq(ins.right);
            continue;
          }
          if (ins.op === OP.UN_OP) {
            if (ins.operator === '!' && typeof ins.operand === 'string') {
              ensureEntry(ins.operand).hasTruthTest = true;
            } else {
              markDisq(ins.operand);
            }
            continue;
          }
          switch (ins.op) {
            case OP.YIELD:
              markDisq(ins.value);
              break;
            case OP.GET_PROP:
              markDisq(ins.object);
              markDisq(ins.superFallbackThis);
              break;
            case OP.GET_INDEX:
              markDisq(ins.object);
              markDisq(ins.key);
              markDisq(ins.superFallbackThis);
              break;
            case OP.SET_PROP:
              markDisq(ins.object);
              markDisq(ins.value);
              break;
            case OP.SET_INDEX:
              markDisq(ins.object);
              markDisq(ins.key);
              markDisq(ins.value);
              break;
            case OP.SET_GLOBAL:
              markDisq(ins.value);
              break;
            case OP.DELETE_PROP:
              markDisq(ins.object);
              break;
            case OP.DELETE_INDEX:
              markDisq(ins.object);
              markDisq(ins.key);
              break;
            case OP.ALLOC:
              if (ins.entries) for (const e of ins.entries) { markDisq(e.valReg); markDisq(e.keyReg); markDisq(e.reg); }
              if (ins.fields) for (const pair of ins.fields) if (Array.isArray(pair)) markDisq(pair[1]);
              if (ins.getters) for (const pair of ins.getters) if (Array.isArray(pair)) markDisq(pair[1]);
              if (ins.setters) for (const pair of ins.setters) if (Array.isArray(pair)) markDisq(pair[1]);
              if (ins.meta) for (const pair of ins.meta) if (Array.isArray(pair)) markDisq(pair[1]);
              if (ins.spreads) for (const sp of ins.spreads) markDisq(typeof sp === 'string' ? sp : (sp && sp.reg));
              if (ins.computed) for (const pair of ins.computed) { markDisq(pair.keyReg); markDisq(pair.valReg); }
              markDisq(ins.restSource);
              break;
            case OP.FUNC:
              if (ins.captures) for (const c of ins.captures) if (c) { markDisq(c.outerReg); markDisq(c.finalOuterReg); }
              break;
            case OP.CALL:
              markDisq(ins.callee);
              markDisq(ins.thisArg);
              if (ins.args) for (const a of ins.args) markDisq(a);
              if (ins.liveBindings && capturedSlotKeys.size > 0) {
                for (const k in ins.liveBindings) {
                  if (capturedSlotKeys.has(k)) markDisq(ins.liveBindings[k]);
                }
              }
              break;
            case OP.NEW:
              markDisq(ins.ctor);
              if (ins.args) for (const a of ins.args) markDisq(a);
              if (ins.liveBindings && capturedSlotKeys.size > 0) {
                for (const k in ins.liveBindings) {
                  if (capturedSlotKeys.has(k)) markDisq(ins.liveBindings[k]);
                }
              }
              break;
            case OP.CAST:
              markDisq(ins.source);
              markDisq(ins.catchFallbackReg);
              break;
            case OP.OPAQUE:
              markDisq(ins.catchFallbackReg);
              markDisq(ins.savedThrowReg);
              markDisq(ins.savedDefReg);
              break;
            default:
              break;
          }
        }
      }
      const term = block.terminator;
      if (term) {
        if (term.op === OP.BRANCH && typeof term.cond === 'string') {
          ensureEntry(term.cond).hasTruthTest = true;
        } else if ((term.op === OP.RETURN || term.op === OP.THROW) && typeof term.value === 'string') {
          markDisq(term.value);
        }
      }
    }
    for (const r of disq) cache.delete(r);
    fn._destEqLitMap = cache;
  }
  const entry = cache.get(destReg);
  return (entry && (entry.lits.size > 0 || entry.hasTruthTest)) ? entry : null;
}

function coalesceSplitsForCaller(splits, callerFn, destReg, preCallHeap, typeDB) {
  if (!Array.isArray(splits) || splits.length < 2 || !callerFn || destReg == null) return splits;
  const spec = getDestEqTestedLiterals(callerFn, destReg);
  if (!spec) return splits;
  const matchesTestedLit = (primVal) => {
    if (spec.lits.has(primVal)) return true;
    if (spec.hasLooseEq) {
      for (const lit of spec.lits) {
        // eslint-disable-next-line eqeqeq
        if (primVal == lit) return true;
      }
    }
    return false;
  };
  const out = [];
  const otherBuckets = new Map();
  let mergedAny = false;
  const rawPreHeap = preCallHeap ? D.overlayWithoutReadLog(preCallHeap) : null;
  for (let i = 0; i < splits.length; i++) {
    const sp = splits[i];
    const vs = sp && sp.state;
    const vv = sp && sp.value;
    let canMergeOther = false;
    let truthTag = '*';
    const vsRawHeap = vs && vs.heap ? D.overlayWithoutReadLog(vs.heap) : null;
    if (vs && vv && vv.kind !== D.V.BOTTOM &&
        !D.isDefiniteThrow(vs) && vsRawHeap === rawPreHeap &&
        !(vv.formula && vv.formula.symName) &&
        !(vv._via && vv._via.length > 0)) {
      if (vv.kind === D.V.CONCRETE &&
          (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) {
        if (!matchesTestedLit(vv.value)) {
          canMergeOther = true;
          if (spec.hasTruthTest) truthTag = Boolean(vv.value) ? 'T' : 'F';
        }
      } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
        let allUnmatched = true;
        let sharedTruth = null;
        for (let vi = 0; vi < vv.values.length; vi++) {
          const x = vv.values[vi];
          if ((x !== null && (typeof x === 'object' || typeof x === 'function')) || matchesTestedLit(x)) {
            allUnmatched = false;
            break;
          }
          if (spec.hasTruthTest) {
            const bt = Boolean(x);
            if (sharedTruth === null) sharedTruth = bt;
            else if (sharedTruth !== bt) { allUnmatched = false; break; }
          }
        }
        if (allUnmatched) {
          canMergeOther = true;
          if (spec.hasTruthTest) truthTag = sharedTruth ? 'T' : 'F';
        }
      }
    }
    if (!canMergeOther) {
      out.push(sp);
      continue;
    }
    const bKey = truthTag + '\x01' + (D.mayThrow(vs) ? 'MT' : 'NT');
    const prevIdx = otherBuckets.get(bKey);
    if (prevIdx !== undefined) {
      mergedAny = true;
      const prev = out[prevIdx];
      prev.state = D.joinStates(prev.state, vs, typeDB);
      prev.value = D.join(prev.value, vv, typeDB);
      if (prev.param0 && sp.param0 && prev.param0 !== sp.param0) {
        prev.param0 = D.join(prev.param0, sp.param0, typeDB);
      } else if (!sp.param0) {
        prev.param0 = null;
      }
    } else {
      otherBuckets.set(bKey, out.length);
      out.push({ state: vs, value: vv, param0: sp.param0 !== undefined ? sp.param0 : null });
    }
  }
  return mergedAny ? out : splits;
}

// --- Tarski post-fixpoint Kleene recursion helpers ---
// Soundly refine truncated recursive call cutoffs (empty accumulators and
// non-retSpec returns) by iterating Pass 1 (observed under-approximation) ->
// Pass 2 (post-fixpoint verification F(S) <= S) -> Pass 3 (widened verification)
// -> Pass 4 (TOP fallback). Every accepted summary is verified to satisfy
// F(S) <= S across return values, parameter heap deltas, and reachable cells.

function findOutermostRecFixpointFrame(callStack, funcId, argFnIds, argFnKey) {
  if (!callStack || callStack.length === 0) return null;
  const wantKey = argFnKey != null ? argFnKey : '';
  let supersetMatch = null;
  for (let i = 0; i < callStack.length; i++) {
    const f = callStack[i];
    if (!f || f.funcId !== funcId || !f.recFixpoint) continue;
    const fKey = f.argFnKey != null ? f.argFnKey : '';
    if (fKey === wantKey) return f;
    if (!supersetMatch && argFnIds && argFnIds.size > 0 && f.argFnIds && f.argFnIds.size >= argFnIds.size) {
      let covers = true;
      for (const id of argFnIds) {
        if (!f.argFnIds.has(id)) { covers = false; break; }
      }
      if (covers) supersetMatch = f;
    }
  }
  return supersetMatch;
}

function resolveEffectiveHeadRf(rf) {
  let cur = rf;
  while (cur && cur.delegatedTo) cur = cur.delegatedTo;
  return cur;
}

function getOrCreateSccObs(headRf, memberKey) {
  if (!headRf.sccObs) headRf.sccObs = new Map();
  let obs = headRf.sccObs.get(memberKey);
  if (!obs) {
    obs = createRecPassObs();
    headRf.sccObs.set(memberKey, obs);
  }
  return obs;
}

function findEnclosingSccHead(callStack, memberKey) {
  if (!callStack || callStack.length === 0 || !memberKey) return null;
  for (let i = 0; i < callStack.length; i++) {
    const f = callStack[i];
    if (!f || !f.recFixpoint) continue;
    const head = resolveEffectiveHeadRf(f.recFixpoint);
    if (head && head.sccMembers && head.sccMembers.has(memberKey)) return head;
  }
  return null;
}

function delegateSccMember(headRf, childRf, memberKey, typeDB) {
  const target = resolveEffectiveHeadRf(headRf);
  if (!target || !childRf || childRf === target) return target;
  childRf.delegatedTo = target;
  childRf.delegatedMemberKey = memberKey;
  if (!target.sccMembers) target.sccMembers = new Set();
  if (!target.sccMembers.has(memberKey)) {
    target.sccMembers.add(memberKey);
    target.sccMemberAddedThisPass = true;
  }
  if (childRf.obs) {
    mergeRecPassObs(getOrCreateSccObs(target, memberKey), childRf.obs, typeDB);
    target.obsCount = (target.obsCount || 0) + 1;
  }
  if (childRf.sccMembers && childRf.sccMembers.size > 0) {
    for (const mk of childRf.sccMembers) {
      if (!target.sccMembers.has(mk)) {
        target.sccMembers.add(mk);
        target.sccMemberAddedThisPass = true;
      }
      if (childRf.sccObs && childRf.sccObs.has(mk)) {
        mergeRecPassObs(getOrCreateSccObs(target, mk), childRf.sccObs.get(mk), typeDB);
      }
    }
  }
  if (childRf.cutoffHit) target.cutoffHit = true;
  if (childRf.cutoffUsedRet) target.cutoffUsedRet = true;
  if (childRf.cutoffUsedArgObj) target.cutoffUsedArgObj = true;
  if (childRf.unseenArgKindHit) target.unseenArgKindHit = true;
  target.cutoffCount++;
  return target;
}

// Detect a dynamic call-graph mutual-recursion cycle at cutoff time:
// if an outer frame `anc` (at index `ai < rootIdx`) owns a `recFixpoint` AND
// reappears between `rootRecFrame` (`rootIdx`) and the current cutoff
// (`rootIdx < j < callStack.length`), then `anc` and `rootRecFrame` belong
// to the same mutually recursive SCC with `anc` as the outermost entry head.
function findMutualRecHeadForCutoff(callStack, rootRecFrame) {
  if (!callStack || !rootRecFrame || !rootRecFrame.recFixpoint) return null;
  if (rootRecFrame.recFixpoint.delegatedTo) {
    return resolveEffectiveHeadRf(rootRecFrame.recFixpoint);
  }
  if (rootRecFrame.recFixpoint.pass !== 1) return null;
  const rootIdx = callStack.indexOf(rootRecFrame);
  if (rootIdx <= 0) return null;
  for (let ai = 0; ai < rootIdx; ai++) {
    const anc = callStack[ai];
    if (!anc || !anc.recFixpoint) continue;
    const ancKey = anc.argFnKey != null ? anc.argFnKey : '';
    for (let j = rootIdx + 1; j < callStack.length; j++) {
      const mid = callStack[j];
      if (!mid || mid.funcId !== anc.funcId) continue;
      const midKey = mid.argFnKey != null ? mid.argFnKey : '';
      if (midKey === ancKey) {
        return resolveEffectiveHeadRf(anc.recFixpoint);
      }
    }
  }
  return null;
}

function getRootHeapId(ctx, h) {
  if (!h || !ctx) return 0;
  if (!ctx._rootHeapIds) ctx._rootHeapIds = new WeakMap();
  let id = ctx._rootHeapIds.get(h);
  if (id === undefined) {
    id = (ctx._rootHeapIdSeq = (ctx._rootHeapIdSeq || 0) + 1);
    ctx._rootHeapIds.set(h, id);
  }
  return id;
}

function sortedSetSig(s) {
  if (!s || s.size === 0) return '';
  if (s.size === 1) {
    for (const v of s) return String(v);
  }
  return Array.from(s).sort().join('\x1f');
}

function capScalarMapSig(m) {
  if (!m || m.size === 0) return '';
  const parts = [];
  for (const [k, v] of m) parts.push(k + '=' + D.valueFingerprint(v));
  parts.sort();
  return parts.join('\x1f');
}

const _recFrameBaseSigCache = new WeakMap();

function recFrameBaseSig(sf) {
  const cached = _recFrameBaseSigCache.get(sf);
  if (cached !== undefined) return cached;
  const sig =
    (sf.isRecursive ? '1' : '0') + '|' +
    (sf.widenedRec ? '1' : '0') + '|' +
    (sf.hasOpaqueArg ? '1' : '0') + '|' +
    (sf.callSiteId != null ? String(sf.callSiteId) : '') + '|' +
    (sf.concreteArgsKey || '') + '|' +
    (sf.recFp || sf.argsFp || '') + '|' +
    (sf.recParamsFp || '') + '|' +
    (sf.argFnKey || '') + '|' +
    (Array.isArray(sf.argPrimArrRoles) ? sf.argPrimArrRoles.join(',') : '') + '|' +
    sortedSetSig(sf.argObjIds) + '|' +
    sortedSetSig(sf.argObjSites) + '|' +
    sortedSetSig(sf.nonEmptyArgObjSites) + '|' +
    sortedSetSig(sf.argIntrinsicIds) + '|' +
    sortedSetSig(sf.argScalars) + '|' +
    sortedSetSig(sf.capFnIds) + '|' +
    capScalarMapSig(sf.capScalarMap) + '|' +
    (sf.rootHeap ? '1' : '0') + '|' +
    (sf.recFixpoint ? '1' : '0');
  _recFrameBaseSigCache.set(sf, sig);
  return sig;
}

function recFrameSig(ctx, sf, includeRootHeap) {
  const base = recFrameBaseSig(sf);
  return (includeRootHeap && sf.rootHeap) ? (base + '|rh=' + getRootHeapId(ctx, sf.rootHeap)) : base;
}

// Static CFG parameter-usage reachability: given incoming arguments for a
// callee without `arguments` / direct `eval` / rest parameter, compute a sound
// over-approximation of which formal parameter indices can be read along any
// reachable path. Unreachable parameters (e.g. a callback-only index parameter
// guarded by `if (customizer)`) cannot affect execution and are omitted from
// recursion-cutoff identity sets (`argScalars`, `concreteArgsKey`, etc.).
function getStaticParamReachInfo(fn, capturedKeys) {
  if (fn._staticParamReachInfo !== undefined) return fn._staticParamReachInfo;
  if (!fn || !fn.cfg || !fn.cfg.blocks || !Array.isArray(fn.params) || fn.params.length === 0 ||
      fn.usesArguments || fn.hasDirectEval || fn.restParamIndex != null ||
      fn.isAsync || fn.isGenerator) {
    fn._staticParamReachInfo = null;
    return null;
  }
  const defs = buildDefs(fn);
  if (!fn._blockBodyUse || !fn._blockPhis) {
    computeBlockLiveIn(fn, defs);
  }
  const nParams = fn.params.length;
  const paramRegToIdx = new Map();
  for (let pi = 0; pi < nParams; pi++) {
    const pr = fn.params[pi];
    if (typeof pr === 'string') paramRegToIdx.set(pr, pi);
  }
  const defCounts = new Map();
  for (const [, block] of fn.cfg.blocks) {
    const ins = block.instructions;
    for (let ii = 0; ii < ins.length; ii++) {
      const d = ins[ii].dest;
      if (d != null) defCounts.set(d, (defCounts.get(d) || 0) + 1);
    }
  }
  const reassigned = new Uint8Array(nParams);
  for (let pi = 0; pi < nParams; pi++) {
    if ((defCounts.get(fn.params[pi]) || 0) > 0) reassigned[pi] = 1;
  }
  const immutableCapRegs = new Set();
  if (Array.isArray(fn.captures)) {
    for (let ci = 0; ci < fn.captures.length; ci++) {
      const cap = fn.captures[ci];
      if (cap && !cap.boxed && typeof cap.innerReg === 'string' &&
          (defCounts.get(cap.innerReg) || 0) === 0 && !paramRegToIdx.has(cap.innerReg)) {
        immutableCapRegs.add(cap.innerReg);
      }
    }
  }
  const alwaysUsed = new Uint8Array(nParams);
  if (fn._finalSlotRegs) {
    for (const sk in fn._finalSlotRegs) {
      if (capturedKeys && !capturedKeys.has(sk)) continue;
      const pi = paramRegToIdx.get(fn._finalSlotRegs[sk]);
      if (pi !== undefined) alwaysUsed[pi] = 1;
    }
  }
  const resolveInputReg = (startReg) => {
    let cur = startReg;
    for (let depth = 0; depth < 6 && typeof cur === 'string'; depth++) {
      const pi = paramRegToIdx.get(cur);
      if (pi !== undefined) return reassigned[pi] ? null : { isCap: false, pi, reg: cur };
      if (immutableCapRegs.has(cur)) return { isCap: true, pi: -1, reg: cur };
      if (defCounts.get(cur) !== 1) return null;
      const d = defs.get(cur);
      if (!d || d.op !== OP.COPY) return null;
      cur = d.src;
    }
    return null;
  };
  const resolveConst = (startReg) => {
    let cur = startReg;
    for (let depth = 0; depth < 6 && typeof cur === 'string'; depth++) {
      if (defCounts.get(cur) !== 1) return null;
      const d = defs.get(cur);
      if (!d) return null;
      if (d.op === OP.CONST) {
        const v = d.value;
        if (v === null || (typeof v !== 'object' && typeof v !== 'function')) {
          return { value: v };
        }
        return null;
      }
      if (d.op === OP.UN_OP && d.operator === 'void') return { value: undefined };
      if (d.op === OP.COPY) { cur = d.src; continue; }
      return null;
    }
    return null;
  };
  const branchDeps = [];
  const bidToBranchIdx = new Map();
  for (const [bid, block] of fn.cfg.blocks) {
    const term = block.terminator;
    if (!term || term.op !== OP.BRANCH || typeof term.cond !== 'string') continue;
    if (term.trueTarget === term.falseTarget) continue;
    let cur = term.cond;
    let invert = false;
    let dep = null;
    for (let depth = 0; depth < 6 && typeof cur === 'string'; depth++) {
      const pi = paramRegToIdx.get(cur);
      if (pi !== undefined) {
        if (!reassigned[pi]) dep = { kind: 'truthy', isCap: false, pi, reg: cur, invert };
        break;
      }
      if (immutableCapRegs.has(cur)) {
        dep = { kind: 'truthy', isCap: true, pi: -1, reg: cur, invert };
        break;
      }
      if (defCounts.get(cur) !== 1) break;
      const d = defs.get(cur);
      if (!d) break;
      if (d.op === OP.COPY) { cur = d.src; continue; }
      if (d.op === OP.UN_OP && d.operator === '!') { invert = !invert; cur = d.operand; continue; }
      if (d.op === OP.BIN_OP && (d.operator === '===' || d.operator === '!==' ||
          d.operator === '==' || d.operator === '!=')) {
        const lp = resolveInputReg(d.left);
        const rc = lp ? resolveConst(d.right) : null;
        if (lp && rc) {
          dep = { kind: 'cmp', isCap: lp.isCap, pi: lp.pi, reg: lp.reg, op: d.operator, constVal: rc.value, invert };
          break;
        }
        const rp = resolveInputReg(d.right);
        const lc = rp ? resolveConst(d.left) : null;
        if (rp && lc) {
          dep = { kind: 'cmp', isCap: rp.isCap, pi: rp.pi, reg: rp.reg, op: d.operator, constVal: lc.value, invert };
          break;
        }
      }
      break;
    }
    if (dep) {
      bidToBranchIdx.set(bid, branchDeps.length);
      branchDeps.push(dep);
    }
  }
  const info = {
    nParams,
    paramRegToIdx,
    alwaysUsed,
    branchDeps,
    bidToBranchIdx,
    cache: new Map(),
  };
  fn._staticParamReachInfo = info;
  return info;
}

function evalStaticBranchDep(dep, calleeInit) {
  const raw = calleeInit ? D.getReg(calleeInit, dep.reg) : null;
  const v = raw || D.concrete(undefined);
  if (!v || v.kind === D.V.BOTTOM) return '?';
  if (dep.isCap && v.kind === D.V.OBJECT && v.objId && calleeInit && calleeInit.heap) {
    const c = D.overlayGetRaw(calleeInit.heap, v.objId);
    if (c && c.kind === 'ClosureCell') return '?';
  }
  let res = null;
  if (dep.kind === 'truthy') {
    res = D.truthiness(v);
  } else if (dep.kind === 'cmp') {
    const cv = dep.constVal;
    if (v.kind === D.V.CONCRETE && (v.value === null || (typeof v.value !== 'object' && typeof v.value !== 'function'))) {
      if (dep.op === '===') res = (v.value === cv);
      else if (dep.op === '!==') res = (v.value !== cv);
      else if (dep.op === '==') res = (v.value == cv); // eslint-disable-line eqeqeq
      else if (dep.op === '!=') res = (v.value != cv); // eslint-disable-line eqeqeq
    } else if ((cv === undefined || cv === null) && (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE)) {
      res = (dep.op === '!==' || dep.op === '!=');
    }
  }
  if (res === null) return '?';
  if (dep.invert) res = !res;
  return res ? '1' : '0';
}

function computeStaticUsedParams(fn, calleeInit, capturedKeys) {
  const info = getStaticParamReachInfo(fn, capturedKeys);
  if (!info) return null;
  const deps = info.branchDeps;
  let key = '';
  for (let i = 0; i < deps.length; i++) {
    key += evalStaticBranchDep(deps[i], calleeInit);
  }
  const cached = info.cache.get(key);
  if (cached !== undefined) return cached;
  const cfg = fn.cfg;
  const entry = cfg.entry;
  const used = new Uint8Array(info.alwaysUsed);
  const visited = new Set([entry]);
  const takenEdges = new Set();
  const queue = [entry];
  let qi = 0;
  while (qi < queue.length) {
    const bid = queue[qi++];
    const block = cfg.blocks.get(bid);
    if (!block) continue;
    let deadTarget = null;
    const bIdx = info.bidToBranchIdx.get(bid);
    if (bIdx !== undefined && key[bIdx] !== '?') {
      const term = block.terminator;
      const taken = key[bIdx] === '1';
      const liveTarget = taken ? term.trueTarget : term.falseTarget;
      const candDead = taken ? term.falseTarget : term.trueTarget;
      if (candDead !== liveTarget) {
        deadTarget = candDead;
        if (!deps[bIdx].isCap) used[deps[bIdx].pi] = 1;
      }
    }
    const succs = block.succs;
    if (succs) {
      for (let si = 0; si < succs.length; si++) {
        const s = succs[si];
        if (s === deadTarget) continue;
        takenEdges.add(bid + '\0' + s);
        if (!visited.has(s)) {
          visited.add(s);
          queue.push(s);
        }
      }
    }
  }
  const bodyUse = fn._blockBodyUse;
  const blockPhis = fn._blockPhis;
  const pMap = info.paramRegToIdx;
  for (const bid of visited) {
    const bu = bodyUse.get(bid);
    if (bu && bu.size > 0) {
      for (const r of bu) {
        const pi = pMap.get(r);
        if (pi !== undefined) used[pi] = 1;
      }
    }
    const phis = blockPhis.get(bid);
    if (phis && phis.length > 0) {
      for (let fi = 0; fi < phis.length; fi++) {
        const incList = phis[fi].incoming;
        if (!incList) continue;
        for (let ii = 0; ii < incList.length; ii++) {
          const inc = incList[ii];
          if (inc && takenEdges.has(inc.pred + '\0' + bid) && typeof inc.value === 'string') {
            const pi = pMap.get(inc.value);
            if (pi !== undefined) used[pi] = 1;
          }
        }
      }
    }
  }
  let allUsed = true;
  for (let pi = 0; pi < used.length; pi++) {
    if (!used[pi]) { allUsed = false; break; }
  }
  const result = allUsed ? null : used;
  info.cache.set(key, result);
  return result;
}

const _rootFrameReachableCache = new WeakMap();

function getRootFrameReachable(sf) {
  const cached = _rootFrameReachableCache.get(sf);
  if (cached !== undefined) return cached;
  const seen = new Set();
  const heap = sf && sf.rootHeap;
  if (!heap) {
    _rootFrameReachableCache.set(sf, seen);
    return seen;
  }
  const work = [];
  const valSeen = new Set();
  const pushVal = (v) => {
    if (!v || v.kind === D.V.BOTTOM || valSeen.has(v)) return;
    valSeen.add(v);
    if (v.kind === D.V.OBJECT && v.objId) {
      if (!seen.has(v.objId)) { seen.add(v.objId); work.push(v.objId); }
      return;
    }
    if (v.kind === D.V.CLOSURE) {
      if (v.fnCell && !seen.has(v.fnCell)) { seen.add(v.fnCell); work.push(v.fnCell); }
      if (Array.isArray(v.captures)) {
        for (let ci = 0; ci < v.captures.length; ci++) {
          const cap = v.captures[ci];
          if (!cap) continue;
          if (cap.value) pushVal(cap.value);
          if (cap.envCellId && !seen.has(cap.envCellId)) { seen.add(cap.envCellId); work.push(cap.envCellId); }
          if (cap.envCellIds && cap.envCellIds.size > 0) {
            for (const eid of cap.envCellIds) {
              if (!seen.has(eid)) { seen.add(eid); work.push(eid); }
            }
          }
        }
      }
      return;
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let vi = 0; vi < v.variants.length; vi++) pushVal(v.variants[vi]);
    }
  };
  if (Array.isArray(sf.argVals)) {
    for (let i = 0; i < sf.argVals.length; i++) pushVal(sf.argVals[i]);
  }
  if (sf.thisVal) pushVal(sf.thisVal);
  if (Array.isArray(sf.capVals)) {
    for (let i = 0; i < sf.capVals.length; i++) pushVal(sf.capVals[i]);
  }
  const builtinSeeds = ['builtin:Object.prototype', 'builtin:Array.prototype', 'builtin:Function.prototype'];
  for (let bi = 0; bi < builtinSeeds.length; bi++) {
    const bid = builtinSeeds[bi];
    if (D.overlayGetRaw(heap, bid) && !seen.has(bid)) { seen.add(bid); work.push(bid); }
  }
  while (work.length > 0) {
    const oid = work.pop();
    const cell = D.overlayGetRaw(heap, oid);
    if (!cell) continue;
    if (cell.fields) { for (const k in cell.fields) pushVal(cell.fields[k]); }
    if (cell.symbols) { for (const k in cell.symbols) pushVal(cell.symbols[k]); }
    if (cell.getters) { for (const k in cell.getters) pushVal(cell.getters[k]); }
    if (cell.setters) { for (const k in cell.setters) pushVal(cell.setters[k]); }
    if (cell.meta) {
      if (cell.meta.any) pushVal(cell.meta.any);
      if (cell.meta.computedWrite) pushVal(cell.meta.computedWrite);
      if (cell.meta.opaqueSource) pushVal(cell.meta.opaqueSource);
      if (cell.meta.protoOpaque) pushVal(cell.meta.protoOpaque);
    }
    if (typeof cell.proto === 'string' && !seen.has(cell.proto)) {
      seen.add(cell.proto); work.push(cell.proto);
    }
    if (cell.protos && cell.protos.size > 0) {
      for (const pid of cell.protos) {
        if (typeof pid === 'string' && !seen.has(pid)) { seen.add(pid); work.push(pid); }
      }
    }
  }
  _rootFrameReachableCache.set(sf, seen);
  return seen;
}

function snapshotAncestorRecCutoffs(callStack) {
  if (!callStack || callStack.length === 0) return null;
  let list = null;
  for (let i = 0; i < callStack.length; i++) {
    const f = callStack[i];
    const rf = f && f.recFixpoint;
    if (!rf) continue;
    if (!list) list = [];
    list.push({
      rf,
      funcId: f.funcId,
      argFnKey: f.argFnKey || '',
      count: rf.cutoffCount,
      obsCount: rf.obsCount || 0,
      hit: rf.cutoffHit,
      usedRet: rf.cutoffUsedRet,
      usedArgObj: rf.cutoffUsedArgObj,
      unseenKind: rf.unseenArgKindHit,
    });
  }
  return list;
}

function buildAncFrameSigsMap(ctx, callStack, calledFns, rootHeapUsedFns) {
  const map = new Map();
  if (!callStack || callStack.length === 0 || !calledFns || calledFns.size === 0) return map;
  for (let i = 0; i < callStack.length; i++) {
    const f = callStack[i];
    if (!f || !calledFns.has(f.funcId)) continue;
    const incRh = !!(rootHeapUsedFns && rootHeapUsedFns.has(f.funcId));
    let arr = map.get(f.funcId);
    if (!arr) { arr = []; map.set(f.funcId, arr); }
    arr.push(recFrameSig(ctx, f, incRh));
  }
  return map;
}

function snapshotCtxForRecPass(ctx) {
  const protoLens = ctx._protoWrites ? new Map() : null;
  if (ctx._protoWrites) {
    for (const [k, arr] of ctx._protoWrites) protoLens.set(k, arr ? arr.length : 0);
  }
  return {
    taintFlowsLen: ctx.taintFlows ? ctx.taintFlows.length : 0,
    emittedFlowKeys: ctx._emittedFlowsByKey ? new Set(ctx._emittedFlowsByKey.keys()) : null,
    flowEmitCount: ctx._flowEmitCount || 0,
    flowChangedCount: ctx._flowChangedCount || 0,
    taintEscapesLen: ctx.taintEscapes ? ctx.taintEscapes.length : 0,
    taintEscapeKeys: ctx._taintEscapesByKey ? new Set(ctx._taintEscapesByKey.keys()) : null,
    innerHtmlLen: ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0,
    walkedHtmlLen: ctx.walkedHtmlSites ? ctx.walkedHtmlSites.length : 0,
    callsLen: ctx.calls ? ctx.calls.length : 0,
    callKeys: ctx._callsByKey ? new Set(ctx._callsByKey.keys()) : null,
    domMutLen: ctx.domMutations ? ctx.domMutations.length : 0,
    domMutKeys: ctx._domMutationsByKey ? new Set(ctx._domMutationsByKey.keys()) : null,
    regCbsLen: ctx._registeredCallbacks ? ctx._registeredCallbacks.length : 0,
    regCbKeys: ctx._registeredCallbackKeys ? new Set(ctx._registeredCallbackKeys) : null,
    regCbBySiteKeys: ctx._registeredCallbackBySite ? new Set(ctx._registeredCallbackBySite.keys()) : null,
    regCbByBaseSiteKeys: ctx._registeredCallbackByBaseSite ? new Set(ctx._registeredCallbackByBaseSite.keys()) : null,
    protoLens,
    builtinProtoTouched: !!ctx._builtinProtoTouched,
    opaqueMetaMutated: !!ctx._opaqueMetaMutated,
    opaqueNonEnumMutated: !!ctx._opaqueNonEnumMutated,
    opaqueToStringTagMutated: !!ctx._opaqueToStringTagMutated,
    opaqueArrayNonIdxMutated: !!ctx._opaqueArrayNonIdxMutated,
    opaqueArraySparseMutated: !!ctx._opaqueArraySparseMutated,
    opaqueJsonPropMutated: !!ctx._opaqueJsonPropMutated,
    opaqueJsonTreeMutated: !!ctx._opaqueJsonTreeMutated,
    opaqueJsonOrProtoMutated: !!ctx._opaqueJsonOrProtoMutated,
    jsonEscapedObjIds: ctx._jsonEscapedObjIds ? new Set(ctx._jsonEscapedObjIds) : null,
    jsonOrProtoEscapedObjIds: ctx._jsonOrProtoEscapedObjIds ? new Set(ctx._jsonOrProtoEscapedObjIds) : null,
    opaqueCallMetaKeys: (ctx.profiler && ctx.profiler.opaqueCallMeta) ? new Set(ctx.profiler.opaqueCallMeta.keys()) : null,
    precisionEventKeys: (ctx.profiler && ctx.profiler.precisionEvents) ? new Set(ctx.profiler.precisionEvents.keys()) : null,
  };
}

function rollbackCtxForRecPass(ctx, snap) {
  if (!snap) return;
  if (ctx.taintFlows && ctx.taintFlows.length > snap.taintFlowsLen) ctx.taintFlows.length = snap.taintFlowsLen;
  if (ctx._emittedFlowsByKey && snap.emittedFlowKeys) {
    for (const k of Array.from(ctx._emittedFlowsByKey.keys())) {
      if (!snap.emittedFlowKeys.has(k)) ctx._emittedFlowsByKey.delete(k);
    }
  }
  ctx._flowEmitCount = snap.flowEmitCount;
  ctx._flowChangedCount = snap.flowChangedCount;
  ctx._recRollbackEpoch = (ctx._recRollbackEpoch || 0) + 1;
  if (ctx.taintEscapes && ctx.taintEscapes.length > snap.taintEscapesLen) ctx.taintEscapes.length = snap.taintEscapesLen;
  if (ctx._taintEscapesByKey && snap.taintEscapeKeys) {
    for (const k of Array.from(ctx._taintEscapesByKey.keys())) {
      if (!snap.taintEscapeKeys.has(k)) ctx._taintEscapesByKey.delete(k);
    }
  }
  if (ctx.innerHtmlAssignments && ctx.innerHtmlAssignments.length > snap.innerHtmlLen) ctx.innerHtmlAssignments.length = snap.innerHtmlLen;
  if (ctx.walkedHtmlSites && ctx.walkedHtmlSites.length > snap.walkedHtmlLen) ctx.walkedHtmlSites.length = snap.walkedHtmlLen;
  if (ctx.calls && ctx.calls.length > snap.callsLen) ctx.calls.length = snap.callsLen;
  if (ctx._callsByKey && snap.callKeys) {
    for (const k of Array.from(ctx._callsByKey.keys())) {
      if (!snap.callKeys.has(k)) ctx._callsByKey.delete(k);
    }
  }
  if (ctx.domMutations && ctx.domMutations.length > snap.domMutLen) ctx.domMutations.length = snap.domMutLen;
  if (ctx._domMutationsByKey && snap.domMutKeys) {
    for (const k of Array.from(ctx._domMutationsByKey.keys())) {
      if (!snap.domMutKeys.has(k)) ctx._domMutationsByKey.delete(k);
    }
  }
  if (ctx._registeredCallbacks && ctx._registeredCallbacks.length > snap.regCbsLen) ctx._registeredCallbacks.length = snap.regCbsLen;
  if (ctx._registeredCallbackKeys && snap.regCbKeys) {
    for (const k of Array.from(ctx._registeredCallbackKeys)) {
      if (!snap.regCbKeys.has(k)) ctx._registeredCallbackKeys.delete(k);
    }
  }
  if (ctx._registeredCallbackBySite && snap.regCbBySiteKeys) {
    for (const k of Array.from(ctx._registeredCallbackBySite.keys())) {
      if (!snap.regCbBySiteKeys.has(k)) ctx._registeredCallbackBySite.delete(k);
    }
  }
  if (ctx._registeredCallbackByBaseSite && snap.regCbByBaseSiteKeys) {
    for (const k of Array.from(ctx._registeredCallbackByBaseSite.keys())) {
      if (!snap.regCbByBaseSiteKeys.has(k)) ctx._registeredCallbackByBaseSite.delete(k);
    }
  }
  if (ctx._protoWrites) {
    if (!snap.protoLens) {
      ctx._protoWrites.clear();
    } else {
      for (const [k, arr] of Array.from(ctx._protoWrites.entries())) {
        if (!snap.protoLens.has(k)) {
          ctx._protoWrites.delete(k);
        } else {
          const prevLen = snap.protoLens.get(k);
          if (arr && arr.length > prevLen) {
            arr.length = prevLen;
            arr._ver = (arr._ver || 0) + 1;
          }
        }
      }
    }
  }
  if (ctx._protoReadCache) ctx._protoReadCache.clear();
  if (!snap.builtinProtoTouched) ctx._builtinProtoTouched = false;
  if (!snap.opaqueMetaMutated) ctx._opaqueMetaMutated = false;
  if (!snap.opaqueNonEnumMutated) ctx._opaqueNonEnumMutated = false;
  if (!snap.opaqueToStringTagMutated) ctx._opaqueToStringTagMutated = false;
  if (!snap.opaqueArrayNonIdxMutated) ctx._opaqueArrayNonIdxMutated = false;
  if (!snap.opaqueArraySparseMutated) ctx._opaqueArraySparseMutated = false;
  if (!snap.opaqueJsonPropMutated) ctx._opaqueJsonPropMutated = false;
  if (!snap.opaqueJsonTreeMutated) ctx._opaqueJsonTreeMutated = false;
  if (!snap.opaqueJsonOrProtoMutated) ctx._opaqueJsonOrProtoMutated = false;
  if (ctx._jsonEscapedObjIds && snap.jsonEscapedObjIds) {
    for (const k of Array.from(ctx._jsonEscapedObjIds)) {
      if (!snap.jsonEscapedObjIds.has(k)) ctx._jsonEscapedObjIds.delete(k);
    }
  }
  if (ctx._jsonEscapedLastCell) ctx._jsonEscapedLastCell.clear();
  if (ctx._jsonOrProtoEscapedObjIds && snap.jsonOrProtoEscapedObjIds) {
    for (const k of Array.from(ctx._jsonOrProtoEscapedObjIds)) {
      if (!snap.jsonOrProtoEscapedObjIds.has(k)) ctx._jsonOrProtoEscapedObjIds.delete(k);
    }
  }
  if (ctx._jsonOrProtoEscapedLastCell) ctx._jsonOrProtoEscapedLastCell.clear();
  if (ctx.profiler && ctx.profiler.opaqueCallMeta && snap.opaqueCallMetaKeys) {
    for (const k of Array.from(ctx.profiler.opaqueCallMeta.keys())) {
      if (!snap.opaqueCallMetaKeys.has(k)) ctx.profiler.opaqueCallMeta.delete(k);
    }
  }
  if (ctx.profiler && ctx.profiler.precisionEvents && snap.precisionEventKeys) {
    for (const k of Array.from(ctx.profiler.precisionEvents.keys())) {
      if (!snap.precisionEventKeys.has(k)) ctx.profiler.precisionEvents.delete(k);
    }
  }
}

const _valHasRefinedPropsCache = new WeakMap();
function valueHasRefinedProps(root) {
  if (!root || typeof root !== 'object') return false;
  if (root.refinedProps) return true;
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return false;
  const hit = _valHasRefinedPropsCache.get(root);
  if (hit !== undefined) return hit;
  const st = [root];
  const seen = new Set();
  let found = false;
  while (st.length > 0) {
    const v = st.pop();
    if (!v || seen.has(v)) continue;
    seen.add(v);
    if (v.refinedProps) { found = true; break; }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      const subHit = _valHasRefinedPropsCache.get(v);
      if (subHit === true) { found = true; break; }
      if (subHit === false) continue;
      for (let i = 0; i < v.variants.length; i++) st.push(v.variants[i]);
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let i = 0; i < v.captures.length; i++) {
        const cv = v.captures[i] && v.captures[i].value;
        if (cv) st.push(cv);
      }
    }
  }
  _valHasRefinedPropsCache.set(root, found);
  return found;
}

// Returns true iff `root` carries a `refinedProps` map whose liveness was
// epoch-bound to `entryMutCount` at call entry. Permanent refinements (absent
// from `ctx._refinementEpoch`) stay live forever and already-expired ones
// (`epoch < entryMutCount`) stay dead forever because `ctx._mutCount` is
// strictly monotonic, so neither depends on `requiredMutCount === entryMutCount`.
function valueHasLiveEpochRefinedProps(ctx, root, entryMutCount) {
  if (!ctx || !ctx._hasRefinements || !ctx._refinementEpoch || !root || typeof root !== 'object') return false;
  if (!valueHasRefinedProps(root)) return false;
  const epMap = ctx._refinementEpoch;
  if (root.refinedProps && epMap.get(root.refinedProps) === entryMutCount) return true;
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return false;
  const st = [root];
  const seen = new Set();
  while (st.length > 0) {
    const v = st.pop();
    if (!v || seen.has(v)) continue;
    seen.add(v);
    if (v.refinedProps && epMap.get(v.refinedProps) === entryMutCount) return true;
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
}

// Compact iterative signature of flow-attribution metadata (`provenance`,
// `_via`, `assumptionIds`, `blobInfo`) excluded from `valueFingerprint(..., true)`.
// Used exclusively to validate `exactFlowOnly` cached summaries whose callee
// invoked `emitTaintFlow` as a proven no-op.
function valueFlowMetaSig(root) {
  if (!root || root.kind === D.V.BOTTOM) return '';
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE &&
      (!root.labels || root.labels.size === 0) &&
      !root.blobInfo && !root.resolutionValue && !root.rejectionValue) {
    return '';
  }
  const seen = new Set();
  const stack = [root];
  const parts = [];
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || v.kind === D.V.BOTTOM || seen.has(v)) continue;
    seen.add(v);
    if ((v.labels && v.labels.size > 0) || v.blobInfo) {
      let provPart = '';
      if (v.provenance && v.provenance.length > 0) {
        const ps = [];
        for (let pi = 0; pi < v.provenance.length; pi++) {
          const p = v.provenance[pi];
          ps.push(p ? ((p.file || '') + ':' + (p.pos != null ? p.pos : '?')) : '?');
        }
        provPart = ps.join(',');
      }
      let viaPart = '';
      if (v._via && v._via.length > 0) {
        const vs = [];
        for (let vi = 0; vi < v._via.length; vi++) vs.push(D.viaStepKey(v._via[vi]));
        vs.sort();
        viaPart = vs.join(',');
      }
      const idsPart = (v.assumptionIds && v.assumptionIds.length > 0) ? v.assumptionIds.join(',') : '';
      const blobPart = v.blobInfo
        ? ((v.blobInfo.kind || '') + ':' + (v.blobInfo.contentFormula ? v.blobInfo.contentFormula.expr : ''))
        : '';
      parts.push(provPart + '|' + viaPart + '|' + idsPart + '|' + blobPart);
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let vi = v.variants.length - 1; vi >= 0; vi--) {
        if (v.variants[vi]) stack.push(v.variants[vi]);
      }
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      for (let ci = v.captures.length - 1; ci >= 0; ci--) {
        if (v.captures[ci] && v.captures[ci].value) stack.push(v.captures[ci].value);
      }
    } else if (v.kind === D.V.OPAQUE) {
      if (v.rejectionValue) stack.push(v.rejectionValue);
      if (v.resolutionValue) stack.push(v.resolutionValue);
    }
  }
  return parts.length > 0 ? parts.join(';') : '';
}

function cellsFlowMetaEqual(ca, cb) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
    const mName = D.CELL_VALUE_MAPS[mi];
    const ma = ca[mName];
    const mb = cb[mName];
    if (ma === mb) continue;
    if (!ma || !mb) return false;
    for (const k in ma) {
      if (!Object.prototype.hasOwnProperty.call(ma, k)) continue;
      if (!Object.prototype.hasOwnProperty.call(mb, k)) return false;
      if (ma[k] === mb[k]) continue;
      if (valueFlowMetaSig(ma[k]) !== valueFlowMetaSig(mb[k])) return false;
    }
  }
  return true;
}

function createRecPassObs() {
  return {
    ret: null,
    argWrites: new Map(),
    argWriteKeys: new Map(),
    argProtoMutated: new Map(),
    argSymMutated: new Map(),
    seenArgKinds: new Map(),
    cells: new Map(),
    unsafeMeta: false,
    hadNormalReturn: false,
  };
}

function cloneRecPassObs(obs) {
  const argProtoMutated = new Map();
  for (const [pi, pm] of obs.argProtoMutated) {
    argProtoMutated.set(pi, {
      protoIds: new Set(pm.protoIds),
      protoUnknown: !!pm.protoUnknown,
      protoOpaque: pm.protoOpaque || null,
      protoUnbounded: !!pm.protoUnbounded,
    });
  }
  const argSymMutated = new Map();
  for (const [pi, sm] of obs.argSymMutated) {
    argSymMutated.set(pi, {
      syms: new Map(sm.syms),
      anySymbol: sm.anySymbol || null,
    });
  }
  const seenArgKinds = new Map();
  for (const [pi, sk] of obs.seenArgKinds) seenArgKinds.set(pi, new Set(sk));
  return {
    ret: obs.ret,
    argWrites: new Map(obs.argWrites),
    argWriteKeys: new Map(obs.argWriteKeys),
    argProtoMutated,
    argSymMutated,
    seenArgKinds,
    cells: new Map(obs.cells),
    unsafeMeta: !!obs.unsafeMeta,
    hadNormalReturn: !!obs.hadNormalReturn,
  };
}

function mergeRecPassObs(dst, src, typeDB) {
  if (!dst || !src) return;
  if (src.unsafeMeta) dst.unsafeMeta = true;
  if (src.hadNormalReturn) dst.hadNormalReturn = true;
  if (src.ret && src.ret.kind !== D.V.BOTTOM) {
    dst.ret = dst.ret ? D.join(dst.ret, src.ret, typeDB) : src.ret;
  }
  for (const [pi, v] of src.argWrites) {
    const pv = dst.argWrites.get(pi);
    dst.argWrites.set(pi, pv ? D.join(pv, v, typeDB) : v);
  }
  for (const [pi, kv] of src.argWriteKeys) {
    const pk = dst.argWriteKeys.get(pi);
    dst.argWriteKeys.set(pi, pk ? D.join(pk, kv, typeDB) : kv);
  }
  for (const [pi, pm] of src.argProtoMutated) {
    let dm = dst.argProtoMutated.get(pi);
    if (!dm) {
      dm = { protoIds: new Set(pm.protoIds), protoUnknown: !!pm.protoUnknown, protoOpaque: pm.protoOpaque || null, protoUnbounded: !!pm.protoUnbounded };
      dst.argProtoMutated.set(pi, dm);
    } else {
      for (const pid of pm.protoIds) dm.protoIds.add(pid);
      if (pm.protoUnknown) dm.protoUnknown = true;
      if (pm.protoUnbounded) { dm.protoUnbounded = true; dm.protoOpaque = null; }
      else if (!dm.protoUnbounded && pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM) {
        dm.protoOpaque = dm.protoOpaque ? D.join(dm.protoOpaque, pm.protoOpaque, typeDB) : pm.protoOpaque;
      }
    }
  }
  for (const [pi, sm] of src.argSymMutated) {
    let dm = dst.argSymMutated.get(pi);
    if (!dm) {
      dm = { syms: new Map(sm.syms), anySymbol: sm.anySymbol || null };
      dst.argSymMutated.set(pi, dm);
    } else {
      for (const [sk, sv] of sm.syms) {
        const ps = dm.syms.get(sk);
        dm.syms.set(sk, ps ? D.join(ps, sv, typeDB) : sv);
      }
      if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
        dm.anySymbol = dm.anySymbol ? D.join(dm.anySymbol, sm.anySymbol, typeDB) : sm.anySymbol;
      }
    }
  }
  for (const [pi, sk] of src.seenArgKinds) {
    let dk = dst.seenArgKinds.get(pi);
    if (!dk) { dk = new Set(); dst.seenArgKinds.set(pi, dk); }
    for (const k of sk) dk.add(k);
  }
  for (const [oid, c] of src.cells) {
    const pc = dst.cells.get(oid);
    dst.cells.set(oid, pc ? D.joinObject(pc, c, null, null, { typeDB }, D.join) : c);
  }
}

function collectRecReachableCells(rootVal, heap, outCells, typeDB) {
  if (!rootVal || !heap) return;
  const valStack = [rootVal];
  const seenVals = new Set();
  const seenOids = new Set();
  while (valStack.length > 0) {
    const v = valStack.pop();
    if (!v || v.kind === D.V.BOTTOM || seenVals.has(v)) continue;
    seenVals.add(v);
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) valStack.push(v.variants[i]);
      continue;
    }
    if (v.kind !== D.V.OBJECT || !v.objId || typeof v.objId !== 'string') continue;
    if (v.objId.startsWith('builtin:') || v.objId.startsWith('dom:') || v.objId.startsWith('env:')) continue;
    if (seenOids.has(v.objId)) continue;
    seenOids.add(v.objId);
    const c = D.overlayGetRaw(heap, v.objId);
    if (!c) continue;
    const prev = outCells.get(v.objId);
    outCells.set(v.objId, prev ? D.joinObject(prev, c, null, null, { typeDB }, D.join) : c);
    if (c.fields) {
      for (const k in c.fields) valStack.push(c.fields[k]);
    }
    if (c.meta) {
      if (c.meta.any) valStack.push(c.meta.any);
      if (c.meta.computedWrite) valStack.push(c.meta.computedWrite);
    }
  }
}

function recordRecPassObservation(obs, preHeap, exitHeap, thisVal, args, retVal, alwaysThrows, typeDB) {
  if (!obs) return;
  if (!alwaysThrows) {
    obs.hadNormalReturn = true;
    if (retVal && retVal.kind !== D.V.BOTTOM) {
      obs.ret = obs.ret ? D.join(obs.ret, retVal, typeDB) : retVal;
      if (exitHeap) collectRecReachableCells(retVal, exitHeap, obs.cells, typeDB);
    }
  }
  const inspectArg = (pi, argVal) => {
    if (!argVal || argVal.kind === D.V.BOTTOM) return;
    const variants = D.disjunctVariants(argVal);
    for (let vi = 0; vi < variants.length; vi++) {
      const vv = variants[vi];
      if (!vv || vv.kind !== D.V.OBJECT || !vv.objId) continue;
      const oid = vv.objId;
      const preC = preHeap ? D.overlayGetRaw(preHeap, oid) : null;
      const postC = exitHeap ? D.overlayGetRaw(exitHeap, oid) : null;
      const rawKind = (preC && preC.kind) || (postC && postC.kind) || null;
      const kind = rawKind === 'object' ? 'Object' : rawKind;
      if (kind) {
        let sk = obs.seenArgKinds.get(pi);
        if (!sk) { sk = new Set(); obs.seenArgKinds.set(pi, sk); }
        sk.add(kind);
      }
      if (!postC || postC === preC) continue;
      const postHasGetters = !!(postC.getters && Object.keys(postC.getters).length > 0);
      const postHasSetters = !!(postC.setters && Object.keys(postC.setters).length > 0);
      const postHasSymGetters = !!(postC.symbolGetters && Object.keys(postC.symbolGetters).length > 0);
      const postHasSymSetters = !!(postC.symbolSetters && Object.keys(postC.symbolSetters).length > 0);
      const protoChanged = preC
        ? (postC.proto !== preC.proto || postC.protos !== preC.protos || postC.protoUnknown !== preC.protoUnknown ||
           D.cellMeta(postC, 'protoOpaque') !== D.cellMeta(preC, 'protoOpaque'))
        : !!(postC.protoUnknown || D.cellMeta(postC, 'protoOpaque'));
      if ((postHasGetters && postC.getters !== (preC && preC.getters)) ||
          (postHasSetters && postC.setters !== (preC && preC.setters)) ||
          (postHasSymGetters && postC.symbolGetters !== (preC && preC.symbolGetters)) ||
          (postHasSymSetters && postC.symbolSetters !== (preC && preC.symbolSetters)) ||
          (D.cellMeta(postC, 'hasAccessor') && !(preC && D.cellMeta(preC, 'hasAccessor')))) {
        obs.unsafeMeta = true;
      }
      if (obs.argSymMutated) {
        const preSyms = (preC && preC.symbols) || null;
        if (postC.symbols && postC.symbols !== preSyms) {
          for (const sk in postC.symbols) {
            const postSv = postC.symbols[sk];
            const preSv = preSyms ? preSyms[sk] : undefined;
            if (postSv && postSv !== preSv && postSv.kind !== D.V.BOTTOM) {
              let sm = obs.argSymMutated.get(pi);
              if (!sm) { sm = { syms: new Map(), anySymbol: null }; obs.argSymMutated.set(pi, sm); }
              const curSv = sm.syms.get(sk);
              sm.syms.set(sk, curSv ? D.join(curSv, postSv, typeDB) : postSv);
              if (exitHeap) collectRecReachableCells(postSv, exitHeap, obs.cells, typeDB);
            }
          }
        }
        const postAnySym = D.cellMeta(postC, 'anySymbol');
        const preAnySym = preC ? D.cellMeta(preC, 'anySymbol') : undefined;
        if (postAnySym && postAnySym !== preAnySym && postAnySym.kind !== D.V.BOTTOM) {
          let sm = obs.argSymMutated.get(pi);
          if (!sm) { sm = { syms: new Map(), anySymbol: null }; obs.argSymMutated.set(pi, sm); }
          sm.anySymbol = sm.anySymbol ? D.join(sm.anySymbol, postAnySym, typeDB) : postAnySym;
          if (exitHeap) collectRecReachableCells(postAnySym, exitHeap, obs.cells, typeDB);
        }
      }
      if (protoChanged && obs.argProtoMutated) {
        let pm = obs.argProtoMutated.get(pi);
        if (!pm) {
          pm = { protoIds: new Set(), protoUnknown: false, protoUnbounded: false, protoOpaque: null };
          obs.argProtoMutated.set(pi, pm);
        }
        if (postC.protoUnknown) pm.protoUnknown = true;
        const postProtos = D.cellProtos(postC);
        for (let ppi = 0; ppi < postProtos.length; ppi++) pm.protoIds.add(postProtos[ppi]);
        const postPO = D.cellMeta(postC, 'protoOpaque');
        if (postC.protoUnknown && !(postPO && postPO.kind !== D.V.BOTTOM)) {
          pm.protoUnbounded = true;
          pm.protoOpaque = null;
        } else if (!pm.protoUnbounded && postPO && postPO.kind !== D.V.BOTTOM) {
          pm.protoOpaque = pm.protoOpaque ? D.join(pm.protoOpaque, postPO, typeDB) : postPO;
          if (exitHeap) collectRecReachableCells(postPO, exitHeap, obs.cells, typeDB);
        }
      }
      let written = null;
      let writtenKey = null;
      let wroteDynKeyUnknown = false;
      if (postC.fields) {
        for (const k in postC.fields) {
          if (postC.kind === 'Array' && k === 'length') continue;
          const postV = postC.fields[k];
          const preV = (preC && preC.fields) ? preC.fields[k] : undefined;
          if (postV && postV !== preV && postV.kind !== D.V.BOTTOM) {
            written = written ? D.join(written, postV, typeDB) : postV;
            const kv = D.concrete(k, 'string', postC.origin);
            writtenKey = writtenKey ? D.join(writtenKey, kv, typeDB) : kv;
          }
        }
      }
      if (postC.meta) {
        for (let mi = 0; mi < 2; mi++) {
          const mk = mi === 0 ? 'any' : 'computedWrite';
          const postM = postC.meta[mk];
          const preM = (preC && preC.meta) ? preC.meta[mk] : undefined;
          if (postM && postM !== preM && postM.kind !== D.V.BOTTOM) {
            written = written ? D.join(written, postM, typeDB) : postM;
            if (mk === 'computedWrite') {
              const cwk = postC.meta.computedWriteKey;
              if (cwk && cwk.kind !== D.V.BOTTOM) {
                writtenKey = writtenKey ? D.join(writtenKey, cwk, typeDB) : cwk;
              } else {
                wroteDynKeyUnknown = true;
              }
            }
          }
        }
      }
      if (written) {
        const prevW = obs.argWrites.get(pi);
        obs.argWrites.set(pi, prevW ? D.join(prevW, written, typeDB) : written);
        if (obs.argWriteKeys) {
          if (wroteDynKeyUnknown) {
            obs.argWriteKeys.set(pi, null);
          } else if (writtenKey && obs.argWriteKeys.get(pi) !== null) {
            const prevK = obs.argWriteKeys.get(pi);
            obs.argWriteKeys.set(pi, prevK ? D.join(prevK, writtenKey, typeDB) : writtenKey);
          }
        }
        if (exitHeap) collectRecReachableCells(written, exitHeap, obs.cells, typeDB);
      }
    }
  };
  if (thisVal) inspectArg(-1, thisVal);
  if (args) {
    for (let ai = 0; ai < args.length; ai++) inspectArg(ai, args[ai]);
  }
}

function recCellSubsumes(newCell, oldCell, typeDB, diag) {
  if (newCell === oldCell) return true;
  if (!newCell) return true;
  if (!oldCell) { if (diag) diag.reason = 'missingOldCell'; return false; }
  if (newCell.kind !== oldCell.kind) { if (diag) diag.reason = 'kind:' + newCell.kind + '!==' + oldCell.kind; return false; }
  if (newCell.getters !== oldCell.getters || newCell.setters !== oldCell.setters) {
    if (diag) diag.reason = 'metaDiff(g=' + (newCell.getters !== oldCell.getters) + ',s=' + (newCell.setters !== oldCell.setters) + ')';
    return false;
  }
  if (newCell.protoUnknown && !oldCell.protoUnknown) {
    if (diag) diag.reason = 'metaDiff(pu=true)';
    return false;
  }
  if (newCell.proto !== oldCell.proto || newCell.protos !== oldCell.protos) {
    const newProtos = D.cellProtos(newCell);
    const oldProtos = D.cellProtos(oldCell);
    for (let pi = 0; pi < newProtos.length; pi++) {
      if (oldProtos.indexOf(newProtos[pi]) === -1) {
        if (diag) diag.reason = 'metaDiff(p=true)';
        return false;
      }
    }
  }
  const newPo = newCell.meta && newCell.meta.protoOpaque;
  if (newPo && newPo.kind !== D.V.BOTTOM) {
    const oldPo = oldCell.meta && oldCell.meta.protoOpaque;
    if (!oldPo || !D.leq(newPo, oldPo, typeDB, null, true)) {
      if (diag) diag.reason = 'meta:protoOpaque';
      return false;
    }
  }
  if (newCell.fields) {
    for (const k in newCell.fields) {
      const nv = newCell.fields[k];
      if (!nv || nv.kind === D.V.BOTTOM) continue;
      const ov = oldCell.fields ? oldCell.fields[k] : undefined;
      if (ov) {
        if (!D.leq(nv, ov, typeDB, null, true)) { if (diag) diag.reason = 'field:' + k; return false; }
      } else {
        const isArrIdx = (oldCell.kind === 'Array' || oldCell.kind === 'TypedArray' || oldCell.kind === 'Arguments') &&
          /^(?:0|[1-9]\d*)$/.test(k) && Number(k) < 4294967295;
        const anyVal = oldCell.meta && (isArrIdx || oldCell.meta.widened) ? oldCell.meta.any : null;
        const cw = oldCell.meta && oldCell.meta.computedWrite;
        const covered = (anyVal && D.leq(nv, anyVal, typeDB, null, true)) ||
          (cw && D.leq(nv, cw, typeDB, null, true));
        if (!covered) { if (diag) diag.reason = 'newField:' + k; return false; }
      }
    }
  }
  if (newCell.meta) {
    for (let mi = 0; mi < 2; mi++) {
      const mk = mi === 0 ? 'any' : 'computedWrite';
      const nm = newCell.meta[mk];
      if (!nm || nm.kind === D.V.BOTTOM) continue;
      const om = oldCell.meta ? oldCell.meta[mk] : undefined;
      if (!om || !D.leq(nm, om, typeDB, null, true)) { if (diag) diag.reason = 'meta:' + mk; return false; }
    }
  }
  return true;
}

function recSummarySubsumes(obs, prevSummary, typeDB, diag) {
  if (!obs || !prevSummary || obs.unsafeMeta) {
    if (diag) diag.reason = obs && obs.unsafeMeta ? 'unsafeMeta' : 'noSummary';
    return false;
  }
  if (obs.ret && obs.ret.kind !== D.V.BOTTOM) {
    if (!prevSummary.ret || !D.leq(obs.ret, prevSummary.ret, typeDB, null, true)) {
      if (diag) diag.reason = 'retNotSubsumed';
      return false;
    }
  }
  for (const [pi, v] of obs.argWrites) {
    const pv = prevSummary.argWrites.get(pi);
    if (!pv || !D.leq(v, pv, typeDB, null, true)) {
      if (diag) diag.reason = 'argWrite:' + pi;
      return false;
    }
  }
  if (obs.argProtoMutated) {
    for (const [pi, pm] of obs.argProtoMutated) {
      const prevPm = prevSummary.argProtoMutated && prevSummary.argProtoMutated.get(pi);
      if (!prevPm) { if (diag) diag.reason = 'argProto:' + pi; return false; }
      if (pm.protoUnknown && !prevPm.protoUnknown) { if (diag) diag.reason = 'argProtoUnknown:' + pi; return false; }
      if (pm.protoUnbounded && !prevPm.protoUnbounded) { if (diag) diag.reason = 'argProtoUnbounded:' + pi; return false; }
      for (const pid of pm.protoIds) {
        if (!prevPm.protoIds.has(pid)) { if (diag) diag.reason = 'argProtoId:' + pi; return false; }
      }
      if (!prevPm.protoUnbounded && pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM) {
        if (!prevPm.protoOpaque || !D.leq(pm.protoOpaque, prevPm.protoOpaque, typeDB, null, true)) {
          if (diag) diag.reason = 'argProtoOpaque:' + pi;
          return false;
        }
      }
    }
  }
  if (obs.argSymMutated) {
    for (const [pi, sm] of obs.argSymMutated) {
      const prevSm = prevSummary.argSymMutated && prevSummary.argSymMutated.get(pi);
      if (!prevSm) { if (diag) diag.reason = 'argSym:' + pi; return false; }
      for (const [sk, sv] of sm.syms) {
        const psv = prevSm.syms && prevSm.syms.get(sk);
        if (!psv || !D.leq(sv, psv, typeDB, null, true)) {
          if (diag) diag.reason = 'argSymKey:' + pi + ':' + sk;
          return false;
        }
      }
      if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
        if (!prevSm.anySymbol || !D.leq(sm.anySymbol, prevSm.anySymbol, typeDB, null, true)) {
          if (diag) diag.reason = 'argAnySym:' + pi;
          return false;
        }
      }
    }
  }
  for (const [oid, c] of obs.cells) {
    const pc = prevSummary.cells.get(oid);
    if (!pc) {
      if (diag) diag.reason = 'newCell:' + oid;
      return false;
    }
    const cDiag = diag ? { reason: null } : null;
    if (!recCellSubsumes(c, pc, typeDB, cDiag)) {
      if (diag) diag.reason = 'cell:' + oid + ':' + cDiag.reason;
      return false;
    }
  }
  return true;
}

function isEmptyPlainRecCell(c) {
  if (!c) return true;
  if (c.meta && (c.meta.any || c.meta.computedWrite)) return false;
  if (c.fields) {
    for (const k in c.fields) {
      if (c.kind === 'Array' && k === 'length') {
        const lv = c.fields.length;
        if (lv && lv.kind === D.V.CONCRETE && lv.value === 0) continue;
      }
      return false;
    }
  }
  return true;
}

function widenRecSummary(prev, obs, typeDB) {
  const combineVal = (oldV, newV) => {
    if (!oldV || oldV.kind === D.V.BOTTOM) return newV || null;
    if (!newV || newV.kind === D.V.BOTTOM) return oldV;
    if (D.leq(newV, oldV, typeDB, null, true)) return oldV;
    return D.widen(oldV, newV, typeDB);
  };
  const ret = combineVal(prev.ret, obs.ret);
  const argWrites = new Map();
  for (const [pi, v] of prev.argWrites) argWrites.set(pi, v);
  for (const [pi, v] of obs.argWrites) argWrites.set(pi, combineVal(argWrites.get(pi), v));
  const argWriteKeys = new Map();
  if (prev.argWriteKeys) {
    for (const [pi, k] of prev.argWriteKeys) argWriteKeys.set(pi, k);
  }
  if (obs.argWriteKeys) {
    for (const [pi, k] of obs.argWriteKeys) {
      if (k === null || argWriteKeys.get(pi) === null) argWriteKeys.set(pi, null);
      else argWriteKeys.set(pi, combineVal(argWriteKeys.get(pi), k));
    }
  }
  const argProtoMutated = new Map();
  const mergePm = (pi, pm) => {
    const pmUnbounded = !!(pm.protoUnbounded || (pm.protoUnknown && !(pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM)));
    let dst = argProtoMutated.get(pi);
    if (!dst) {
      dst = {
        protoIds: new Set(pm.protoIds),
        protoUnknown: !!pm.protoUnknown,
        protoUnbounded: pmUnbounded,
        protoOpaque: pmUnbounded ? null : (pm.protoOpaque || null),
      };
      argProtoMutated.set(pi, dst);
      return;
    }
    if (pm.protoUnknown) dst.protoUnknown = true;
    for (const pid of pm.protoIds) dst.protoIds.add(pid);
    if (pmUnbounded) {
      dst.protoUnbounded = true;
      dst.protoOpaque = null;
    } else if (!dst.protoUnbounded) {
      dst.protoOpaque = combineVal(dst.protoOpaque, pm.protoOpaque);
    }
  };
  if (prev.argProtoMutated) for (const [pi, pm] of prev.argProtoMutated) mergePm(pi, pm);
  if (obs.argProtoMutated) for (const [pi, pm] of obs.argProtoMutated) mergePm(pi, pm);
  const argSymMutated = new Map();
  const mergeSm = (pi, sm) => {
    let dst = argSymMutated.get(pi);
    if (!dst) {
      dst = { syms: new Map(), anySymbol: null };
      argSymMutated.set(pi, dst);
    }
    for (const [sk, sv] of sm.syms) {
      dst.syms.set(sk, combineVal(dst.syms.get(sk), sv));
    }
    if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
      dst.anySymbol = combineVal(dst.anySymbol, sm.anySymbol);
    }
  };
  if (prev.argSymMutated) for (const [pi, sm] of prev.argSymMutated) mergeSm(pi, sm);
  if (obs.argSymMutated) for (const [pi, sm] of obs.argSymMutated) mergeSm(pi, sm);
  const seenArgKinds = new Map();
  for (const [pi, sk] of prev.seenArgKinds) seenArgKinds.set(pi, new Set(sk));
  for (const [pi, sk] of obs.seenArgKinds) {
    let dst = seenArgKinds.get(pi);
    if (!dst) { dst = new Set(); seenArgKinds.set(pi, dst); }
    for (const k of sk) dst.add(k);
  }
  const cells = new Map();
  for (const [oid, c] of prev.cells) cells.set(oid, c);
  for (const [oid, c] of obs.cells) {
    let pc = cells.get(oid);
    let fromPeer = false;
    if ((!pc || isEmptyPlainRecCell(pc)) && typeof oid === 'string' && oid.endsWith('~1')) {
      const basePc = cells.get(oid.slice(0, -2));
      if (basePc && !isEmptyPlainRecCell(basePc)) { pc = basePc; fromPeer = true; }
    }
    if (!pc || isEmptyPlainRecCell(pc)) {
      cells.set(oid, c);
    } else if (!recCellSubsumes(c, pc, typeDB)) {
      cells.set(oid, D.joinObject(pc, c, null, null, { typeDB }, D.widen));
    } else if (fromPeer) {
      cells.set(oid, pc);
    }
  }
  return {
    ret,
    argWrites,
    argWriteKeys,
    argProtoMutated,
    argSymMutated,
    seenArgKinds,
    cells,
    unsafeMeta: !!(prev.unsafeMeta || obs.unsafeMeta),
    hadNormalReturn: !!(prev.hadNormalReturn || obs.hadNormalReturn),
  };
}

function materializeRecSummaryVal(state, val, cells, recChain, extraLabels) {
  if (!val || val.kind === D.V.BOTTOM) return { state, value: val };
  let outVal = val;
  if (recChain && recChain.length > 0) {
    outVal = D.withAssumptionIds(outVal, recChain);
  }
  // Seed any missing cross-branch cells referenced by `val` into `state.heap`,
  // and collect labels already present in `val` / its reachable cells so we
  // only stamp `extraLabels` that are genuinely new (avoiding spurious taint
  // on clean ObjectRefs when taint is already carried on their payload).
  const presentLabels = new Set();
  const valStack = [outVal];
  const seenVals = new Set();
  const seenOids = new Set();
  while (valStack.length > 0) {
    const v = valStack.pop();
    if (!v || v.kind === D.V.BOTTOM || seenVals.has(v)) continue;
    seenVals.add(v);
    if (v.labels && v.labels.size > 0) {
      for (const l of v.labels) presentLabels.add(l);
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) valStack.push(v.variants[i]);
      continue;
    }
    if (v.kind !== D.V.OBJECT || !v.objId || seenOids.has(v.objId)) continue;
    seenOids.add(v.objId);
    let c = D.overlayGetRaw(state.heap, v.objId);
    if (!c && cells && cells.has(v.objId)) {
      c = cells.get(v.objId);
      state = D.withHeap(state, D.overlaySet(state.heap, v.objId, c));
    }
    if (c) {
      if (c.fields) {
        for (const k in c.fields) valStack.push(c.fields[k]);
      }
      if (c.meta) {
        if (c.meta.any) valStack.push(c.meta.any);
        if (c.meta.computedWrite) valStack.push(c.meta.computedWrite);
      }
    }
  }
  if (extraLabels && extraLabels.size > 0) {
    let missing = null;
    for (const l of extraLabels) {
      if (!presentLabels.has(l)) {
        if (!missing) missing = new Set();
        missing.add(l);
      }
    }
    if (missing && missing.size > 0) {
      outVal = D.withLabels(outVal, missing);
    }
  }
  return { state, value: outVal };
}

function isDefinitelyNonCallableVal(val) {
  if (!val || val.kind === D.V.BOTTOM) return true;
  const vs = D.disjunctVariants(val);
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE) {
      if (typeof v.value === 'function') return false;
      continue;
    }
    if (v.kind === D.V.ONE_OF) {
      if (!Array.isArray(v.values) || v.values.some(x => typeof x === 'function')) return false;
      continue;
    }
    if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) continue;
    if (v.kind === D.V.OPAQUE && (
        v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
        v.typeName === 'BigInt' || v.typeName === 'Symbol')) continue;
    return false;
  }
  return true;
}

const READ_ONLY_BUILTIN_METHODS = Object.freeze({
  Object: new Set([
    'keys', 'values', 'entries', 'getOwnPropertyNames', 'getOwnPropertySymbols',
    'getOwnPropertyDescriptor', 'getOwnPropertyDescriptors', 'getPrototypeOf',
    'is', 'hasOwn', 'isExtensible', 'isFrozen', 'isSealed',
    'hasOwnProperty', 'propertyIsEnumerable', 'isPrototypeOf', 'toString', 'valueOf',
  ]),
  Array: new Set(['isArray']),
  Reflect: new Set([
    'get', 'has', 'ownKeys', 'getOwnPropertyDescriptor', 'getPrototypeOf', 'isExtensible',
  ]),
});

// Returns `false` iff calling `calleeVal` with `arg` at index `ak` can never
// mutate `arg`'s own properties (on a fresh empty `{}`/`[]` with no custom accessors).
function calleeValMutatesArg(calleeVal, ak) {
  if (!calleeVal || calleeVal.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(calleeVal);
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (isDefinitelyNonCallableVal(v)) continue;
    if (v.kind === D.V.BOUND_METHOD) {
      const owner = v.namespaceName || v.ownerType;
      if ((owner === 'Object' || owner === 'Reflect') &&
          v.methodName === 'defineProperty' && ak >= 1) {
        continue;
      }
      const roSet = owner && Object.prototype.hasOwnProperty.call(READ_ONLY_BUILTIN_METHODS, owner)
        ? READ_ONLY_BUILTIN_METHODS[owner]
        : null;
      if (roSet && roSet.has(v.methodName)) continue;
    }
    return true;
  }
  return false;
}

// Sound call-site check: returns `false` only when it can prove that parameter
// `pi` of `calleeFn` (given concrete call-site `effectiveArgs` and `closureVal`
// when available) is strictly read-only — never directly mutated, never passed
// to a mutating callee or unknown indirect call, and never stored/escaped/returned.
function canParamBeMutatedAtCall(ctx, state, calleeFn, closureVal, pi, effectiveArgs, _visited) {
  if (pi < 0 || !calleeFn || !calleeFn.cfg || !calleeFn.cfg.blocks ||
      !Array.isArray(calleeFn.params) || pi >= calleeFn.params.length) {
    return true;
  }
  if (typeof calleeFn.restParamIndex === 'number' && calleeFn.restParamIndex >= 0 &&
      pi >= calleeFn.restParamIndex) {
    return true;
  }
  const visitKey = calleeFn.id + ':' + pi + (effectiveArgs ? ':site' : ':gen');
  const visited = _visited || new Map();
  const prevClosures = visited.get(visitKey);
  if (prevClosures && prevClosures.includes(closureVal || null)) return false;
  const nextVisited = new Map(visited);
  nextVisited.set(visitKey, prevClosures ? prevClosures.concat([closureVal || null]) : [closureVal || null]);

  const eff = effectSummaryOf(ctx, calleeFn);
  const funcRegToId = new Map((eff && eff.staticFuncRegs) ? eff.staticFuncRegs : []);
  const deadCalleeRegs = new Set();
  const knownCalleeVals = new Map();
  const knownClosures = new Map();

  const registerKnownVal = (reg, v) => {
    if (!reg || !v || v.kind === D.V.BOTTOM) return;
    if (isDefinitelyNonCallableVal(v)) {
      deadCalleeRegs.add(reg);
    } else if (v.kind === D.V.CLOSURE && v.functionId) {
      funcRegToId.set(reg, v.functionId);
      knownClosures.set(reg, v);
    } else {
      knownCalleeVals.set(reg, v);
    }
  };

  if (closureVal && closureVal.kind === D.V.CLOSURE && Array.isArray(closureVal.captures)) {
    const activeFnIds = new Set();
    if (state && Array.isArray(state.callStack)) {
      for (let si = 0; si < state.callStack.length; si++) {
        const fr = state.callStack[si];
        if (fr && fr.funcId) activeFnIds.add(fr.funcId);
      }
    }
    if (ctx && ctx._currentFnId) activeFnIds.add(ctx._currentFnId);
    for (let ci = 0; ci < closureVal.captures.length; ci++) {
      const cap = closureVal.captures[ci];
      if (!cap || cap.boxed || !cap.innerReg) continue;
      let declFnId = null;
      if (typeof cap.slotKey === 'string') {
        const idx = cap.slotKey.indexOf(':');
        if (idx > 0) declFnId = cap.slotKey.slice(0, idx);
      }
      if (declFnId && activeFnIds.has(declFnId)) continue;
      let cv = null;
      if (state && state.heap && cap.slotKey && (cap.envCellId || (cap.envCellIds && cap.envCellIds.size > 0))) {
        if (cap.envCellId) {
          const ec = D.overlayGet(state.heap, cap.envCellId);
          if (ec && ec.fields && ec.fields[cap.slotKey] && ec.fields[cap.slotKey].kind !== D.V.BOTTOM) {
            cv = ec.fields[cap.slotKey];
          }
        } else {
          for (const eid of cap.envCellIds) {
            const ec = D.overlayGet(state.heap, eid);
            const ev = ec && ec.fields && ec.fields[cap.slotKey];
            if (ev && ev.kind !== D.V.BOTTOM) {
              cv = cv ? D.join(cv, ev, ctx && ctx.typeDB) : ev;
            }
          }
        }
      }
      if (!cv && cap.value && cap.value.kind !== D.V.BOTTOM) {
        const declFn = (declFnId && ctx && ctx.module) ? getFunctionById(ctx.module, declFnId) : null;
        const isMutatedOrHoisted = (cap.finalOuterReg != null && cap.finalOuterReg !== cap.outerReg) ||
          !!(declFn && declFn._mutatedOrHoistedSlots && cap.slotKey && declFn._mutatedOrHoistedSlots.has(cap.slotKey));
        if (!isMutatedOrHoisted) cv = cap.value;
      }
      if (cv) registerKnownVal(cap.innerReg, cv);
    }
  }
  if (Array.isArray(effectiveArgs)) {
    for (let qi = 0; qi < calleeFn.params.length; qi++) {
      if (typeof calleeFn.restParamIndex === 'number' && calleeFn.restParamIndex >= 0 &&
          qi >= calleeFn.restParamIndex) break;
      const pReg = calleeFn.params[qi];
      if (!pReg) continue;
      const av = qi < effectiveArgs.length
        ? effectiveArgs[qi]
        : D.concrete(undefined, undefined, null);
      registerKnownVal(pReg, av);
    }
  }

  const aliasRegs = new Set([calleeFn.params[pi]]);
  let propChanged = true;
  while (propChanged) {
    propChanged = false;
    for (const [, blk] of calleeFn.cfg.blocks) {
      const instrs = blk.instructions || [];
      for (let i = 0; i < instrs.length; i++) {
        const ins = instrs[i];
        if (ins.op === OP.PHI && ins.dest != null && Array.isArray(ins.incoming)) {
          let anyAlias = false;
          let allDead = ins.incoming.length > 0;
          for (let j = 0; j < ins.incoming.length; j++) {
            const iv = ins.incoming[j] && ins.incoming[j].value;
            if (iv && aliasRegs.has(iv)) anyAlias = true;
            if (!iv || !deadCalleeRegs.has(iv)) allDead = false;
          }
          if (anyAlias && !aliasRegs.has(ins.dest)) { aliasRegs.add(ins.dest); propChanged = true; }
          if (allDead && !deadCalleeRegs.has(ins.dest)) { deadCalleeRegs.add(ins.dest); propChanged = true; }
        } else if (ins.op === OP.CAST && ins.dest != null && ins.source != null &&
            ins.castKind !== 'forInKeys' && ins.castKind !== 'bool' &&
            ins.castKind !== 'string' && ins.castKind !== 'number') {
          if (aliasRegs.has(ins.source) && !aliasRegs.has(ins.dest)) {
            aliasRegs.add(ins.dest);
            propChanged = true;
          }
        }
      }
    }
  }

  const allocUsesAlias = (ins) => {
    if (ins.restSource && aliasRegs.has(ins.restSource)) return true;
    if (ins.entries) {
      for (let i = 0; i < ins.entries.length; i++) {
        const e = ins.entries[i];
        if (e && (aliasRegs.has(e.valReg) || aliasRegs.has(e.keyReg) || aliasRegs.has(e.reg))) return true;
      }
    }
    if (ins.fields instanceof Map) {
      for (const [, v] of ins.fields) if (aliasRegs.has(v)) return true;
    } else if (Array.isArray(ins.fields)) {
      for (let i = 0; i < ins.fields.length; i++) {
        if (Array.isArray(ins.fields[i]) && aliasRegs.has(ins.fields[i][1])) return true;
      }
    }
    if (ins.elements) {
      for (let i = 0; i < ins.elements.length; i++) if (aliasRegs.has(ins.elements[i])) return true;
    }
    if (ins.properties) {
      for (const k in ins.properties) if (aliasRegs.has(ins.properties[k])) return true;
    }
    if (ins.spreads) {
      for (let i = 0; i < ins.spreads.length; i++) {
        const sp = ins.spreads[i];
        if (typeof sp === 'string' && aliasRegs.has(sp)) return true;
        if (sp && sp.reg && aliasRegs.has(sp.reg)) return true;
      }
    }
    if (ins.computed) {
      for (let i = 0; i < ins.computed.length; i++) {
        if (aliasRegs.has(ins.computed[i].keyReg) || aliasRegs.has(ins.computed[i].valReg)) return true;
      }
    }
    if (ins.getters) {
      for (let i = 0; i < ins.getters.length; i++) {
        if (Array.isArray(ins.getters[i]) && aliasRegs.has(ins.getters[i][1])) return true;
      }
    }
    if (ins.setters) {
      for (let i = 0; i < ins.setters.length; i++) {
        if (Array.isArray(ins.setters[i]) && aliasRegs.has(ins.setters[i][1])) return true;
      }
    }
    if (ins.meta) {
      for (let i = 0; i < ins.meta.length; i++) {
        if (Array.isArray(ins.meta[i]) && aliasRegs.has(ins.meta[i][1])) return true;
      }
    }
    return false;
  };

  for (const [, blk] of calleeFn.cfg.blocks) {
    const instrs = blk.instructions || [];
    for (let i = 0; i < instrs.length; i++) {
      const ins = instrs[i];
      switch (ins.op) {
        case OP.GET_ARGS:
          return true;
        case OP.CONST:
        case OP.GET_GLOBAL:
        case OP.GET_THIS:
        case OP.PHI:
        case OP.GET_PROP:
        case OP.GET_INDEX:
        case OP.UN_OP:
        case OP.BIN_OP:
          break;
        case OP.CAST:
          if (aliasRegs.has(ins.source) &&
              (ins.castKind === 'await' || ins.castKind === 'forOfItems' ||
               ins.castKind === 'iterItems' || ins.castKind === 'withScope' ||
               ins.castKind === 'closeIterator')) {
            return true;
          }
          if (ins.catchFallbackReg && aliasRegs.has(ins.catchFallbackReg)) return true;
          break;
        case OP.OPAQUE:
          if ((ins.catchFallbackReg && aliasRegs.has(ins.catchFallbackReg)) ||
              (ins.savedThrowReg && aliasRegs.has(ins.savedThrowReg)) ||
              (ins.savedDefReg && aliasRegs.has(ins.savedDefReg))) {
            return true;
          }
          break;
        case OP.SET_PROP:
        case OP.SET_INDEX:
          if (aliasRegs.has(ins.object) || aliasRegs.has(ins.value)) return true;
          break;
        case OP.DELETE_PROP:
        case OP.DELETE_INDEX:
          if (aliasRegs.has(ins.object)) return true;
          break;
        case OP.SET_GLOBAL:
        case OP.YIELD:
          if (aliasRegs.has(ins.value)) return true;
          break;
        case OP.FUNC:
          if (Array.isArray(ins.captures)) {
            for (let ci = 0; ci < ins.captures.length; ci++) {
              const c = ins.captures[ci];
              if (c && (aliasRegs.has(c.outerReg) || aliasRegs.has(c.finalOuterReg))) return true;
            }
          }
          break;
        case OP.ALLOC:
          if (allocUsesAlias(ins)) return true;
          break;
        case OP.NEW:
          if (aliasRegs.has(ins.ctor) ||
              (Array.isArray(ins.args) && ins.args.some(a => aliasRegs.has(a)))) {
            return true;
          }
          break;
        case OP.CALL: {
          const usedAsArg = Array.isArray(ins.args) && ins.args.some(a => aliasRegs.has(a));
          const usedHere = aliasRegs.has(ins.callee) || aliasRegs.has(ins.thisArg) || usedAsArg;
          if (!usedHere) break;
          if (deadCalleeRegs.has(ins.callee)) break;
          if ((ins.spreadIndices && ins.spreadIndices.length > 0) ||
              aliasRegs.has(ins.callee) || aliasRegs.has(ins.thisArg)) {
            return true;
          }
          const targetId = ins.thisArg == null ? funcRegToId.get(ins.callee) : null;
          if (targetId && ctx && ctx.module) {
            const targetFn = getFunctionById(ctx.module, targetId);
            if (!targetFn) return true;
            const targetClosure = knownClosures.get(ins.callee) || null;
            for (let ak = 0; ak < ins.args.length; ak++) {
              if (!aliasRegs.has(ins.args[ak])) continue;
              if (canParamBeMutatedAtCall(ctx, state, targetFn, targetClosure, ak, null, nextVisited)) return true;
            }
            break;
          }
          const knownVal = ins.thisArg == null ? knownCalleeVals.get(ins.callee) : null;
          if (knownVal) {
            for (let ak = 0; ak < ins.args.length; ak++) {
              if (!aliasRegs.has(ins.args[ak])) continue;
              if (calleeValMutatesArg(knownVal, ak)) return true;
            }
            break;
          }
          return true;
        }
        default:
          return true;
      }
    }
    const term = blk.terminator;
    if (term && (term.op === OP.RETURN || term.op === OP.THROW) &&
        term.value != null && aliasRegs.has(term.value)) {
      return true;
    }
  }
  return false;
}

function stripUntypedNullArrayFacets(v) {
  if (!v || v.kind !== D.V.OPAQUE || v.typeName || (!v.notNull && !v.notArray && !v.objectOrNull)) return v;
  const copy = Object.assign({}, v);
  delete copy.notNull;
  delete copy.notArray;
  delete copy.objectOrNull;
  return copy;
}

function isSingleAtomNarrowingOf(evAtom, origAtom, db) {
  if (!evAtom || evAtom.kind === D.V.BOTTOM) return true;
  if (!origAtom || origAtom.kind === D.V.BOTTOM) return false;
  if (D.leq(evAtom, origAtom, db, null, true)) return true;
  if (origAtom.kind === D.V.TOP || (origAtom.kind === D.V.OPAQUE && !origAtom.typeName)) {
    if (origAtom.notNull && evAtom.kind === D.V.CONCRETE && evAtom.value === null) return false;
    if (origAtom.objectOrNull && evAtom.kind === D.V.CONCRETE && evAtom.value !== null) return false;
    if (origAtom.labels && origAtom.labels.size > 0) {
      if (!evAtom.labels) return false;
      for (const l of origAtom.labels) {
        if (!evAtom.labels.has(l)) return false;
      }
    }
    return true;
  }
  return false;
}

function isValidParamNarrowing(evParam, origArg, heap, db) {
  if (!evParam || evParam.kind === D.V.BOTTOM || !origArg || evParam === origArg) return false;
  if (evParam.kind === D.V.OBJECT && evParam.objId && heap) {
    const c = D.overlayGetRaw(heap, evParam.objId);
    if (c && c.kind === 'ClosureCell') return false;
  }
  if (origArg.kind === D.V.OPAQUE && !origArg.typeName &&
      evParam.kind === D.V.OPAQUE && !evParam.typeName &&
      paramSplitFp(evParam) === paramSplitFp(origArg)) {
    return false;
  }
  // Ignore provenance-only `assumptionIds` when checking whether `evParam`
  // narrows `origArg`: summary cache keys strip `assumptionIds`, and callees
  // may also raise new assumptions during refinement. Replay unions `origArg`'s
  // own `assumptionIds` back onto the narrowed value so provenance is preserved.
  if (D.leq(evParam, origArg, db, null, true)) return true;
  // `typeNamesLeq` treats untyped Opaque (`typeName == null`) as NOT subsuming
  // typed Opaque (so `join` preserves nominal types). For return-driven
  // parameter narrowing (`typeof t === "object"`, `Array.isArray(t)`, etc.),
  // refining an untyped Opaque, Top, or Disjunct containing an untyped Opaque
  // to a narrower value is sound provided every narrowed variant refines some
  // original variant and respects taint labels and non-null proofs.
  const evVars = D.disjunctVariants(evParam);
  const origVars = D.disjunctVariants(origArg);
  if (evVars.length === 0 || origVars.length === 0) return false;
  for (let ei = 0; ei < evVars.length; ei++) {
    const ev = evVars[ei];
    let matched = false;
    for (let oi = 0; oi < origVars.length; oi++) {
      if (isSingleAtomNarrowingOf(ev, origVars[oi], db)) { matched = true; break; }
    }
    if (!matched) return false;
  }
  return true;
}

function paramSplitFp(v) {
  if (!v) return '';
  let fp = D.valueFingerprint(stripUntypedNullArrayFacets(v), true);
  if (v.refinedProps) {
    const ks = Object.keys(v.refinedProps).sort();
    if (ks.length > 0) {
      let rp = ':RP{';
      for (let i = 0; i < ks.length; i++) {
        rp += (i ? ',' : '') + ks[i] + '=' + D.valueFingerprint(v.refinedProps[ks[i]], true);
      }
      fp += rp + '}';
    }
  }
  return fp;
}

function paramCallabilityTag(v, db) {
  return D.valueCallabilityTag(v, db);
}

function valHasKeyOwnerTokens(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if ((v.ownKeyOf && v.ownKeyOf.size > 0) || (v.forInOf && v.forInOf.size > 0) ||
      (v.inBoundsOf && v.inBoundsOf.size > 0)) return true;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      const u = v.variants[i];
      if (u && ((u.ownKeyOf && u.ownKeyOf.size > 0) || (u.forInOf && u.forInOf.size > 0) ||
                (u.inBoundsOf && u.inBoundsOf.size > 0))) return true;
    }
  }
  return false;
}

function remapOwnerSet(set, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!set || set.size === 0) return set;
  let changed = false;
  let out = null;
  const addTok = (t) => {
    if (!t) return;
    if (!out) out = new Set();
    out.add(t);
  };
  for (const rawTok of set) {
    let tok = rawTok;
    let seSuffix = '';
    if (shrinkEpochOpt && typeof rawTok === 'string') {
      const seIdx = rawTok.indexOf('@se:');
      if (seIdx !== -1) {
        const tag = rawTok.slice(seIdx + 4);
        tok = rawTok.slice(0, seIdx);
        if (shrinkEpochOpt.toTag != null) {
          if (Number(tag) !== shrinkEpochOpt.fromEpoch) {
            changed = true;
            continue;
          }
          seSuffix = '@se:' + shrinkEpochOpt.toTag;
          changed = true;
          if (hitOut) hitOut.mapped = true;
        } else if (shrinkEpochOpt.fromTag != null) {
          if (tag !== shrinkEpochOpt.fromTag) {
            changed = true;
            continue;
          }
          seSuffix = '@se:' + shrinkEpochOpt.toEpoch;
          changed = true;
          if (hitOut) hitOut.mapped = true;
        } else if (shrinkEpochOpt.keepEpoch != null) {
          if (Number(tag) !== shrinkEpochOpt.keepEpoch) {
            changed = true;
            continue;
          }
          seSuffix = rawTok.slice(seIdx);
        }
      }
    }
    if (tokenMap && tokenMap.has(tok)) {
      changed = true;
      const rep = tokenMap.get(tok);
      if (Array.isArray(rep)) {
        for (let i = 0; i < rep.length; i++) addTok(rep[i] ? rep[i] + seSuffix : '');
        if (rep.length > 0 && hitOut) hitOut.mapped = true;
      } else if (typeof rep === 'string' && rep.length > 0) {
        addTok(rep + seSuffix);
        if (hitOut) hitOut.mapped = true;
      }
    } else if (stripPrefix && tok.startsWith(stripPrefix)) {
      changed = true;
    } else {
      addTok(tok + seSuffix);
    }
  }
  if (!changed) return set;
  return (out && out.size > 0) ? D.freezeSet(out) : null;
}

function remapSingleValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  const hasOwnS = !!(v.ownKeyOf && v.ownKeyOf.size > 0);
  const hasForInS = !!(v.forInOf && v.forInOf.size > 0);
  const hasInBS = !!(v.inBoundsOf && v.inBoundsOf.size > 0);
  if (!hasOwnS && !hasForInS && !hasInBS) return v;
  const nOwn = hasOwnS ? remapOwnerSet(v.ownKeyOf, tokenMap, stripPrefix, hitOut, null) : v.ownKeyOf;
  const nForIn = hasForInS ? remapOwnerSet(v.forInOf, tokenMap, stripPrefix, hitOut, null) : v.forInOf;
  const ibStrip = stripPrefix ? ('s' + stripPrefix) : null;
  const nInB = hasInBS ? remapOwnerSet(v.inBoundsOf, tokenMap, ibStrip, hitOut, shrinkEpochOpt) : v.inBoundsOf;
  if (nOwn === v.ownKeyOf && nForIn === v.forInOf && nInB === v.inBoundsOf) return v;
  const copy = Object.assign({}, v);
  if (nOwn) copy.ownKeyOf = nOwn;
  else delete copy.ownKeyOf;
  if (nForIn) copy.forInOf = nForIn;
  else delete copy.forInOf;
  if (nInB) copy.inBoundsOf = nInB;
  else delete copy.inBoundsOf;
  return Object.freeze(copy);
}

function remapValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const nv = remapSingleValKeyOwners(v.variants[i], tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== v.variants[i]) {
        if (!changed) {
          changed = true;
          next = v.variants.slice();
        }
        next[i] = nv;
      }
    }
    return changed ? D.disjunct(next, v.loc) : v;
  }
  return remapSingleValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
}

function remapCellKeyOwners(cell, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!cell) return cell;
  let newFields = null;
  if (cell.fields) {
    for (const k in cell.fields) {
      const fv = cell.fields[k];
      const nv = remapValKeyOwners(fv, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== fv) {
        if (!newFields) newFields = Object.assign(Object.create(null), cell.fields);
        newFields[k] = nv;
      }
    }
  }
  let newMeta = null;
  if (cell.meta) {
    for (const mk of ['any', 'computedWrite']) {
      if (!Object.prototype.hasOwnProperty.call(cell.meta, mk)) continue;
      const mv = cell.meta[mk];
      const nv = remapValKeyOwners(mv, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== mv) {
        if (!newMeta) newMeta = Object.assign(Object.create(null), cell.meta);
        newMeta[mk] = nv;
      }
    }
  }
  if (!newFields && !newMeta) return cell;
  const copy = Object.assign({}, cell);
  if (newFields) copy.fields = Object.freeze(newFields);
  if (newMeta) copy.meta = Object.freeze(newMeta);
  return Object.freeze(copy);
}

function remapFieldDeltaKeyOwners(delta, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!delta || !Array.isArray(delta.entries) || delta.entries.length === 0) return delta;
  let newEntries = null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    if (!e || !e.hasVal) continue;
    const nv = remapValKeyOwners(e.val, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
    if (nv !== e.val) {
      if (!newEntries) newEntries = delta.entries.slice();
      newEntries[i] = Object.freeze(Object.assign({}, e, { val: nv }));
    }
  }
  if (!newEntries) return delta;
  return Object.freeze(Object.assign({}, delta, { entries: newEntries }));
}

function remapHeapDeltaKeyOwners(heap, deltaKeys, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!heap || !deltaKeys) return heap;
  let updates = null;
  for (const k of deltaKeys) {
    const c = D.overlayGetRaw(heap, k);
    if (!c) continue;
    const nc = remapCellKeyOwners(c, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
    if (nc !== c) {
      if (!updates) updates = new Map();
      updates.set(k, nc);
    }
  }
  return updates ? D.overlayMergeMap(heap, updates) : heap;
}

const VALID_NON_NAN_PRIM_EXCLUSIONS = new Set([
  'Number', 'number', 'String', 'string', 'Boolean', 'boolean',
  'Symbol', 'symbol', 'BigInt', 'bigint', 'undefined', 'null',
]);

function isNonPrimNonNaNOpaqueForValId(u) {
  if (!u || u.kind !== D.V.OPAQUE) return false;
  if (!u.typeName) {
    // Untyped opaque values (e.g. JSON.parse property reads prior to an
    // in-callee `typeof`/truthiness guard) may narrow to an object/function
    // inside the callee; `definiteNonNaNValId` enforces non-NaN at `===`/`==`.
    if (u.typeNames && u.typeNames.size > 0) {
      for (const tn of u.typeNames) {
        if (tn && !VALID_NON_NAN_PRIM_EXCLUSIONS.has(tn)) return true;
      }
      return false;
    }
    return true;
  }
  if (VALID_NON_NAN_PRIM_EXCLUSIONS.has(u.typeName)) return false;
  if (u.typeNames) {
    for (const tn of u.typeNames) {
      if (!tn || VALID_NON_NAN_PRIM_EXCLUSIONS.has(tn)) return false;
    }
  }
  return true;
}

function isNonNaNVariantForValId(u) {
  if (!u) return false;
  if (u.kind === D.V.OBJECT) return true;
  return isNonPrimNonNaNOpaqueForValId(u);
}

function shouldMintParamValId(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(v);
  if (vs.length === 0 || vs.length > 6) return false;
  let hasUntaggedTargetOpaque = false;
  for (let i = 0; i < vs.length; i++) {
    const u = vs[i];
    if (!u || u.kind === D.V.BOTTOM) continue;
    if (isNonPrimNonNaNOpaqueForValId(u) && !(typeof u.valId === 'string' && u.valId)) {
      hasUntaggedTargetOpaque = true;
      break;
    }
  }
  return hasUntaggedTargetOpaque;
}

function attachParamValId(v, vid) {
  if (!v || !vid || v.kind === D.V.BOTTOM) return v;
  const tagOne = (u) => {
    if (!u || !isNonNaNVariantForValId(u)) return u;
    if (typeof u.valId === 'string' && u.valId) return u;
    return Object.freeze(Object.assign({}, u, { valId: vid }));
  };
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const nv = tagOne(v.variants[i]);
      if (nv !== v.variants[i]) {
        if (!changed) { changed = true; next = v.variants.slice(); }
        next[i] = nv;
      }
    }
    return changed ? D.disjunct(next, v.provenance) : v;
  }
  return tagOne(v);
}

const _valValIdsCache = new WeakMap();
const _cellValIdsCache = new WeakMap();

function getValValIds(root) {
  if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return null;
  if (root.kind === D.V.OPAQUE || root.kind === D.V.OBJECT) {
    return (typeof root.valId === 'string' && root.valId) ? [root.valId] : null;
  }
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return null;
  const cached = _valValIdsCache.get(root);
  if (cached !== undefined) return cached;
  let ids = null;
  let idSet = null;
  const addId = (id) => {
    if (!ids) { ids = [id]; return; }
    if (ids.length === 1) {
      if (ids[0] === id) return;
      ids.push(id);
      return;
    }
    if (!idSet) idSet = new Set(ids);
    if (!idSet.has(id)) { idSet.add(id); ids.push(id); }
  };
  if (root.kind === D.V.DISJUNCT && Array.isArray(root.variants)) {
    for (let i = 0; i < root.variants.length; i++) {
      const sub = getValValIds(root.variants[i]);
      if (sub) {
        for (let j = 0; j < sub.length; j++) addId(sub[j]);
      }
    }
  } else if (root.kind === D.V.CLOSURE && Array.isArray(root.captures)) {
    for (let i = 0; i < root.captures.length; i++) {
      const c = root.captures[i];
      if (!c || !c.value) continue;
      const sub = getValValIds(c.value);
      if (sub) {
        for (let j = 0; j < sub.length; j++) addId(sub[j]);
      }
    }
  }
  _valValIdsCache.set(root, ids);
  return ids;
}

function getCellValIds(cell) {
  if (!cell || typeof cell !== 'object') return null;
  const cached = _cellValIdsCache.get(cell);
  if (cached !== undefined) return cached;
  let ids = null;
  let idSet = null;
  const addFromVal = (v) => {
    const sub = getValValIds(v);
    if (!sub) return;
    for (let j = 0; j < sub.length; j++) {
      const id = sub[j];
      if (!ids) { ids = [id]; continue; }
      if (ids.length === 1) {
        if (ids[0] !== id) ids.push(id);
        continue;
      }
      if (!idSet) idSet = new Set(ids);
      if (!idSet.has(id)) { idSet.add(id); ids.push(id); }
    }
  };
  if (cell.fields) {
    for (const k in cell.fields) addFromVal(cell.fields[k]);
  }
  if (cell.meta) {
    if (Object.prototype.hasOwnProperty.call(cell.meta, 'any')) addFromVal(cell.meta.any);
    if (Object.prototype.hasOwnProperty.call(cell.meta, 'computedWrite')) addFromVal(cell.meta.computedWrite);
  }
  if (cell.symbols) {
    for (const sk in cell.symbols) addFromVal(cell.symbols[sk]);
  }
  _cellValIdsCache.set(cell, ids);
  return ids;
}

function valIdsNeedRemap(ids, vidMap, stripPrefix) {
  if (!ids) return false;
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    if (stripPrefix && id.startsWith(stripPrefix)) return true;
    if (vidMap && vidMap.has(id) && vidMap.get(id) !== id) return true;
  }
  return false;
}

function collectValIdsFromVal(root, vidToCanon, canonToVid) {
  const ids = getValValIds(root);
  if (!ids) return false;
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    if (!vidToCanon.has(id)) {
      const canon = '$v' + canonToVid.length;
      vidToCanon.set(id, canon);
      canonToVid.push(id);
    }
  }
  return true;
}

function collectValIdsFromCell(cell, vidToCanon, canonToVid) {
  const ids = getCellValIds(cell);
  if (!ids) return false;
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    if (!vidToCanon.has(id)) {
      const canon = '$v' + canonToVid.length;
      vidToCanon.set(id, canon);
      canonToVid.push(id);
    }
  }
  return true;
}

function remapSingleValId(u, vidMap, stripPrefix) {
  if (!u || typeof u !== 'object') return u;
  if ((u.kind === D.V.OPAQUE || u.kind === D.V.OBJECT) && typeof u.valId === 'string' && u.valId) {
    let nextId = u.valId;
    if (stripPrefix && nextId.startsWith(stripPrefix)) {
      nextId = null;
    } else if (vidMap && vidMap.has(nextId)) {
      nextId = vidMap.get(nextId);
    }
    if (nextId === u.valId) return u;
    const copy = Object.assign({}, u);
    if (nextId) copy.valId = nextId;
    else delete copy.valId;
    return Object.freeze(copy);
  }
  if (u.kind === D.V.CLOSURE && Array.isArray(u.captures) && u.captures.length > 0) {
    if (!valIdsNeedRemap(getValValIds(u), vidMap, stripPrefix)) return u;
    let nextCaps = null;
    for (let i = 0; i < u.captures.length; i++) {
      const c = u.captures[i];
      if (!c || !c.value) continue;
      const nv = remapValIdInVal(c.value, vidMap, stripPrefix);
      if (nv !== c.value) {
        if (!nextCaps) nextCaps = u.captures.slice();
        nextCaps[i] = Object.freeze(Object.assign({}, c, { value: nv }));
      }
    }
    if (!nextCaps) return u;
    return Object.freeze(Object.assign({}, u, { captures: Object.freeze(nextCaps) }));
  }
  return u;
}

function remapValIdInVal(v, vidMap, stripPrefix) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  if (!valIdsNeedRemap(getValValIds(v), vidMap, stripPrefix)) return v;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const nv = remapSingleValId(v.variants[i], vidMap, stripPrefix);
      if (nv !== v.variants[i]) {
        if (!changed) { changed = true; next = v.variants.slice(); }
        next[i] = nv;
      }
    }
    return changed ? D.disjunct(next, v.provenance) : v;
  }
  return remapSingleValId(v, vidMap, stripPrefix);
}

function remapValIdInCell(cell, vidMap, stripPrefix) {
  if (!cell) return cell;
  if (!valIdsNeedRemap(getCellValIds(cell), vidMap, stripPrefix)) return cell;
  let newFields = null;
  if (cell.fields) {
    for (const k in cell.fields) {
      const fv = cell.fields[k];
      const nv = remapValIdInVal(fv, vidMap, stripPrefix);
      if (nv !== fv) {
        if (!newFields) newFields = Object.assign(Object.create(null), cell.fields);
        newFields[k] = nv;
      }
    }
  }
  let newMeta = null;
  if (cell.meta) {
    if (Object.prototype.hasOwnProperty.call(cell.meta, 'any')) {
      const mv = cell.meta.any;
      const nv = remapValIdInVal(mv, vidMap, stripPrefix);
      if (nv !== mv) {
        if (!newMeta) newMeta = Object.assign(Object.create(null), cell.meta);
        newMeta.any = nv;
      }
    }
    if (Object.prototype.hasOwnProperty.call(cell.meta, 'computedWrite')) {
      const mv = cell.meta.computedWrite;
      const nv = remapValIdInVal(mv, vidMap, stripPrefix);
      if (nv !== mv) {
        if (!newMeta) newMeta = Object.assign(Object.create(null), cell.meta);
        newMeta.computedWrite = nv;
      }
    }
  }
  let newSymbols = null;
  if (cell.symbols) {
    for (const sk in cell.symbols) {
      const sv = cell.symbols[sk];
      const nv = remapValIdInVal(sv, vidMap, stripPrefix);
      if (nv !== sv) {
        if (!newSymbols) newSymbols = Object.assign(Object.create(null), cell.symbols);
        newSymbols[sk] = nv;
      }
    }
  }
  if (!newFields && !newMeta && !newSymbols) return cell;
  const copy = Object.assign({}, cell);
  if (newFields) copy.fields = Object.freeze(newFields);
  if (newMeta) copy.meta = Object.freeze(newMeta);
  if (newSymbols) copy.symbols = Object.freeze(newSymbols);
  return Object.freeze(copy);
}

function remapValIdInFieldDelta(delta, vidMap, stripPrefix) {
  if (!delta || !Array.isArray(delta.entries)) return delta;
  let nextEntries = null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    if (!e || !e.hasVal) continue;
    const nv = remapValIdInVal(e.val, vidMap, stripPrefix);
    if (nv !== e.val) {
      if (!nextEntries) nextEntries = delta.entries.slice();
      nextEntries[i] = Object.freeze(Object.assign({}, e, { val: nv }));
    }
  }
  if (!nextEntries) return delta;
  return Object.freeze(Object.assign({}, delta, { entries: Object.freeze(nextEntries) }));
}

function remapValIdInHeapKeys(heap, keysIter, vidMap, stripPrefix) {
  if (!heap || !keysIter) return heap;
  let updates = null;
  for (const k of keysIter) {
    const c = D.overlayGetRaw(heap, k);
    if (!c) continue;
    const nc = remapValIdInCell(c, vidMap, stripPrefix);
    if (nc !== c) {
      if (!updates) updates = new Map();
      updates.set(k, nc);
    }
  }
  return updates ? D.overlayMergeMap(heap, updates) : heap;
}

function createInterproc(deps) {
  const {
    hasOwn, dbType, dbEvent, mergeLabelSets, unwrapPromiseVariant, unwrapPromiseValue,
    collectReachableHeapTaint, getAnalyseFunction, iteratedElementTypeForValue,
    getCapturedSlotKeySet, currentEnvCellId, evalObjectHasKey,
    markMayThrow, markDefiniteThrow, markEscapedArgsValue,
    recordCallTaintEscapes, unresolvedCalleeReason, isDefinitelyNotCallable, resolveCallReturnViaDB,
    applyCallWrites, siteObjId, applyConstructValue, getSpreadTail, withSpreadTail, allocRestArray, writeHeapCell,
    recordSourceDelivery, sourceLabelToReason, maybeEmitSinkFlowForCall,
    resolveCallDescriptor, isDomMutationType,
    isArrayCell, allocArrayFromValues, applyBuiltinMethodCall,
    resolveProxyChain, propLookupForVariant, writeHeapMeta,
    valueStaysInJsonClosure, protoCellStaysInJsonClosure, cellHasCustomProtoForMeta,
    resolveOwnKeyRefToken, resolveSummaryArrRegToken, canonicalSregRoot, isObjIdDeadGarbage,
    implicitCallInstr, applyOpaqueCallArgEffects,
  } = deps;

  // --- SetProp / SetIndex / SetGlobal -------------------------------------

  function channelKeyForTarget(state, targetVal) {
    if (!state || !state.heap || !targetVal || targetVal.kind !== D.V.OBJECT || !targetVal.objId) {
      return null;
    }
    const cell = D.overlayGet(state.heap, targetVal.objId);
    if (!cell) return null;
    if (cell.kind === 'MessagePort') {
      return { key: 'port:' + targetVal.objId, isBroadcast: false, ownerObjId: targetVal.objId };
    }
    if (cell.kind === 'BroadcastChannel') {
      const cn = D.cellMeta(cell, 'channelName');
      if (cn && cn.kind === D.V.CONCRETE && typeof cn.value === 'string') {
        return { key: 'bc:' + cn.value, isBroadcast: true, ownerObjId: targetVal.objId };
      }
    }
    return null;
  }

  // --- Callable resolution ---------------------------------------------------
  //
  // Every place the platform accepts "a function to call later"
  // (event listeners, `on*` handlers, timers, observers, promise
  // reactions, callbacks handed to unanalysed code) goes through
  // `resolveCallableTargets`, so they all agree on what counts as
  // callable:
  //
  //   * a closure;
  //   * a `.bind()` result — unwrapped to its target with the bound
  //     `this` and the bound leading arguments;
  //   * an EventListener object (`{ handleEvent(e) {…} }`) where the
  //     API takes one — the method, with the object as `this`;
  //   * a promise resolver / rejecter (`setTimeout(resolve, 10)`);
  //   * a Disjunct of the above — each variant.
  //
  // Each target is `{ closure | native, thisValue, boundArgs, hasBoundThis }`.
  // `unknown` is true when some variant may be a function the engine
  // cannot see into (an untyped Opaque, a value from unanalysed
  // code): the caller reports that the callback body is unanalysed.
  function resolveCallableTargets(ctx, state, value, loc, opts) {
    const targets = [];
    let unknown = false;
    const acceptListenerObject = !!(opts && opts.listenerObject);
    const seenObjs = new Set();
    const work = [{ v: value, thisValue: null, boundArgs: [], hasBoundThis: false }];
    while (work.length > 0) {
      const item = work.pop();
      let v = item.v;
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = v.variants.length - 1; i >= 0; i--) {
          work.push({ v: v.variants[i], thisValue: item.thisValue, boundArgs: item.boundArgs, hasBoundThis: item.hasBoundThis });
        }
        continue;
      }
      let thisValue = item.thisValue;
      let boundArgs = item.boundArgs;
      let hasBoundThis = item.hasBoundThis;
      if (v.boundCall) {
        const b = unwrapBoundCall(v, null, []);
        // A bound function ignores the `this` it is called with.
        thisValue = b.thisValue;
        hasBoundThis = true;
        boundArgs = (b.args || []).concat(boundArgs);
        v = b.callee;
        if (!v) continue;
        if (v.kind === D.V.DISJUNCT) {
          work.push({ v, thisValue, boundArgs, hasBoundThis });
          continue;
        }
      }
      if (v.kind === D.V.CLOSURE && v.functionId) {
        targets.push({ closure: v, native: null, thisValue, boundArgs, hasBoundThis });
        continue;
      }
      if (v._promiseResolveToken || v._promiseRejectToken) {
        targets.push({ closure: null, native: v, thisValue, boundArgs, hasBoundThis });
        continue;
      }
      if (v.kind === D.V.BOUND_METHOD) continue;          // native method: nothing to walk
      if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
          v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST) {
        continue;                                          // not a function
      }
      if (v.kind === D.V.OBJECT && v.objId) {
        const cell = D.overlayGet(state.heap, v.objId);
        const pt = cell && cell.kind === 'Proxy' ? D.cellMeta(cell, 'proxyTarget') : null;
        if (pt) {
          if (!seenObjs.has(v.objId)) {
            seenObjs.add(v.objId);
            work.push({ v: pt, thisValue, boundArgs, hasBoundThis });
          }
          continue;
        }
        if (acceptListenerObject && !seenObjs.has(v.objId)) {
          seenObjs.add(v.objId);
          const he = propLookupForVariant(ctx, state, v, { propName: 'handleEvent' }, loc);
          if (he && he.kind !== D.V.BOTTOM && !(he.kind === D.V.CONCRETE && he.value == null)) {
            work.push({ v: he, thisValue: v, boundArgs: [], hasBoundThis: true });
          }
        }
        continue;
      }
      if (v.kind === D.V.OPAQUE) {
        // A typed platform value that is not a function type is not callable.
        const td = v.typeName ? dbType(ctx.typeDB, v.typeName) : null;
        if (td && !td.call && !td.construct) continue;
        if (td && (td.call || td.construct)) continue;    // native callable: nothing to walk
        if (v.typeName && v.typeName !== 'Function' && v.typeName !== 'Object') continue;
        unknown = true;
        continue;
      }
      if (v.kind === D.V.TOP) unknown = true;
    }
    return { targets, unknown };
  }

  async function registerChannelListener(ctx, state, chanInfo, cb, loc, instr, thisValue) {
    if (!chanInfo || !cb || cb.kind !== D.V.CLOSURE || !cb.functionId) return state;
    if (!ctx._channelListeners) ctx._channelListeners = new Map();
    let list = ctx._channelListeners.get(chanInfo.key);
    if (!list) { list = []; ctx._channelListeners.set(chanInfo.key, list); }
    if (!list.some(item => item.cb.functionId === cb.functionId && item.ownerObjId === chanInfo.ownerObjId)) {
      list.push({ cb, loc, instr: instr || null, thisValue: thisValue || null, ownerObjId: chanInfo.ownerObjId });
    }
    if (ctx._channelMessages && ctx._channelMessages.has(chanInfo.key)) {
      if (!ctx._channelFired) ctx._channelFired = new Set();
      const msgs = ctx._channelMessages.get(chanInfo.key);
      for (let mi = 0; mi < msgs.length; mi++) {
        const msg = msgs[mi];
        if (chanInfo.isBroadcast && msg.senderObjId === chanInfo.ownerObjId) continue;
        const fireKey = chanInfo.key + ':' + cb.functionId + ':' + msg.fp;
        if (ctx._channelFired.has(fireKey)) continue;
        ctx._channelFired.add(fireKey);
        const r = await invokeCalleeValue(
          ctx, state, instr || { _id: 'ch_ev' }, cb,
          thisValue || D.concrete(undefined, undefined, loc),
          [msg.evRef], loc
        );
        state = r.state;
      }
    }
    return state;
  }

  // Register `on*` event handler assignments (e.g. `window.onmessage = fn`,
  // `el.onclick = fn`, `onmessage = fn`) on the callback fixpoint queue.
  // Returns true if at least one closure handler was registered.
  async function maybeRegisterOnEventHandler(ctx, state, targetTypeName, propName, val, loc, targetVal) {
    if (typeof propName !== 'string' || propName.length <= 2 || !propName.startsWith('on')) {
      return false;
    }
    // `el.onclick = f` calls `f` with `this` = `el`. Bound functions
    // and promise resolvers are callable handlers too; an EventListener
    // object is NOT (an `on*` property ignores non-callables).
    const resolvedCb = resolveCallableTargets(ctx, state, val, loc, { listenerObject: false });
    if (resolvedCb.targets.length === 0) {
      if (resolvedCb.unknown && targetTypeName && isDomMutationType(ctx, targetTypeName)) {
        if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'ON_HANDLER', val);
        ctx.assumptions.raise(
          REASONS.OPAQUE_CALL,
          'handler assigned to `' + targetTypeName + '.' + propName +
            '` is not a function the analysis can resolve — its body is not analysed',
          loc
        );
      }
      return false;
    }
    const db = ctx.typeDB;
    const evName = propName.slice(2).toLowerCase();
    const mapped = dbEvent(db, evName);
    let firstParamType = (mapped && dbType(db, mapped)) ? mapped : null;
    if (!firstParamType && targetTypeName) {
      firstParamType = defaultEventTypeFor(db, targetTypeName, evName);
    }
    const handlerContext = {
      event: evName,
      registrationSite: loc,
      calleeName: (targetTypeName ? targetTypeName + '.' : '') + propName,
    };
    const chanInfo = evName === 'message' ? channelKeyForTarget(state, targetVal) : null;
    // The global object's handlers (`window.onmessage = f`, bare
    // `onmessage = f`) run with `this` = window, which is the default.
    const targetIsGlobal = !!(targetVal && targetVal.domCell === 'dom:global:window');
    const platformThis = (targetVal && !targetIsGlobal) ? targetVal : null;
    for (const target of resolvedCb.targets) {
      const callOpts = {
        native: target.native,
        thisValue: target.hasBoundThis ? target.thisValue : platformThis,
        boundArgs: target.boundArgs,
        eventTarget: targetVal || null,
      };
      if (chanInfo && target.closure) {
        await registerChannelListener(ctx, state, chanInfo, target.closure, loc, null, callOpts.thisValue || targetVal);
      }
      await walkCallback(ctx, state, target.closure, loc, firstParamType, handlerContext, null, null, false, callOpts);
    }
    return true;
  }


  // --- Wave 12b: trace-enrichment recorders -------------------------------
  //
  // Every observation the consumers need flows into a
  // dedicated trace field. Consumers read these arrays via the
  // query.* functions. Records are generic and consumer-
  // agnostic: a single record can serve multiple consumers.




  // walkCallbackArgs — interprocedural walk of callback
  // arguments to registration APIs (addEventListener, setTimeout,
  // setInterval, requestAnimationFrame, queueMicrotask, etc.).
  //
  // The TypeDB's method descriptor declares `callbackArgs: [N, ...]`
  // listing argument indices that receive a function value the
  // runtime will invoke later.
  async function walkCallbackArgs(ctx, state, instr, thisValue, argValues, loc, callee) {
    const db = ctx.typeDB;
    if (!db) return;
    const thisVariants = thisValue ? D.disjunctVariants(thisValue) : [null];
    for (const tv of thisVariants) {
      const resolved = resolveCallDescriptor(db, instr, callee, tv, false);
      const desc = resolved && resolved.desc;
      if (!desc || !Array.isArray(desc.callbackArgs) || desc.callbackArgs.length === 0) continue;

      // Infer the typeName of the callback's first parameter
      // when the descriptor declares `callbackEventNameArg`.
      let firstParamType = null;
      let eventName = null;
      if (typeof desc.callbackEventNameArg === 'number' && db.eventMap) {
        const evNameVal = argValues[desc.callbackEventNameArg];
        if (evNameVal && evNameVal.kind === D.V.CONCRETE &&
            typeof evNameVal.value === 'string') {
          eventName = evNameVal.value;
          const mapped = dbEvent(db, eventName);
          if (mapped && dbType(db, mapped)) {
            firstParamType = mapped;
          }
        }
      }

      const handlerContext = eventName
        ? { event: eventName, registrationSite: loc, calleeName: resolved.prop || instr.methodName || instr.calleeName || null }
        : null;

      // Promise resolution (`p.then(cb)`).
      let firstParamValue = null;
      if (desc.callbackResolvesReceiver && tv) {
        if (tv.resolutionValue) {
          firstParamValue = tv.resolutionValue;
          if (!firstParamType && firstParamValue.typeName) {
            firstParamType = firstParamValue.typeName;
          }
        }
        const inner = firstParamValue ? null : (tv.innerType || null);
        if (inner && dbType(db, inner)) {
          firstParamType = inner;
          firstParamValue = D.opaque(tv.assumptionIds || [], inner, loc,
            tv.labels);
          if (tv.formula) firstParamValue = D.withFormula(firstParamValue, tv.formula);
          if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
            firstParamValue = D.withSanitizedFor(firstParamValue, tv.sanitizedFor);
          }
          if (tv.jsonDecoded) {
            firstParamValue = Object.freeze(Object.assign({}, firstParamValue, { jsonDecoded: true }));
          }
        } else if (!firstParamValue && tv.kind !== D.V.BOTTOM) {
          firstParamValue = tv;
          if (!firstParamType && tv.typeName) firstParamType = tv.typeName;
        }
      }

      // Headers / URLSearchParams / FormData `.forEach((value, key) => ...)`:
      // supply the collection's tainted (or stored heap) value and key parameters.
      let skipEmptyLiveForEach = false;
      let webCollectionExtraArgs = null;
      if (!firstParamValue && tv &&
          (tv.typeName === 'Headers' || tv.typeName === 'URLSearchParams' || tv.typeName === 'FormData')) {
        firstParamType = 'String';
        const srcLabel = tv.typeName === 'URLSearchParams' ? 'url'
          : (tv.typeName === 'FormData' ? 'postMessage' : 'network');
        let joinedK = null;
        if (tv.kind === D.V.OBJECT && tv.objId) {
          const spCell = D.overlayGet(state.heap, tv.objId);
          let joinedV = null;
          if (spCell) {
            if (spCell.entries) {
              for (const k in spCell.entries) {
                const fv = spCell.entries[k];
                if (fv) joinedV = joinedV ? D.join(joinedV, fv) : fv;
                const kv = D.concrete(k, 'string', loc);
                joinedK = joinedK ? D.join(joinedK, kv) : kv;
              }
            }
            const anyV = D.cellMeta(spCell, 'any');
            if (anyV) joinedV = joinedV ? D.join(joinedV, anyV) : anyV;
            const anyK = D.cellMeta(spCell, 'keys');
            if (anyK) joinedK = joinedK ? D.join(joinedK, anyK) : anyK;
            if (D.cellMeta(spCell, 'tainted')) {
              const uv = D.opaque(tv.assumptionIds || [], 'String', loc,
                mergeLabelSets(tv.labels, D.freezeSet([srcLabel])));
              joinedV = joinedV ? D.join(joinedV, uv) : uv;
              joinedK = joinedK ? D.join(joinedK, uv) : uv;
            }
          }
          if (joinedV || joinedK) {
            firstParamValue = joinedV || D.opaque([], 'String', loc);
            webCollectionExtraArgs = [joinedK || D.opaque([], 'String', loc), tv];
          } else if (spCell && !D.cellMeta(spCell, 'tainted')) {
            skipEmptyLiveForEach = true;
          }
        }
        if (!firstParamValue && !skipEmptyLiveForEach) {
          const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          if (tv.typeName === 'URLSearchParams') {
            const a = ctx.assumptions.raise(
              sourceLabelToReason('url'),
              'URLSearchParams.forEach yields attacker-controlled query values',
              loc,
              { chain: chainIds.length > 0 ? chainIds : undefined }
            );
            chainIds.push(a.id);
            recordSourceDelivery(ctx, 'url', 'location-search', a.id);
          }
          firstParamValue = D.opaque(chainIds, 'String', loc,
            mergeLabelSets(tv.labels, D.freezeSet([srcLabel])));
          webCollectionExtraArgs = [firstParamValue, tv];
        }
      }
      if (skipEmptyLiveForEach) continue;

      const extraCbArgs = (typeof desc.callbackExtraArgsFrom === 'number' &&
        argValues.length > desc.callbackExtraArgsFrom)
        ? argValues.slice(desc.callbackExtraArgsFrom)
        : webCollectionExtraArgs;

      const msgChanInfo = eventName === 'message' ? channelKeyForTarget(state, tv) : null;
      for (const idx of desc.callbackArgs) {
        if (typeof idx !== 'number') continue;
        const cbValue = argValues[idx];
        if (!cbValue) continue;
        let cbParamType = firstParamType;
        let cbParamVal = firstParamValue;
        if (desc.callbackRejectArg === idx) {
          // Definitely-fulfilled Promise (e.g. `Promise.resolve(x)`) cannot reject.
          if (tv && tv.typeName === 'Promise' && tv.resolutionValue && !tv.rejectionValue && !tv._promiseBox) {
            continue;
          }
          cbParamVal = (tv && tv.rejectionValue) ? tv.rejectionValue : null;
          cbParamType = (cbParamVal && cbParamVal.typeName) ? cbParamVal.typeName : null;
        } else if (tv && tv.typeName === 'Promise' && tv.rejectionValue && !tv.resolutionValue && !tv._promiseBox &&
                   instr.methodName === 'then' && idx === 0) {
          // Definitely-rejected Promise (e.g. `Promise.reject(e)`) cannot fulfill.
          continue;
        }
        // Typed iterable callback (`NodeList.forEach(el => ...)`):
        // prefer the receiver's selector-narrowed `innerType` before
        // falling back to generic `iteratesType` (e.g. `HTMLElement`).
        if (!cbParamType && desc.args && desc.args[idx] &&
            desc.args[idx].usesReceiverIteratesType && tv) {
          const iterType = iteratedElementTypeForValue(ctx, tv);
          if (iterType) cbParamType = iterType;
        }
        // An event listener runs with `this` = the EventTarget it was
        // added to (`event.currentTarget`); `.forEach(cb, thisArg)` honors its
        // optional 2nd `thisArg` parameter; other callback APIs run with `this`
        // undefined (the global object in sloppy code).
        const isListenerApi = typeof desc.callbackEventNameArg === 'number';
        const forEachThis = (!isListenerApi && instr.methodName === 'forEach' &&
          argValues.length >= 2 && argValues[1] &&
          !(argValues[1].kind === D.V.CONCRETE && argValues[1].value === undefined))
          ? argValues[1] : null;
        const platformThis = isListenerApi ? (tv || null) : forEachThis;
        // An untyped target (`es.addEventListener('update', …)` on an
        // EventSource) still delivers its type's default event.
        if (isListenerApi && !cbParamType && tv && tv.typeName) {
          const dflt = defaultEventTypeFor(db, tv.typeName, eventName);
          if (dflt) cbParamType = dflt;
        }
        const resolvedCb = resolveCallableTargets(ctx, state, cbValue, loc, { listenerObject: isListenerApi });
        if (resolvedCb.unknown) {
          ctx.assumptions.raise(
            REASONS.OPAQUE_CALL,
            'callback passed to `' + (resolved.prop || instr.methodName || instr.calleeName || 'call') +
              '` is not a function the analysis can resolve — its body is not analysed',
            loc
          );
        }
        for (const target of resolvedCb.targets) {
          const v = target.closure;
          const callOpts = {
            native: target.native,
            thisValue: target.hasBoundThis ? target.thisValue : platformThis,
            boundArgs: target.boundArgs,
            eventTarget: isListenerApi ? (tv || null) : null,
          };
          // A reaction on a boxed promise reads its argument from the box
          // every time it is walked, and its result settles the promise
          // `.then()` returned.
          if (tv && tv._promiseBox && (instr.methodName === 'then' || instr.methodName === 'catch')) {
            callOpts.promiseBox = tv._promiseBox;
            callOpts.promiseReject = desc.callbackRejectArg === idx;
            callOpts.derivedBox = derivedPromiseBox(ctx, tv._promiseBox, instr);
          }
          if (!v) {
            // Promise resolver used directly as the callback.
            await walkCallback(ctx, state, null, loc, cbParamType, handlerContext, cbParamVal, extraCbArgs, false, callOpts);
            continue;
          }
          {
            if (msgChanInfo) {
              await registerChannelListener(ctx, state, msgChanInfo, v, loc, instr, callOpts.thisValue || tv);
            }
            if (eventName) {
              if (!ctx._customEventListeners) ctx._customEventListeners = new Map();
              let list = ctx._customEventListeners.get(eventName);
              if (!list) { list = []; ctx._customEventListeners.set(eventName, list); }
              if (!list.some(item => item.cb.functionId === v.functionId && item.loc === loc)) {
                list.push({ cb: v, loc, instr, thisValue: callOpts.thisValue || tv || null });
              }
              if (!cbParamVal && ctx._dispatchedEvents && ctx._dispatchedEvents.has(eventName)) {
                cbParamVal = ctx._dispatchedEvents.get(eventName);
                if (!cbParamType && cbParamVal && cbParamVal.typeName) {
                  cbParamType = cbParamVal.typeName;
                }
              }
            }
            // For `Promise.prototype.then/catch`, `builtins/core.js` already walks
            // settled callbacks synchronously and hooks pending deferred boxes via
            // `box.onFulfilled`/`box.onRejected`. Skip redundant post-top
            // re-registration when any continuation passed to this `.then(a, u)`
            // is already active on the call stack (mutually-recursive async step
            // pairs like `_asyncToGenerator`'s `Promise.resolve(s).then(a, u)`).
            if (tv && tv.typeName === 'Promise' &&
                (instr.methodName === 'then' || instr.methodName === 'catch') &&
                state.callStack && state.callStack.length > 0) {
              let anyCbOnStack = false;
              for (const cidx of desc.callbackArgs) {
                if (typeof cidx !== 'number' || !argValues[cidx]) continue;
                for (const cv of D.disjunctVariants(argValues[cidx])) {
                  if (cv && cv.kind === D.V.CLOSURE && cv.functionId &&
                      state.callStack.some(f => f.funcId === cv.functionId)) {
                    anyCbOnStack = true;
                    break;
                  }
                }
                if (anyCbOnStack) break;
              }
              if (anyCbOnStack) continue;
            }
            await walkCallback(ctx, state, v, loc, cbParamType, handlerContext, cbParamVal, extraCbArgs, false, callOpts);
          }
        }
      }
    }
  }

  // Event type a target delivers for an event name the global
  // `eventMap` does not classify, declared on the target's type as
  // `eventTypes: { '*': 'MessageEvent', open: 'Event', … }`.
  function defaultEventTypeFor(db, typeName, eventName) {
    const seen = new Set();
    let cur = typeName;
    while (typeof cur === 'string' && cur && !seen.has(cur)) {
      seen.add(cur);
      const td = dbType(db, cur);
      if (!td) return null;
      if (td.eventTypes) {
        const et = (eventName != null && hasOwn(td.eventTypes, eventName))
          ? td.eventTypes[eventName]
          : (hasOwn(td.eventTypes, '*') ? td.eventTypes['*'] : null);
        if (et && dbType(db, et)) return et;
        if (et) return null;
      }
      cur = td.extends || null;
    }
    return null;
  }

  // walkCallback — REGISTRATION ONLY (post-fixpoint redesign).
  //
  // Records the callback on `ctx._registeredCallbacks` so the
  // whole-program fixpoint driver (src/index.js) can re-walk it
  // against the accumulated post-top heap.
  // Resolve a single closure capture entry against the live caller
  // state (preferring exact call-site `liveBindings[slotKey]`, then
  // live enclosing call-stack `_liveSlots[slotKey]`, then creation-time
  // snapshot `c.value`, and finally direct `c.outerReg` for legacy
  // closures without a `slotKey`).
  function resolveEnvCellSlot(heap, c, db) {
    if (!heap || !c || !c.slotKey) return null;
    if (c.envCellId) {
      const ec = D.overlayGet(heap, c.envCellId);
      if (ec && ec.fields && ec.fields[c.slotKey] && ec.fields[c.slotKey].kind !== D.V.BOTTOM) {
        return ec.fields[c.slotKey];
      }
      return null;
    }
    if (c.envCellIds && c.envCellIds.size > 0) {
      let acc = null;
      for (const eid of c.envCellIds) {
        const ec = D.overlayGet(heap, eid);
        const v = ec && ec.fields && ec.fields[c.slotKey];
        if (v && v.kind !== D.V.BOTTOM) {
          acc = acc ? D.join(acc, v, db) : v;
        }
      }
      return acc;
    }
    return null;
  }

  function resolveCaptureValue(ctx, state, instr, c) {
    if (!c || c.innerReg == null) return null;
    if (c.slotKey) {
      const colonIdx = c.slotKey.indexOf(':');
      const declFnId = colonIdx > 0 ? c.slotKey.slice(0, colonIdx) : null;
      const inDeclFn = !!(declFnId && ctx && ctx._currentFnId === declFnId);
      const declFn = (declFnId && ctx && ctx.module) ? getFunctionById(ctx.module, declFnId) : null;
      const isMutatedOrHoisted = !c.value || c.value.kind === D.V.BOTTOM ||
        (c.finalOuterReg != null && c.finalOuterReg !== c.outerReg) ||
        !!(declFn && declFn._mutatedOrHoistedSlots && declFn._mutatedOrHoistedSlots.has(c.slotKey));
      const isPerIter = !!(declFn && declFn._perIterationSlots && declFn._perIterationSlots.has(c.slotKey));
      const isPerIterMutated = !!(isPerIter && declFn._perIterationMutatedSlots && declFn._perIterationMutatedSlots.has(c.slotKey));
      // ECMA-262 §9.1: when invoked from the closure's declaring/forwarding
      // function in the same lexical activation, check the current frame's
      // `liveBindings` and transitive capture registers BEFORE walking ancestor
      // frames on `ctx._liveSlots` (otherwise recursive inner activations with
      // transitively-captured bindings would read the outer activation's stale
      // frame from `ctx._liveSlots`).
      const curEnvId = inDeclFn ? currentEnvCellId(state, declFnId) : null;
      const envMatchesCurrent = !inDeclFn || !c.envCellId || c.envCellId === curEnvId;
      if (envMatchesCurrent) {
        if (instr && instr.liveBindings && instr.liveBindings[c.slotKey] != null) {
          const live = D.getReg(state, instr.liveBindings[c.slotKey]);
          if (live && live.kind !== D.V.BOTTOM) return live;
        }
        if (inDeclFn && !isPerIter && declFn) {
          const finalReg = declFn._finalSlotRegs && declFn._finalSlotRegs[c.slotKey];
          if (finalReg != null && (finalReg === c.outerReg || isMutatedOrHoisted)) {
            const liveFinal = D.getReg(state, finalReg);
            if (liveFinal && liveFinal.kind !== D.V.BOTTOM) return liveFinal;
          }
        }
      }
      if (!inDeclFn || envMatchesCurrent) {
        if (ctx._slotReadLog) ctx._slotReadLog.add(c.slotKey);
        const ancestorVal = readLiveSlotFrame(ctx._liveSlots, c.slotKey);
        if (ancestorVal && ancestorVal.kind !== D.V.BOTTOM) {
          const ancEnv = (ctx._envCells && declFnId) ? ctx._envCells[declFnId] : null;
          if (!c.envCellId || !ancEnv || c.envCellId === ancEnv) {
            return ancestorVal;
          }
        }
      }
      // Escaped closure reading a hoisted or reassigned outer lexical binding
      // (e.g. UMD/IIFE factory `var e = {}; e = function() { new e.Req(); }; e.Req = R; return e;`),
      // or a per-iteration loop-body lexical binding mutated after capture:
      // consult the persisted lexical environment cell(s) on the heap.
      if ((isMutatedOrHoisted || isPerIterMutated) && state && state.heap && (c.envCellId || c.envCellIds)) {
        const ev = resolveEnvCellSlot(state.heap, c, ctx.typeDB);
        if (ev) return ev;
      }
      if (c.value && c.value.kind !== D.V.BOTTOM) return c.value;
      if (c.outerReg != null) {
        const live = D.getReg(state, c.outerReg);
        if (live && live.kind !== D.V.BOTTOM) return live;
      }
      return null;
    }
    if (c.outerReg != null) {
      const live = D.getReg(state, c.outerReg);
      if (live && live.kind !== D.V.BOTTOM) return live;
    }
    if (c.value && c.value.kind !== D.V.BOTTOM) return c.value;
    return null;
  }

  const LIVE_SLOT_FRAME_TAG = Symbol('LiveSlotFrame');

  function readLiveSlotFrame(frame, sk) {
    if (!frame) return undefined;
    if (frame.tag !== LIVE_SLOT_FRAME_TAG) return frame[sk];
    if (frame.onlyKeys && !frame.onlyKeys.has(sk)) return undefined;
    if (frame.cache && Object.prototype.hasOwnProperty.call(frame.cache, sk)) {
      return frame.cache[sk];
    }
    let cur = frame;
    let res = undefined;
    while (cur) {
      if (cur.tag !== LIVE_SLOT_FRAME_TAG) {
        res = cur[sk];
        break;
      }
      if (cur.onlyKeys && !cur.onlyKeys.has(sk)) {
        res = undefined;
        break;
      }
      if (cur.cache && Object.prototype.hasOwnProperty.call(cur.cache, sk)) {
        res = cur.cache[sk];
        break;
      }
      let v = null;
      if (cur.liveBindings && cur.liveBindings[sk] != null) {
        v = D.getReg(cur.state, cur.liveBindings[sk]);
      } else if (cur.finalSlots && cur.finalSlots[sk] != null && (!cur.capturedKeys || cur.capturedKeys.has(sk))) {
        v = D.getReg(cur.state, cur.finalSlots[sk]);
      }
      if (v && v.kind !== D.V.BOTTOM) {
        res = v;
        break;
      }
      cur = cur.prev;
    }
    if (!frame.cache) frame.cache = Object.create(null);
    frame.cache[sk] = res;
    return res;
  }

  // O(1) live-slot lookup matching `buildMergedLiveSlots` without cloning all
  // enclosing slots on summary-cache hits.
  function lookupCallerLiveSlot(prev, state, liveBindings, finalSlots, capturedKeys, sk) {
    let v = null;
    if (liveBindings && liveBindings[sk] != null) {
      v = D.getReg(state, liveBindings[sk]);
    } else if (finalSlots && finalSlots[sk] != null && (!capturedKeys || capturedKeys.has(sk))) {
      v = D.getReg(state, finalSlots[sk]);
    }
    if (v && v.kind !== D.V.BOTTOM) return v;
    return readLiveSlotFrame(prev, sk);
  }

  function callerShadowsLiveSlot(state, liveBindings, finalSlots, capturedKeys, sk) {
    if (liveBindings && liveBindings[sk] != null) {
      const v = D.getReg(state, liveBindings[sk]);
      if (v && v.kind !== D.V.BOTTOM) return true;
    } else if (finalSlots && finalSlots[sk] != null && (!capturedKeys || capturedKeys.has(sk))) {
      const v = D.getReg(state, finalSlots[sk]);
      if (v && v.kind !== D.V.BOTTOM) return true;
    }
    return false;
  }

  // Build O(1) lazy linked live-slot frame for a call site so nested helper
  // calls inside a closure's defining function still observe the defining
  // function's live mutated bindings without copying 200+ enclosing UMD slots.
  function buildMergedLiveSlots(ctx, state, instr, onlyKeys) {
    if (onlyKeys && onlyKeys.size === 0) return null;
    const prev = ctx._liveSlots || null;
    const curFn = (ctx && ctx.module && ctx._currentFnId)
      ? getFunctionById(ctx.module, ctx._currentFnId)
      : null;
    const finalSlots = (curFn && curFn._finalSlotRegs) || null;
    const liveBindings = (instr && instr.liveBindings) || null;
    if (!onlyKeys && !liveBindings && !finalSlots) return prev;
    if (prev && prev.tag === LIVE_SLOT_FRAME_TAG && !onlyKeys && !prev.onlyKeys &&
        prev.state === state && prev.liveBindings === liveBindings && prev.finalSlots === finalSlots) {
      return prev;
    }
    const capturedKeys = finalSlots ? getCapturedSlotKeySet(ctx) : null;
    return {
      tag: LIVE_SLOT_FRAME_TAG,
      prev,
      state,
      liveBindings,
      finalSlots,
      capturedKeys,
      onlyKeys: onlyKeys || null,
      cache: null,
    };
  }

  // registerCallable — the single registration entry point. Resolves
  // `value` to its callable targets and queues each for the
  // whole-program fixpoint with the platform's calling convention:
  //
  //   spec.thisValue     the `this` the platform supplies (the
  //                      EventTarget for a listener); a bound
  //                      function's own `this` takes precedence and
  //                      arrow functions ignore both.
  //   spec.eventTarget   the object the event is dispatched on, used
  //                      to type `event.currentTarget` (and `target`
  //                      when the target cannot have descendants).
  //   spec.listenerObject accept `{ handleEvent }` objects.
  //
  // Returns the number of targets registered. A callable the engine
  // cannot resolve raises a soundness assumption: its body, and any
  // sink in it, is not analysed.
  async function registerCallable(ctx, state, value, loc, spec) {
    const res = resolveCallableTargets(ctx, state, value, loc, { listenerObject: !!spec.listenerObject });
    for (const t of res.targets) {
      await walkCallback(
        ctx, state, t.closure, loc, spec.firstParamType || null, spec.handlerContext || null,
        spec.firstParamValue || null, spec.extraArgs || null, !!spec.opaqueFallback,
        {
          native: t.native,
          thisValue: t.hasBoundThis ? t.thisValue : (spec.thisValue || null),
          boundArgs: t.boundArgs,
          eventTarget: spec.eventTarget || null,
        }
      );
    }
    if (res.unknown && !spec.silentUnknown) {
      ctx.assumptions.raise(
        REASONS.OPAQUE_CALL,
        'callback registered with `' + (spec.calleeLabel || 'a platform API') +
          '` is not a function the analysis can resolve — its body is not analysed',
        loc
      );
    }
    return res.targets.length;
  }

  // --- Entry points ------------------------------------------------------------
  //
  // A function the analysed code never calls can still run: an
  // `export`ed binding is called by whoever imports the module, and a
  // function stored on the global object (`window.render = r`) by any
  // other script on the page. Those are entry points. Each is queued
  // for the whole-program fixpoint like a registered callback and
  // walked with UNKNOWN arguments — opaque, untainted placeholders.
  //
  // Unknown, not attacker-controlled: an entry point's caller is other
  // trusted code, so `export function show(el, h) { el.innerHTML = h }`
  // alone is not a finding; a source read inside the function, or
  // state the program itself tainted, is.
  //
  // A class is entered through an instance: the constructor runs once
  // with unknown arguments and every prototype method is queued with
  // that instance as `this` (static methods with the class). A plain
  // object's function-valued properties are queued with the object as
  // `this`. `registerEntryPoints` returns the state after any
  // construction it performed.
  async function registerEntryPoints(ctx, state, entries) {
    for (const entry of entries) {
      const value = entryPointValue(state, entry.value);
      if (!value) continue;
      for (const v of D.disjunctVariants(unwrapPromiseValue(value))) {
        if (!v) continue;
        if (v.kind === D.V.CLOSURE || v.boundCall) {
          await registerEntryCallable(ctx, state, v, entry.name, null, entry.onlyIfUncalled);
          continue;
        }
        if (v.kind !== D.V.OBJECT || !v.objId) continue;
        const cell = D.overlayGet(state.heap, v.objId);
        if (!cell) continue;
        if (cell.kind === 'Class' || D.cellMeta(cell, 'ctor')) {
          state = await registerEntryClass(ctx, state, v, cell, entry.name, entry.onlyIfUncalled);
          continue;
        }
        if (cell.kind !== 'Object' && cell.kind !== 'object') continue;
        if (cell.fields) {
          for (const k in cell.fields) {
            const fv = entryPointValue(state, cell.fields[k]);
            if (fv) await registerEntryCallable(ctx, state, fv, entry.name + '.' + k, v, entry.onlyIfUncalled);
          }
        }
      }
    }
    return state;
  }

  // A binding assigned from a nested function is held in a ClosureCell.
  function entryPointValue(state, v) {
    if (!v || v.kind === D.V.BOTTOM) return null;
    if (v.kind === D.V.OBJECT && v.typeName === 'ClosureCell' && v.objId) {
      const cc = D.overlayGet(state.heap, v.objId);
      return (cc && cc.fields && cc.fields.v && cc.fields.v.kind !== D.V.BOTTOM) ? cc.fields.v : null;
    }
    return v;
  }

  function entryPointLoc(ctx, closure) {
    const fn = closure && closure.functionId
      ? getFunctionById(ctx.module, closure.functionId)
      : null;
    return (fn && (fn.location || fn.loc)) ||
      (closure && closure.provenance && closure.provenance[0]) ||
      { file: ctx.module.name, line: 0, col: 0, pos: 0 };
  }

  function isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled) {
    return !!(onlyIfUncalled && loc && typeof loc.file === 'string' &&
      /^https?:\/\//i.test(loc.file) &&
      ctx && ctx.htmlDomIndex && ctx.htmlDomIndex.isHtmlDocument &&
      !ctx.htmlDomIndex.hasUnloadedExternalScripts);
  }

  async function registerEntryCallable(ctx, state, value, name, thisValue, onlyIfUncalled) {
    const res = resolveCallableTargets(ctx, state, value, null, { listenerObject: false });
    for (const t of res.targets) {
      if (!t.closure) continue;
      const loc = entryPointLoc(ctx, t.closure);
      if (isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled)) continue;
      await walkCallback(ctx, state, t.closure, loc, null, null, null, null, true, {
        thisValue: t.hasBoundThis ? t.thisValue : (thisValue || null),
        boundArgs: t.boundArgs,
        entryPoint: name,
        onlyIfUncalled: !!onlyIfUncalled,
      });
    }
  }

  async function registerEntryClass(ctx, state, classRef, classCell, name, onlyIfUncalled) {
    if (!ctx._entryClassesDone) ctx._entryClassesDone = new Set();
    if (ctx._entryClassesDone.has(classRef.objId)) return state;
    ctx._entryClassesDone.add(classRef.objId);
    // Construct one instance with unknown arguments.
    const ctorVal = D.cellMeta(classCell, 'ctor');
    const ctorFn = (ctorVal && ctorVal.kind === D.V.CLOSURE && ctorVal.functionId)
      ? getFunctionById(ctx.module, ctorVal.functionId)
      : null;
    // Published on the global object and already instantiated by the
    // analysed code: its callers are visible.
    if (onlyIfUncalled && ctorFn && ctx._invokedFns && ctx._invokedFns.has(ctorFn.id)) return state;
    const loc = entryPointLoc(ctx, ctorVal) || { file: ctx.module.name, line: 0, col: 0, pos: 0 };
    if (isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled)) return state;
    const nParams = (ctorFn && ctorFn.params) ? ctorFn.params.length : 0;
    const args = [];
    for (let i = 0; i < nParams; i++) args.push(D.opaque([], null, loc));
    const synthInstr = {
      op: OP.NEW, _id: 'entry:' + classRef.objId, dest: null, ctor: null, args: [], spreadAt: null,
      calleeName: null,
    };
    const savedPath = ctx.currentPath;
    ctx.currentPath = null;
    let working = D.unfreezeState(D.freezeState(state));
    const savedThrew = ctx._instrThrew;
    const res = await applyConstructValue(ctx, working, synthInstr, classRef, args, loc);
    ctx._instrThrew = savedThrew;
    ctx.currentPath = savedPath;
    const instance = res.value;
    working = clearThrowRegs(res.state);
    state = D.freezeState(working);
    const thisForMethods = (instance && instance.kind !== D.V.BOTTOM) ? instance : null;
    // Prototype methods and accessors (own and inherited) with the instance as `this`.
    const seen = new Set();
    let cls = classCell;
    while (cls && !seen.has(cls)) {
      seen.add(cls);
      const protoMaps = [cls.protoFields, cls.protoGetters, cls.protoSetters, cls.protoSymbols];
      for (let pi = 0; pi < protoMaps.length; pi++) {
        const pm = protoMaps[pi];
        if (!pm) continue;
        for (const k in pm) {
          const mv = pm[k];
          if (mv) await registerEntryCallable(ctx, state, mv, name + '.prototype.' + k, thisForMethods, onlyIfUncalled);
        }
      }
      const parent = D.cellMeta(cls, 'parent');
      cls = (parent && parent.kind === D.V.OBJECT && parent.objId) ? D.overlayGet(state.heap, parent.objId) : null;
    }
    // Static methods with the class as `this`.
    if (classCell.fields) {
      for (const k in classCell.fields) {
        const sv = classCell.fields[k];
        if (sv && (sv.kind === D.V.CLOSURE || sv.boundCall)) {
          await registerEntryCallable(ctx, state, sv, name + '.' + k, classRef, onlyIfUncalled);
        }
      }
    }
    return state;
  }

  function clearThrowRegs(state) {
    return D.clearThrows(state);
  }

  const _fnUsesArgsCache = new WeakMap();
  function fnUsesArguments(fn) {
    if (!fn || !fn.cfg) return false;
    const hit = _fnUsesArgsCache.get(fn);
    if (hit !== undefined) return hit;
    let uses = false;
    for (const [, blk] of fn.cfg.blocks) {
      const instrs = blk && blk.instructions;
      if (!instrs) continue;
      for (let i = 0; i < instrs.length; i++) {
        if (instrs[i].op === OP.GET_ARGS) { uses = true; break; }
      }
      if (uses) break;
    }
    _fnUsesArgsCache.set(fn, uses);
    return uses;
  }

  async function walkCallback(ctx, state, closureValue, loc, firstParamType, handlerContext,
                              firstParamValue, extraArgs, opaqueFallback, callOpts) {
    const nativeCallee = (callOpts && callOpts.native) || null;
    const calleeFn = closureValue
      ? getFunctionById(ctx.module, closureValue.functionId)
      : null;
    if (!nativeCallee && (!calleeFn || !calleeFn.cfg)) return;
    const cbThis = (callOpts && callOpts.thisValue) || null;
    const boundArgs = (callOpts && callOpts.boundArgs && callOpts.boundArgs.length > 0)
      ? callOpts.boundArgs.slice() : null;
    const eventTarget = (callOpts && callOpts.eventTarget) || null;
    const promiseBox = (callOpts && callOpts.promiseBox) || null;
    const promiseReject = !!(callOpts && callOpts.promiseReject);
    const derivedBox = (callOpts && callOpts.derivedBox) || null;

    // Snapshot captures (preferring live slot value at registration
    // time, falling back to the closure's applyFunc-time snapshot).
    const closureCaptures = (closureValue && closureValue.captures) || [];
    const resolvedCaptures = [];
    for (const c of closureCaptures) {
      if (!c || c.innerReg == null) continue;
      const val = resolveCaptureValue(ctx, state, ctx._currentCallInstr || null, c);
      if (val) resolvedCaptures.push({ innerReg: c.innerReg, value: val });
    }

    if (firstParamValue) markEscapedArgsValue(ctx, firstParamValue);
    if (cbThis) markEscapedArgsValue(ctx, cbThis);
    if (extraArgs) {
      for (let i = 0; i < extraArgs.length; i++) markEscapedArgsValue(ctx, extraArgs[i]);
    }
    if (boundArgs) {
      for (let i = 0; i < boundArgs.length; i++) markEscapedArgsValue(ctx, boundArgs[i]);
    }

    if (!ctx._registeredCallbacks) ctx._registeredCallbacks = [];
    if (!ctx._registeredCallbackBySite) ctx._registeredCallbackBySite = new Map();
    const capFp = resolvedCaptures.length > 0
      ? resolvedCaptures.map(rc => rc.innerReg + '=' + D.valueFingerprint(rc.value)).join(',')
      : '';
    const extraFp = (extraArgs && extraArgs.length > 0)
      ? '|x=' + extraArgs.map(D.valueFingerprint).join(',')
      : '';
    const bindFp = (cbThis ? '|t=' + D.valueFingerprint(cbThis) : '') +
      (boundArgs ? '|b=' + boundArgs.map(D.valueFingerprint).join(',') : '') +
      (promiseBox ? '|pb=' + (promiseReject ? 'R:' : 'F:') + promiseBox.key : '');
    const paramFp = (firstParamType || '') + '|' +
      (firstParamValue ? D.valueFingerprint(firstParamValue) : '') + extraFp + bindFp;
    const evKey = (handlerContext && handlerContext.event) || '';
    const pathKey = ctx.currentPath ? ctx.currentPath.expr : '';
    const calleeKey = calleeFn
      ? (calleeFn.id || 0)
      : ('native:' + (nativeCallee._promiseResolveToken || nativeCallee._promiseRejectToken || ''));
    const isZeroParamIgnorableEvent = !!(
      calleeFn &&
      (!calleeFn.params || calleeFn.params.length === 0) &&
      !calleeFn.restParam &&
      !fnUsesArguments(calleeFn) &&
      !firstParamValue &&
      (!extraArgs || extraArgs.length === 0) &&
      !promiseBox
    );
    const key = isZeroParamIgnorableEvent
      ? ('0p:' + calleeKey + '|p=' + pathKey + '|c=' + capFp + '|b=' + bindFp)
      : (calleeKey + '@' +
        (loc && loc.file ? loc.file : '') + ':' +
        (loc && loc.pos != null ? loc.pos : 0) +
        '|e=' + evKey + '|p=' + pathKey + '|c=' + capFp + '|a=' + paramFp);
    if (!ctx._registeredCallbackKeys) ctx._registeredCallbackKeys = new Set();
    if (ctx._registeredCallbackKeys.has(key)) return;
    ctx._registeredCallbackKeys.add(key);

    // Merge re-registrations of the exact same `(fn, site, event, firstParamType,
    // path, taintSig)` in place (joining captures/args) rather than appending
    // redundant copies that differ only in untainted assumption chains or
    // iteration-specific sibling values. Because `taintSig` includes every
    // taint label and symbolic formula expression across captures/args, clean
    // vs tainted registrations and distinct symbolic witnesses always stay
    // completely separate.
    const collectTaintSig = (v, lbls, forms) => {
      if (!v) return;
      if (v.labels && v.labels.size > 0) {
        for (const l of v.labels) lbls.add(l);
      }
      if (v.formula && v.formula.sorts) {
        for (const _ in v.formula.sorts) { forms.add(v.formula.expr); break; }
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) collectTaintSig(v.variants[i], lbls, forms);
      }
    };
    const sigLbls = new Set();
    const sigForms = new Set();
    collectTaintSig(firstParamValue, sigLbls, sigForms);
    if (extraArgs) {
      for (let i = 0; i < extraArgs.length; i++) collectTaintSig(extraArgs[i], sigLbls, sigForms);
    }
    for (let i = 0; i < resolvedCaptures.length; i++) {
      collectTaintSig(resolvedCaptures[i].value, sigLbls, sigForms);
    }
    const taintSig = (sigLbls.size > 0 ? 'L[' + Array.from(sigLbls).sort().join(',') + ']' : '') +
      (sigForms.size > 0 ? 'F[' + Array.from(sigForms).sort().join('|') + ']' : '');
    if (cbThis) collectTaintSig(cbThis, sigLbls, sigForms);
    if (boundArgs) {
      for (let i = 0; i < boundArgs.length; i++) collectTaintSig(boundArgs[i], sigLbls, sigForms);
    }
    const taintSig2 = (sigLbls.size > 0 ? 'L[' + Array.from(sigLbls).sort().join(',') + ']' : '') +
      (sigForms.size > 0 ? 'F[' + Array.from(sigForms).sort().join('|') + ']' : '');
    const tgKey = (eventTarget && eventTarget.domCell) ? ('|tg=' + eventTarget.domCell) : '';
    const baseSiteKey = calleeKey + '@' +
      (loc && loc.file ? loc.file : '') + ':' +
      (loc && loc.pos != null ? loc.pos : 0) +
      '|e=' + evKey + '|t=' + (firstParamType || '') + tgKey +
      '|bn=' + (boundArgs ? boundArgs.length : 0) +
      (promiseBox ? '|pb=' + (promiseReject ? 'R:' : 'F:') + promiseBox.key : '');
    const siteKey = baseSiteKey + '|ts=' + (cbThis || boundArgs ? taintSig2 : taintSig);
    if (!ctx._registeredCallbackByBaseSite) ctx._registeredCallbackByBaseSite = new Map();
    const prev = ctx._registeredCallbackBySite.get(siteKey) ||
      (ctx._callbackFixpointWidening ? ctx._registeredCallbackByBaseSite.get(baseSiteKey) : null);
    if (prev) {
      const comb = ctx._callbackFixpointWidening ? D.widen : D.join;
      let changed = false;
      const mergeVal = (oldV, newV) => {
        if (!newV) return oldV;
        if (!oldV) { changed = true; return newV; }
        if (oldV === newV || D.leq(newV, oldV, ctx.typeDB)) return oldV;
        const merged = comb(oldV, newV, ctx.typeDB);
        if (merged !== oldV && !D.leq(merged, oldV, ctx.typeDB)) changed = true;
        return merged;
      };
      if (cbThis) prev.thisValue = mergeVal(prev.thisValue, cbThis);
      if (eventTarget) prev.eventTarget = mergeVal(prev.eventTarget, eventTarget);
      if (boundArgs && prev.boundArgs) {
        for (let i = 0; i < boundArgs.length; i++) {
          prev.boundArgs[i] = mergeVal(prev.boundArgs[i], boundArgs[i]);
        }
      }
      const nextPath = ctx._callbackFixpointWidening
        ? D.widenPaths(prev.registrationPath, ctx.currentPath || null)
        : D.joinPaths(prev.registrationPath, ctx.currentPath || null);
      const pathChanged = nextPath !== prev.registrationPath &&
        !(prev.registrationPath && nextPath && SMT.astEquals(SMT.astOf(prev.registrationPath), SMT.astOf(nextPath)));
      if (pathChanged) {
        prev.registrationPath = nextPath;
        changed = true;
      }
      const byReg = new Map();
      for (let i = 0; i < prev.resolvedCaptures.length; i++) {
        byReg.set(prev.resolvedCaptures[i].innerReg, prev.resolvedCaptures[i]);
      }
      for (let i = 0; i < resolvedCaptures.length; i++) {
        const rc = resolvedCaptures[i];
        const ex = byReg.get(rc.innerReg);
        if (ex) {
          ex.value = mergeVal(ex.value, rc.value);
        } else {
          prev.resolvedCaptures.push(rc);
          byReg.set(rc.innerReg, rc);
          changed = true;
        }
      }
      if (firstParamValue) {
        prev.firstParamValue = mergeVal(prev.firstParamValue, firstParamValue);
      }
      if (extraArgs && extraArgs.length > 0) {
        if (!prev.extraArgs) {
          prev.extraArgs = extraArgs.slice();
          changed = true;
        } else {
          for (let i = 0; i < extraArgs.length; i++) {
            prev.extraArgs[i] = mergeVal(prev.extraArgs[i], extraArgs[i]);
          }
        }
      }
      if (callOpts && callOpts.opaqueCallAssumptionId != null && prev.opaqueCallAssumptionId == null) {
        prev.opaqueCallAssumptionId = callOpts.opaqueCallAssumptionId;
        changed = true;
      }
      if (changed) prev._dirty = true;
      return;
    }
    const entry = {
      fn: calleeFn,
      resolvedCaptures,
      rawCaptures: closureCaptures,
      firstParamType,
      firstParamValue: firstParamValue || null,
      extraArgs: extraArgs || null,
      handlerContext,
      registrationLoc: loc,
      registrationPath: ctx.currentPath || null,
      opaqueFallback: !!opaqueFallback,
      opaqueCallAssumptionId: (callOpts && callOpts.opaqueCallAssumptionId != null) ? callOpts.opaqueCallAssumptionId : null,
      native: nativeCallee,
      thisValue: cbThis,
      boundArgs,
      eventTarget,
      promiseBox,
      promiseReject,
      derivedBox,
      entryPoint: (callOpts && callOpts.entryPoint) || null,
      onlyIfUncalled: !!(callOpts && callOpts.onlyIfUncalled),
    };
    ctx._registeredCallbackBySite.set(siteKey, entry);
    if (!ctx._registeredCallbackByBaseSite.has(baseSiteKey)) {
      ctx._registeredCallbackByBaseSite.set(baseSiteKey, entry);
    }
    ctx._registeredCallbacks.push(entry);
  }

  // The Event object a listener receives, as far as the registration
  // tells us: `currentTarget` is the object the listener sits on. For
  // a target that cannot have descendants (XHR, WebSocket, FileReader,
  // a Worker, `window` …) the event is dispatched AT it, so `target`
  // and `srcElement` are the same object. A DOM Node may receive an
  // event bubbling up from a descendant, so those stay unknown.
  function refineEventParam(ctx, evVal, cb) {
    if (!evVal || evVal.kind !== D.V.OPAQUE) return evVal;
    const tgt = cb.eventTarget;
    const evName = cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
      cb.handlerContext.event.length > 0 ? cb.handlerContext.event : null;
    if (!tgt && !evName) return evVal;
    const props = Object.assign(Object.create(null), evVal.refinedProps || null);
    if (evName && !hasOwn(props, 'type')) {
      props.type = D.concrete(evName, 'string', cb.registrationLoc);
    }
    if (tgt) {
      if (!hasOwn(props, 'currentTarget')) props.currentTarget = tgt;
      let canBubbleFromDescendant = false;
      for (const tv of D.disjunctVariants(tgt)) {
        const tn = tv && tv.typeName;
        if (!tn || D.typeChainIncludes(ctx.typeDB, tn, 'Node') || tn === 'Window') {
          canBubbleFromDescendant = true;
          break;
        }
      }
      if (!canBubbleFromDescendant) {
        if (!hasOwn(props, 'target')) props.target = tgt;
        if (!hasOwn(props, 'srcElement')) props.srcElement = tgt;
      }
    }
    return Object.freeze(Object.assign({}, evVal, { refinedProps: Object.freeze(props) }));
  }

  function buildCallbackInitState(ctx, cb, persistedState) {
    let init = D.createStateSharingHeap(persistedState);
    for (const rc of cb.resolvedCaptures) {
      init = D.setReg(init, rc.innerReg, rc.value);
    }
    // For module-top-level or persisted-env captured variables initialized or
    // updated after callback registration (e.g. `addEventListener('click', fn);
    // const s = location.hash; function fn() { innerHTML = s; }`),
    // pick up the live post-initialization value from `persistedState`.
    if (cb.rawCaptures && cb.rawCaptures.length > 0 && persistedState) {
      for (const c of cb.rawCaptures) {
        if (!c || c.innerReg == null) continue;
        if (c.isTopSlot) {
          const topReg = (ctx && ctx.module && ctx.module.top && ctx.module.top._finalSlotRegs && c.slotKey)
            ? (ctx.module.top._finalSlotRegs[c.slotKey] || c.finalOuterReg)
            : c.finalOuterReg;
          if (topReg != null) {
            const postTopVal = D.getReg(persistedState, topReg);
            if (postTopVal && postTopVal.kind !== D.V.BOTTOM) {
              init = D.setReg(init, c.innerReg, postTopVal);
              continue;
            }
          }
        }
        const colonIdx = c.slotKey ? c.slotKey.indexOf(':') : -1;
        const declFnId = colonIdx > 0 ? c.slotKey.slice(0, colonIdx) : null;
        const declFn = (declFnId && ctx && ctx.module) ? getFunctionById(ctx.module, declFnId) : null;
        const isMutatedOrHoisted = !c.value || c.value.kind === D.V.BOTTOM ||
          (c.finalOuterReg != null && c.finalOuterReg !== c.outerReg) ||
          !!(declFn && declFn._mutatedOrHoistedSlots && declFn._mutatedOrHoistedSlots.has(c.slotKey));
        if (isMutatedOrHoisted && c.slotKey && persistedState.heap) {
          const ev = resolveEnvCellSlot(persistedState.heap, c, ctx.typeDB);
          if (ev) init = D.setReg(init, c.innerReg, ev);
        }
      }
    }
    // Lexical `this` register: nested arrow functions read the
    // handler's `this` through it.
    if (cb.fn.thisReg != null) {
      init = D.setReg(init, cb.fn.thisReg, cb.thisValue ||
        D.withDomCell(D.opaque([], 'Window', cb.registrationLoc), 'dom:global:window'));
    }
    const params = cb.fn.params || [];
    const nBound = cb.boundArgs ? cb.boundArgs.length : 0;
    if (!ctx._calledParamAssumptions) ctx._calledParamAssumptions = new Set();
    for (let ppi = 0; ppi < params.length; ppi++) {
      const paramReg = params[ppi];
      // Arguments fixed by `.bind(thisArg, a, b)` come first; the
      // runtime-supplied ones (event, timer args) follow.
      if (ppi < nBound) {
        init = D.setReg(init, paramReg, cb.boundArgs[ppi] || D.concrete(undefined, undefined, cb.registrationLoc));
        continue;
      }
      const pi = ppi - nBound;
      if (cb.extraArgs && pi < cb.extraArgs.length && cb.extraArgs[pi]) {
        init = D.setReg(init, paramReg, cb.extraArgs[pi]);
        continue;
      }
      const typeName = (pi === 0 && cb.firstParamType) ? cb.firstParamType : null;
      const paramKey = cb.fn.id + ':' + paramReg + (cb.opaqueFallback ? ':opq' : '');
      let aId;
      if (cb.opaqueFallback && cb.opaqueCallAssumptionId != null) {
        aId = cb.opaqueCallAssumptionId;
      } else if (!ctx._calledParamAssumptions.has(paramKey)) {
        // An entry point's caller is code outside the analysis: what it
        // passes is unknown, and walking with an untainted placeholder
        // can miss a flow that depends on it — a soundness assumption.
        const a = cb.entryPoint
          ? ctx.assumptions.raise(
            REASONS.EXTERNAL_MODULE,
            'parameter of entry point `' + cb.entryPoint + '` is supplied by a caller outside the analysed code — ' +
              'walked with an unknown, untainted placeholder; a flow that depends on what the caller passes is not reported',
            cb.registrationLoc,
            { severity: 'soundness' }
          )
          : cb.opaqueFallback
            ? ctx.assumptions.raise(
              REASONS.OPAQUE_CALL,
              'callback argument is supplied by an unresolved/opaque callee — walking with an Opaque placeholder',
              cb.registrationLoc
            )
            : ctx.assumptions.raise(
              REASONS.UI_INTERACTION,
              'callback argument is supplied by the runtime — walking with an Opaque placeholder' +
                (typeName ? ' typed as ' + typeName : ''),
              cb.registrationLoc
            );
        aId = a.id;
        ctx._calledParamAssumptions.add(paramKey);
        ctx._calledParamAssumptionIds = ctx._calledParamAssumptionIds || Object.create(null);
        ctx._calledParamAssumptionIds[paramKey] = aId;
      } else {
        aId = (ctx._calledParamAssumptionIds && ctx._calledParamAssumptionIds[paramKey]) || null;
      }
      // A known resolution value (see walkCallbackArgs) replaces
      // the opaque placeholder for the first parameter, so taint
      // carried by the promise reaches the handler body.
      const p0 = pi === 0 ? callbackFirstArg(cb) : null;
      if (p0) {
        init = D.setReg(init, paramReg, p0);
        continue;
      }
      let pv = D.opaque(aId != null ? [aId] : [], typeName, cb.registrationLoc);
      if (pi === 0 && cb.handlerContext && cb.handlerContext.event) pv = refineEventParam(ctx, pv, cb);
      init = D.setReg(init, paramReg, pv);
    }
    if (cb.registrationPath) init = D.withPath(init, cb.registrationPath);
    return init;
  }

  // First runtime-supplied argument of a registered callback when it
  // is known: the value recorded at registration, joined — for a
  // promise reaction — with whatever the promise's box holds NOW, so
  // a resolution that happened after registration is seen on the next
  // fixpoint pass.
  function callbackFirstArg(cb) {
    let p0 = cb.firstParamValue || null;
    if (cb.promiseBox) {
      const bv = cb.promiseReject ? cb.promiseBox.rejected : cb.promiseBox.value;
      if (bv) {
        // A registration-time value that is the still-pending promise
        // itself says nothing beyond what the box now says.
        p0 = (p0 && !p0._promiseBox) ? D.join(p0, bv) : bv;
      }
    }
    return p0;
  }

  // The runtime-supplied argument list of a registered callback, for
  // targets that are not closures (promise resolvers).
  function callbackRuntimeArgs(ctx, cb) {
    const out = cb.boundArgs ? cb.boundArgs.slice() : [];
    if (cb.extraArgs && cb.extraArgs.length > 0) {
      for (let i = 0; i < cb.extraArgs.length; i++) {
        out.push(cb.extraArgs[i] || D.concrete(undefined, undefined, cb.registrationLoc));
      }
      return out;
    }
    const p0 = callbackFirstArg(cb);
    if (p0) {
      out.push(p0);
    } else {
      let pv = D.opaque([], cb.firstParamType || null, cb.registrationLoc);
      if (cb.handlerContext && cb.handlerContext.event) pv = refineEventParam(ctx, pv, cb);
      out.push(pv);
    }
    return out;
  }

  // walkRegisteredCallback — walks one registered callback against
  // a supplied persisted state, returning the callback's exit
  // state (or null when recursion-guarded). Used by the fixpoint
  // driver to iterate callbacks with the growing persisted heap.
  async function walkRegisteredCallback(ctx, cb, persistedState) {
    if (cb.native) {
      // A native callable registered as a callback (a promise resolver
      // handed to a timer or used as an event handler): "calling" it
      // settles its promise with the runtime-supplied argument.
      let st = D.createStateSharingHeap(persistedState);
      if (cb.registrationPath) st = D.withPath(st, cb.registrationPath);
      const savedNativeFrame = pushFrameEnv(ctx, {
        _activeForInKey: null,
        currentPath: cb.registrationPath || null,
        _currentHandlerContext: cb.handlerContext || null,
        _sameValRegPairs: null,
      });
      try {
        const r = await invokeCalleeValue(
          ctx, st, { _id: 'cbn' }, cb.native,
          cb.thisValue || D.concrete(undefined, undefined, cb.registrationLoc),
          callbackRuntimeArgs(ctx, cb), cb.registrationLoc
        );
        const end = D.freezeState(r.state);
        return { exitState: end, exitVariants: [end], thrownStates: [] };
      } finally {
        popFrameEnv(ctx, savedNativeFrame);
      }
    }
    if (!cb.fn || !cb.fn.cfg) return null;
    let init = buildCallbackInitState(ctx, cb, persistedState);
    const cbThis = cb.fn.isArrow ? null : (cb.thisValue || null);
    const fp = buildArgsFingerprint(cb.fn, init, cb.fn.captures || [], cbThis);
    const frame = { funcId: cb.fn.id, argsFp: fp, callSiteId: 'cb:' + cb.fn.id };
    if (D.callStackContains(init, frame)) return null;
    init = D.pushCallStack(init, frame);

    // `arguments` inside the callback: the values bound to its
    // parameters, then any further runtime-supplied arguments.
    const runtimeArgs = callbackRuntimeArgs(ctx, cb);
    const cbParams = cb.fn.params || [];
    const restAt = cb.fn.restParamIndex != null ? cb.fn.restParamIndex : -1;
    const effArgs = [];
    for (let ai = 0; ai < Math.max(runtimeArgs.length, restAt >= 0 ? 0 : cbParams.length); ai++) {
      const pv = (ai < cbParams.length && ai !== restAt && (restAt < 0 || ai < restAt))
        ? D.getReg(init, cbParams[ai])
        : null;
      effArgs.push((pv && pv.kind !== D.V.BOTTOM) ? pv : (runtimeArgs[ai] || D.concrete(undefined, undefined, cb.registrationLoc)));
    }
    const savedCbFrame = pushFrameEnv(ctx, {
      _activeForInKey: null,
      _currentThisValue: cbThis,
      _currentHandlerContext: cb.handlerContext || null,
      _currentEffectiveArgs: effArgs,
      _frameArgsIds: null,
      _sameValRegPairs: null,
    });
    try {
      const analyse = getAnalyseFunction(ctx);
      const result = await analyse(ctx.module, cb.fn, init, ctx);
      // A promise reaction's outcome settles the promise that `then` /
      // `catch` returned: its return value fulfils it, an uncaught
      // throw rejects it. (An async reaction's own Promise is adopted.)
      if (cb.derivedBox && result) {
        let st = D.freezeState(result.exitState || init);
        let rv = result.returnValue || null;
        const tv = result.thrownValue || null;
        if (cb.fn.isAsync && (rv || tv)) {
          rv = wrapPromiseValue(result.alwaysThrows ? null : rv, cb.registrationLoc, tv);
        }
        if (rv && rv.kind !== D.V.BOTTOM && !(result.alwaysThrows && !cb.fn.isAsync)) {
          st = await settlePromiseBox(ctx, st, { _id: 'cbr' }, cb.derivedBox, false, rv, cb.registrationLoc);
        }
        if (!cb.fn.isAsync && tv && tv.kind !== D.V.BOTTOM) {
          st = await settlePromiseBox(ctx, st, { _id: 'cbr' }, cb.derivedBox, true, tv, cb.registrationLoc);
        }
      }
      return result;
    } finally {
      popFrameEnv(ctx, savedCbFrame);
    }
  }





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

  function wrapPromiseValue(val, loc, rejVal) {
    if (!val && rejVal) {
      const wrapped = D.opaque(rejVal.assumptionIds || [], 'Promise', loc);
      return Object.freeze(Object.assign({}, wrapped, { rejectionValue: rejVal }));
    }
    const v = val || D.concrete(undefined, undefined, loc);
    if (v.typeName === 'Promise' && (v.resolutionValue || v.rejectionValue || v.innerType)) {
      if (rejVal) {
        const nextRej = v.rejectionValue ? D.join(v.rejectionValue, rejVal) : rejVal;
        return Object.freeze(Object.assign({}, v, { rejectionValue: nextRej }));
      }
      return v;
    }
    let wrapped = D.opaque(v.assumptionIds || [], 'Promise', loc, v.labels);
    if (v.formula) wrapped = D.withFormula(wrapped, v.formula);
    if (v.sanitizedFor && v.labels && v.labels.size > 0) {
      wrapped = D.withSanitizedFor(wrapped, v.sanitizedFor);
    }
    const extra = { resolutionValue: v };
    if (rejVal) extra.rejectionValue = rejVal;
    return Object.freeze(Object.assign({}, wrapped, extra));
  }

  // --- Promise boxes -----------------------------------------------------------
  //
  // A promise created by `new Promise(executor)` (or
  // `Promise.withResolvers()`, or `.then()` on such a promise) is
  // settled by calling its resolver functions — and those are
  // first-class values: stored, passed to `setTimeout`, called from an
  // XHR `onload` three callbacks later. The value the promise resolves
  // to is therefore not known where the promise is created.
  //
  // Each such promise owns a BOX, keyed by its allocation site so that
  // re-walking the site (loop, callback fixpoint) finds the same box.
  // The box holds the JOIN of every value any call of its resolve /
  // reject function has passed, wherever that call happened. That is a
  // flow-insensitive summary, sound because it only grows. The promise
  // value and both resolver values point at the box, and reads of the
  // promise (`await`, `.then` reactions, property access through
  // `unwrapPromiseValue`) consult it at the time of the read.
  //
  // Late resolution is handled by the whole-program fixpoint:
  //   * a `.then` / `.catch` reaction is a registered callback whose
  //     parameter is read from the box each time it is walked;
  //   * the callback's return value settles the DERIVED promise's box,
  //     so chains propagate;
  //   * `ctx._promiseEpoch` counts box growth, and the driver keeps
  //     iterating while it changes (and re-walks the top level when a
  //     top-level `await` read a box that later grew).
  function promiseBoxFor(ctx, key, sites) {
    if (!ctx._promiseResolveBoxes) ctx._promiseResolveBoxes = new Map();
    let box = ctx._promiseResolveBoxes.get(key);
    if (!box) {
      box = {
        key,
        value: null,
        rejected: null,
        onFulfilled: [],
        onRejected: [],
        fired: new Set(),
        passFulfil: [],     // boxes that adopt this box's fulfilment unchanged
        passReject: [],     // boxes that adopt this box's rejection unchanged
        sites: sites ? new Set(sites) : new Set(),
        _activeSettling: 0,
        _widenedCycle: false,
      };
      ctx._promiseResolveBoxes.set(key, box);
    } else if (sites) {
      for (const s of sites) box.sites.add(s);
    }
    return box;
  }

  function promiseResolverValues(box, loc) {
    const resolveFn = Object.freeze(Object.assign({},
      D.opaque([], 'Function', loc),
      { _promiseResolveToken: box.key, entityId: 'pres:' + box.key }
    ));
    const rejectFn = Object.freeze(Object.assign({},
      D.opaque([], 'Function', loc),
      { _promiseRejectToken: box.key, entityId: 'prej:' + box.key }
    ));
    return { resolveFn, rejectFn };
  }

  // Attach `box` to a promise value (each variant of a Disjunct).
  function withPromiseBox(val, box, loc) {
    const attach = (v) => {
      const base = (v && v.kind === D.V.OPAQUE && v.typeName === 'Promise')
        ? v
        : wrapPromiseValue(v, loc);
      return Object.freeze(Object.assign({}, base, { _promiseBox: box, entityId: 'pbox:' + box.key }));
    };
    if (!val || val.kind === D.V.BOTTOM) return attach(D.opaque([], 'Promise', loc));
    if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
      let acc = null;
      for (const v of val.variants) {
        const a = attach(v);
        acc = acc ? D.join(acc, a) : a;
      }
      return acc;
    }
    return attach(val);
  }

  // The box a `then` / `catch` call on a boxed promise
  // settles: one per (parent box, call site), folding cyclic chains
  // (`p = p.then(...)` across loops or callbacks) to a canonical
  // per-site box so the set of promise boxes stays strictly finite.
  function derivedPromiseBox(ctx, parentBox, instr) {
    const siteTag = String(instr && instr._id != null ? instr._id : '?');
    if (parentBox && parentBox.sites && parentBox.sites.has(siteTag)) {
      const cyc = promiseBoxFor(ctx, 'then@' + siteTag, [siteTag]);
      cyc._widenedCycle = true;
      return cyc;
    }
    const nextSites = new Set(parentBox && parentBox.sites ? parentBox.sites : null);
    nextSites.add(siteTag);
    return promiseBoxFor(ctx, 'then:' + parentBox.key + '@' + siteTag, nextSites);
  }

  function linkPromisePassThrough(ctx, from, to, kind) {
    const list = kind === 'reject' ? from.passReject : from.passFulfil;
    if (from === to || list.indexOf(to) !== -1) return;
    list.push(to);
  }

  // The user-defined `then` method of a heap object (a "thenable"), or
  // null. Promises of the engine's own are not heap objects.
  function userThenOf(ctx, state, v, loc) {
    if (!v || v.kind !== D.V.OBJECT || !v.objId) return null;
    const cell = D.overlayGet(state.heap, v.objId);
    if (!cell || !cell.fields) return null;
    const thenVal = propLookupForVariant(ctx, state, v, { propName: 'then' }, loc);
    if (!thenVal) return null;
    const callables = D.disjunctVariants(thenVal).filter(x => x && (x.kind === D.V.CLOSURE || x.boundCall));
    if (callables.length === 0) return null;
    return callables.length === 1 ? callables[0] : D.disjunct(callables, loc);
  }

  // A promise resolved with `value` where `value` is, or may be, a user
  // thenable (`Promise.resolve(th)`, `return th` from an async
  // function): the promise adopts the thenable — its `then` is called
  // with the promise's resolving functions. Returns `{ state, value }`
  // with a boxed promise, or null when no variant of `value` is a
  // thenable and the ordinary representation applies.
  async function promiseResolvedWith(ctx, state, instr, value, loc, tag) {
    if (!value || value.kind === D.V.BOTTOM) return null;
    if (!D.disjunctVariants(value).some(v => userThenOf(ctx, state, v, loc))) return null;
    const box = promiseBoxFor(ctx, siteObjId(ctx, state, instr, tag || 'thn'));
    state = await settlePromiseBox(ctx, state, instr, box, false, value, loc);
    return { state, value: withPromiseBox(null, box, loc) };
  }

  // settlePromiseBox — record that `box` may be resolved (or rejected)
  // with `val`, then run whatever is already waiting on it. Returns
  // the state after any reactions it ran. Resolving with a promise
  // adopts that promise's own outcome.
  async function settlePromiseBox(ctx, state, instr, box, isReject, val, loc) {
    const work = [{ box, isReject, val }];
    const linked = new Set();
    const settledInCall = new Set();
    while (work.length > 0) {
      if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
      const item = work.pop();
      const b = item.box;
      let v = item.val || D.concrete(undefined, undefined, loc);
      if (!item.isReject) {
        // Adoption: `resolve(otherPromise)`.
        const pvs = D.disjunctVariants(v);
        let plain = null;
        let adopted = false;
        for (const pv of pvs) {
          if (pv && pv.kind === D.V.OPAQUE && pv.typeName === 'Promise' &&
              (pv.resolutionValue || pv.rejectionValue || pv._promiseBox || pv.innerType)) {
            adopted = true;
            if (pv.resolutionValue) work.push({ box: b, isReject: false, val: pv.resolutionValue });
            if (pv.rejectionValue) work.push({ box: b, isReject: true, val: pv.rejectionValue });
            if (pv._promiseBox && pv._promiseBox !== b) {
              const src = pv._promiseBox;
              linkPromisePassThrough(ctx, src, b, 'fulfil');
              linkPromisePassThrough(ctx, src, b, 'reject');
              if (src.value) work.push({ box: b, isReject: false, val: src.value });
              if (src.rejected) work.push({ box: b, isReject: true, val: src.rejected });
            }
            if (!pv.resolutionValue && !pv._promiseBox && pv.innerType) {
              work.push({ box: b, isReject: false, val: unwrapPromiseVariant(pv) });
            }
          } else if (pv && userThenOf(ctx, state, pv, loc)) {
            // Adoption of a user thenable: `resolve({ then(res, rej) {…} })`
            // calls its `then` with this promise's resolving functions.
            adopted = true;
            const thenKey = b.key + '|' + pv.objId;
            if (!linked.has(thenKey)) {
              linked.add(thenKey);
              const fns = promiseResolverValues(b, loc);
              const tr = await invokeCalleeValue(ctx, state, instr, userThenOf(ctx, state, pv, loc), pv,
                [fns.resolveFn, fns.rejectFn], loc);
              state = tr.state;
            }
          } else if (pv) {
            plain = plain ? D.join(plain, pv) : pv;
          }
        }
        if (adopted) {
          if (!plain) continue;
          v = plain;
        }
      }
      const slot = item.isReject ? 'rejected' : 'value';
      const prev = b[slot];
      const slotTag = b.key + ':' + slot;
      const shouldWiden = !!(prev && (
        ctx._callbackFixpointWidening ||
        (b._activeSettling || 0) > 0 ||
        b._widenedCycle ||
        settledInCall.has(slotTag)
      ));
      settledInCall.add(slotTag);
      const next = prev
        ? (shouldWiden ? D.widen(prev, v, ctx.typeDB) : D.join(prev, v, ctx.typeDB))
        : v;
      const grew = !prev || !D.leq(next, prev, ctx.typeDB, null, true);
      if (grew) {
        b[slot] = next;
        ctx._promiseEpoch = (ctx._promiseEpoch || 0) + 1;
        if (shouldWiden && ctx.assumptions) {
          ctx.assumptions.raise(
            REASONS.LOOP_WIDENING,
            'promise settlement slot "' + b.key + '.' + slot + '" widened to guarantee lattice termination',
            loc || { file: (ctx.module && ctx.module.name) || '<input>', line: 0, col: 0, pos: 0 }
          );
        }
      } else if (prev && next !== prev) {
        // Semantically subsumed: keep merged assumptionIds without advancing _promiseEpoch.
        const mergedIds = D.unionAssumptionIds ? D.unionAssumptionIds(prev, next) : null;
        if (mergedIds && mergedIds !== prev.assumptionIds) {
          b[slot] = Object.freeze(Object.assign({}, prev, { assumptionIds: mergedIds }));
        }
      }
      // Reactions registered before this settlement run now, in the
      // settling job's state (their own walk as registered callbacks
      // covers the rest).
      const waiters = item.isReject ? b.onRejected : b.onFulfilled;
      if (waiters && waiters.length > 0) {
        const vfp = D.valueFingerprint(b[slot]);
        b._activeSettling = (b._activeSettling || 0) + 1;
        try {
          for (let wi = 0; wi < waiters.length; wi++) {
            if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
            const w = waiters[wi];
            const fireKey = (item.isReject ? 'R:' : 'F:') + wi + ':' + vfp;
            if (b.fired.has(fireKey)) continue;
            b.fired.add(fireKey);
            const r = await invokeCalleeValue(
              ctx, state, w.instr || instr, w.cb,
              D.concrete(undefined, undefined, w.loc || loc), [b[slot]], w.loc || loc
            );
            state = r.state;
          }
        } finally {
          b._activeSettling--;
        }
      }
      const pass = item.isReject ? b.passReject : b.passFulfil;
      for (let pi = 0; pi < pass.length; pi++) {
        const lk = b.key + '>' + pass[pi].key + ':' + slot + ':' + D.valueFingerprint(b[slot]);
        if (linked.has(lk)) continue;
        linked.add(lk);
        work.push({ box: pass[pi], isReject: item.isReject, val: b[slot] });
      }
    }
    return state;
  }

  // An `await` (which cannot be re-run on its own) read `box`. Remember
  // what it saw while the top-level job was being walked, so the driver
  // can tell whether a later settlement made that read stale.
  function promiseBoxFingerprint(box) {
    return (box.value ? D.valueFingerprint(box.value) : '-') + '/' +
      (box.rejected ? D.valueFingerprint(box.rejected) : '-');
  }

  function noteAwaitRead(ctx, box) {
    if (!ctx._inTopLevelWalk) return;
    if (!ctx._awaitReads) ctx._awaitReads = new Map();
    ctx._awaitReads.set(box, promiseBoxFingerprint(box));
  }

  // True when some promise box awaited during the top-level walk has
  // since been settled with more than that `await` saw.
  function hasStaleAwaitReads(ctx) {
    if (!ctx._awaitReads) return false;
    for (const [box, fp] of ctx._awaitReads) {
      if (promiseBoxFingerprint(box) !== fp) return true;
    }
    return false;
  }

  // Values the promise boxes keep alive (heap GC roots for the driver).
  function promiseBoxRoots(ctx) {
    const out = [];
    if (!ctx._promiseResolveBoxes) return out;
    for (const box of ctx._promiseResolveBoxes.values()) {
      if (box.value) out.push(box.value);
      if (box.rejected) out.push(box.rejected);
      for (const w of box.onFulfilled) if (w.cb) out.push(w.cb);
      for (const w of box.onRejected) if (w.cb) out.push(w.cb);
    }
    return out;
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
      if (ctx._hasRefinements) {
        let hasRp = !!(thisValue && thisValue.refinedProps);
        if (!hasRp && effArgsForCall) {
          for (let ai = 0; ai < effArgsForCall.length; ai++) {
            if (effArgsForCall[ai] && effArgsForCall[ai].refinedProps) { hasRp = true; break; }
          }
        }
        if (hasRp) ctx._mutCount = (ctx._mutCount || 0) + 1;
      }
      const a = ctx.assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'recursive call to `' + (calleeFn.name || calleeFn.id) +
          '` with the same argument fingerprint already on the call stack — return value conservatively inherits all argument labels',
        loc
      );
      const reached = collectReachableHeapTaint(state, thisValue ? [thisValue, ...effArgsForCall] : effArgsForCall);
      const recChain = [a.id, ...reached.chainIds];
      const recTaint = D.opaque(recChain, null, loc, reached.labels);
      let retSpec = calleeFn._returnSpec;
      if (retSpec === undefined) {
        retSpec = null;
        if (!calleeFn.isAsync && !calleeFn.isGenerator &&
            calleeFn.cfg && calleeFn.cfg.blocks &&
            Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
          const exitBid = calleeFn.cfg.exit;
          const defsByReg = new Map();
          const defCounts = new Map();
          const restReg = (typeof calleeFn.restParamIndex === 'number' && calleeFn.restParamIndex >= 0)
            ? calleeFn.params[calleeFn.restParamIndex] : null;
          let restMutated = false;
          const restMutOrEscapeBlocks = new Set();
          const restReadSites = [];
          for (const [bid, block] of calleeFn.cfg.blocks) {
            for (let ii = 0; ii < block.instructions.length; ii++) {
              const ins = block.instructions[ii];
              if (ins.dest != null) {
                defsByReg.set(ins.dest, { ins, bid, idx: ii });
                defCounts.set(ins.dest, (defCounts.get(ins.dest) || 0) + 1);
                if (restReg && ins.dest === restReg) restMutated = true;
              }
              if (restReg) {
                if ((ins.op === OP.SET_PROP || ins.op === OP.SET_INDEX ||
                     ins.op === OP.DELETE_PROP || ins.op === OP.DELETE_INDEX) &&
                    ins.object === restReg) {
                  restMutated = true;
                } else if (ins.op === OP.CALL || ins.op === OP.NEW || ins.op === OP.CONSTRUCT ||
                           ins.op === OP.SET_GLOBAL || ins.op === OP.STORE_CELL) {
                  const args = ins.args;
                  if (ins.callee === restReg || ins.thisArg === restReg || ins.value === restReg ||
                      (Array.isArray(args) && args.indexOf(restReg) !== -1)) {
                    restMutOrEscapeBlocks.add(bid);
                    restReadSites.push({ bid, idx: ii, isEscape: true });
                  }
                }
              }
            }
          }
          const evalConstPrim = (startReg) => {
            const unOps = [];
            const seenR = new Set();
            let cur = startReg;
            let base = null;
            let foundBase = false;
            while (cur != null && !seenR.has(cur)) {
              seenR.add(cur);
              if ((defCounts.get(cur) || 0) !== 1) return { ok: false };
              const d = defsByReg.get(cur);
              if (!d) return { ok: false };
              const ins = d.ins;
              if (ins.op === OP.CONST) {
                const v = ins.value;
                if (v === null || (typeof v !== 'object' && typeof v !== 'function')) {
                  base = v;
                  foundBase = true;
                  break;
                }
                return { ok: false };
              }
              if (ins.op === OP.COPY && ins.src != null) { cur = ins.src; continue; }
              if (ins.op === OP.UN_OP && ins.operand != null &&
                  (ins.operator === '!' || ins.operator === 'void' ||
                   ins.operator === '-' || ins.operator === '+' || ins.operator === '~')) {
                unOps.push(ins.operator);
                cur = ins.operand;
                continue;
              }
              return { ok: false };
            }
            if (!foundBase) return { ok: false };
            let outV = base;
            for (let ui = unOps.length - 1; ui >= 0; ui--) {
              const op = unOps[ui];
              if (op === '!') outV = !outV;
              else if (op === 'void') outV = undefined;
              else if (op === '-') outV = -outV;
              else if (op === '+') outV = +outV;
              else if (op === '~') outV = ~outV;
            }
            return { ok: true, value: outV };
          };
          const restCleanBefore = (targetBid, targetIdx) => {
            if (!restReg || restMutated) return false;
            if (restMutOrEscapeBlocks.size === 0) return true;
            for (let ri = 0; ri < restReadSites.length; ri++) {
              const rs = restReadSites[ri];
              if (rs.bid === targetBid && rs.idx < targetIdx) return false;
            }
            // BFS backwards from predecessors of targetBid to verify no escape
            // block can reach targetBid before targetIdx.
            const predsOf = new Map();
            for (const [bid, blk] of calleeFn.cfg.blocks) {
              const t = blk.terminator;
              if (!t) continue;
              const addE = (to) => {
                if (to == null) return;
                let arr = predsOf.get(to);
                if (!arr) { arr = []; predsOf.set(to, arr); }
                arr.push(bid);
              };
              if (t.op === OP.JUMP) addE(t.target);
              else if (t.op === OP.BRANCH) { addE(t.trueTarget); addE(t.falseTarget); }
              else if (t.op === OP.SWITCH) {
                for (let ci = 0; ci < (t.cases || []).length; ci++) addE(t.cases[ci].target);
                addE(t.defaultTarget);
              }
            }
            const seen = new Set([targetBid]);
            const queue = (predsOf.get(targetBid) || []).slice();
            for (let qi = 0; qi < queue.length; qi++) {
              const pb = queue[qi];
              if (seen.has(pb)) continue;
              seen.add(pb);
              if (restMutOrEscapeBlocks.has(pb)) return false;
              const pps = predsOf.get(pb);
              if (pps) {
                for (let pi = 0; pi < pps.length; pi++) queue.push(pps[pi]);
              }
            }
            return true;
          };
          const items = [];
          const seenKeys = new Set();
          let hasReturn = false;
          let ok = true;
          for (const [bid, block] of calleeFn.cfg.blocks) {
            if (bid === exitBid) continue;
            const term = block.terminator;
            if (!term) continue;
            if (term.op === OP.RETURN) {
              hasReturn = true;
              if (term.value == null) {
                const k = 'c:undefined:undefined';
                if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'const', value: undefined }); }
                continue;
              }
              let cur = term.value;
              const seenCopy = new Set();
              while (cur != null && !seenCopy.has(cur)) {
                seenCopy.add(cur);
                const d = defsByReg.get(cur);
                if (d && (defCounts.get(cur) || 0) === 1 && d.ins.op === OP.COPY && d.ins.src != null) {
                  cur = d.ins.src;
                  continue;
                }
                break;
              }
              const pIdx = calleeFn.params.indexOf(cur);
              if (pIdx >= 0 && pIdx !== calleeFn.restParamIndex && (defCounts.get(cur) || 0) === 0) {
                const k = 'p:' + pIdx;
                if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'param', index: pIdx }); }
                continue;
              }
              const cp = evalConstPrim(cur);
              if (cp.ok) {
                const k = 'c:' + typeof cp.value + ':' + String(cp.value);
                if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'const', value: cp.value }); }
                continue;
              }
              const d = defsByReg.get(cur);
              if (restReg && d && (defCounts.get(cur) || 0) === 1 &&
                  d.ins.op === OP.GET_INDEX && d.ins.object === restReg) {
                const kc = evalConstPrim(d.ins.key);
                if (kc.ok && typeof kc.value === 'number' && Number.isInteger(kc.value) && kc.value >= 0 &&
                    restCleanBefore(d.bid, d.idx)) {
                  const fullIdx = calleeFn.restParamIndex + kc.value;
                  const k = 'p:' + fullIdx;
                  if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'param', index: fullIdx }); }
                  continue;
                }
              }
              ok = false;
              break;
            } else if ((term.op === OP.JUMP && term.target === exitBid) ||
                       (term.op === OP.BRANCH && (term.trueTarget === exitBid || term.falseTarget === exitBid))) {
              hasReturn = true;
              const k = 'c:undefined:undefined';
              if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'const', value: undefined }); }
            }
          }
          if (ok && hasReturn && items.length > 0 &&
              (items.some(it => it.kind === 'param') ||
               items.every(it => it.kind === 'const' && it.value === undefined))) {
            retSpec = items;
          }
        }
        calleeFn._returnSpec = retSpec;
      }
      const rootRecFrame = existingRecRoot;
      let rf = null;
      let cutoffSummary = null;
      if (enclosingSccHead) {
        rf = resolveEffectiveHeadRf(enclosingSccHead);
        cutoffSummary = (rf && rf.sccSummaries) ? (rf.sccSummaries.get(recMemberKey) || null) : null;
      } else if (rootRecFrame && rootRecFrame.recFixpoint) {
        const mutualHead = findMutualRecHeadForCutoff(state.callStack, rootRecFrame);
        if (mutualHead && mutualHead !== rootRecFrame.recFixpoint) {
          const rootMKey = rootRecFrame.funcId + '|' + (rootRecFrame.argFnKey || '');
          rf = delegateSccMember(mutualHead, rootRecFrame.recFixpoint, rootMKey, ctx.typeDB);
          cutoffSummary = (rf && rf.sccSummaries) ? (rf.sccSummaries.get(rootMKey) || null) : null;
        } else {
          rf = resolveEffectiveHeadRf(rootRecFrame.recFixpoint);
          cutoffSummary = (rf && rf !== rootRecFrame.recFixpoint)
            ? ((rf.sccSummaries && rf.sccSummaries.get(rootRecFrame.recFixpoint.delegatedMemberKey)) || null)
            : (rf ? rf.summary : null);
        }
      }
      if (rf) {
        rf.cutoffHit = true;
        rf.cutoffCount++;
      }
      const cutoffNeedsUnderApprox = !!(rf && (rf.pass === 1 || (rf.pass < 6 && !cutoffSummary)));
      const hasRetSpec = !!(retSpec && retSpec.length > 0);
      let recRet = recTaint;
      if (hasRetSpec) {
        const retParts = [];
        for (let ri = 0; ri < retSpec.length; ri++) {
          const it = retSpec[ri];
          if (it.kind === 'param') {
            const av = (effArgsForCall && it.index < effArgsForCall.length)
              ? effArgsForCall[it.index]
              : D.concrete(undefined, undefined, loc);
            if (av && av.kind !== D.V.BOTTOM) retParts.push(av);
          } else {
            retParts.push(D.concrete(it.value, it.value === null ? 'null' : typeof it.value, loc));
          }
        }
        if (retParts.length > 0) recRet = D.joinMany(retParts, ctx.typeDB);
      } else if (cutoffNeedsUnderApprox) {
        rf.cutoffUsedRet = true;
        recRet = D.bottom();
      } else if (rf && rf.pass >= 2 && rf.pass < 6 && cutoffSummary) {
        if (cutoffSummary.ret && cutoffSummary.ret.kind !== D.V.BOTTOM) {
          const mat = materializeRecSummaryVal(state, cutoffSummary.ret, cutoffSummary.cells, recChain, reached.labels);
          state = mat.state;
          recRet = mat.value;
        } else if (!cutoffSummary.hadNormalReturn) {
          recRet = D.bottom();
        }
      }
      // Soundly over-approximate mutations to freshly allocated empty Array/Object
      // output accumulators passed into a truncated recursive call (e.g.
      // recursive-descent parsers `blockTokens(src, [])` pushing into `outArr`,
      // or deep-clone/extend helpers `extend({}, src)`).
      const recEff = effectSummaryOf(ctx, calleeFn);
      if (recEff && recEff.mutatesHeap && argObjIds.size > 0) {
        const applyEmptyAccWrite = (oid, writeVal, writeKeyVal, protoMut, symMut) => {
          if (typeof oid === 'string' && oid.startsWith('builtin:')) return false;
          const c = D.overlayGet(state.heap, oid);
          if (!c || c.frozen) return false;
          const applyProtoDelta = (cellIn) => {
            if (!protoMut) return cellIn;
            const pSet = new Set(D.cellProtos(cellIn));
            if (pSet.size === 0 && !cellIn.nullProto) {
              pSet.add(cellIn.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
            }
            for (const pid of protoMut.protoIds) pSet.add(pid);
            const nextObj = Object.assign({}, cellIn);
            const nextUnknown = !!(cellIn.protoUnknown || protoMut.protoUnknown);
            D.applyProtoSet(nextObj, pSet, nextUnknown);
            const unbounded = !!(
              (cellIn.protoUnknown && !D.cellMeta(cellIn, 'protoOpaque')) ||
              protoMut.protoUnbounded ||
              (protoMut.protoUnknown && !(protoMut.protoOpaque && protoMut.protoOpaque.kind !== D.V.BOTTOM))
            );
            if (unbounded && nextObj.meta && Object.prototype.hasOwnProperty.call(nextObj.meta, 'protoOpaque')) {
              const nm = Object.assign(Object.create(null), nextObj.meta);
              delete nm.protoOpaque;
              if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
              else delete nextObj.meta;
            }
            let resC = Object.freeze(nextObj);
            if (!unbounded && protoMut.protoOpaque && protoMut.protoOpaque.kind !== D.V.BOTTOM) {
              const prevPO = D.cellMeta(resC, 'protoOpaque');
              const nextPO = prevPO ? D.join(prevPO, protoMut.protoOpaque, ctx.typeDB) : protoMut.protoOpaque;
              resC = D.cellWithMeta(resC, 'protoOpaque', nextPO);
            }
            return resC;
          };
          const applySymDelta = (cellIn) => {
            if (!symMut) return cellIn;
            let resC = cellIn;
            if (symMut.syms && symMut.syms.size > 0) {
              for (const [sk, sv] of symMut.syms) {
                if (!sv || sv.kind === D.V.BOTTOM) continue;
                const prevSv = resC.symbols && Object.prototype.hasOwnProperty.call(resC.symbols, sk)
                  ? resC.symbols[sk] : undefined;
                const nextSv = prevSv ? D.join(prevSv, sv, ctx.typeDB) : sv;
                resC = D.cellWithMap(resC, 'symbols', sk, nextSv);
              }
            }
            if (symMut.anySymbol && symMut.anySymbol.kind !== D.V.BOTTOM) {
              const prevAs = D.cellMeta(resC, 'anySymbol');
              resC = D.cellWithMeta(resC, 'anySymbol', prevAs ? D.join(prevAs, symMut.anySymbol, ctx.typeDB) : symMut.anySymbol);
            }
            return resC;
          };
          if (c.kind === 'Array') {
            const lv = c.fields && c.fields.length;
            if (!(lv && lv.kind === D.V.CONCRETE && lv.value === 0)) return false;
            if (!writeVal && !protoMut && !symMut) return true;
            let nc = c;
            if (writeVal) {
              const prevAny = D.cellMeta(nc, 'any');
              const nextAny = prevAny ? D.join(prevAny, writeVal, ctx.typeDB) : writeVal;
              nc = D.cellWithMeta(nc, 'any', nextAny);
              nc = D.cellWithMeta(nc, 'widened', D.concrete(true, 'boolean', loc));
              nc = D.cellWithMap(nc, 'fields', 'length', D.interval(0, Infinity, loc, undefined, true));
              const keyMayBeNonIdx = !writeKeyVal || !D.disjunctVariants(writeKeyVal).every(kv => {
                if (!kv || kv.kind === D.V.BOTTOM) return true;
                if (kv.kind === D.V.INTERVAL) return true;
                if (kv.kind === D.V.CONCRETE) return typeof kv.value === 'number' || (typeof kv.value === 'string' && /^(?:0|[1-9]\d*)$/.test(kv.value) && Number(kv.value) < 4294967295);
                if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) return kv.values.every(x => typeof x === 'number' || (typeof x === 'string' && /^(?:0|[1-9]\d*)$/.test(x) && Number(x) < 4294967295));
                if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
                return false;
              });
              if (keyMayBeNonIdx) {
                const prevCw = D.cellMeta(nc, 'computedWrite');
                nc = D.cellWithMeta(nc, 'computedWrite', prevCw ? D.join(prevCw, writeVal, ctx.typeDB) : writeVal);
                const keyMeta = D.coercePropertyKeyForMeta(writeKeyVal, loc, ctx.typeDB);
                const prevCwKey = D.cellMeta(nc, 'computedWriteKey');
                nc = D.cellWithMeta(nc, 'computedWriteKey', prevCw ? (prevCwKey ? D.join(prevCwKey, keyMeta, ctx.typeDB) : D.opaque([], 'String', loc)) : keyMeta);
              }
            }
            nc = applySymDelta(applyProtoDelta(nc));
            state = D.withHeap(state, D.overlaySet(state.heap, oid, nc));
            return true;
          }
          if ((c.kind === 'Object' || c.kind === 'object') &&
              c.fields && Object.keys(c.fields).length === 0 &&
              !D.cellMeta(c, 'computedWrite')) {
            if (!writeVal && !protoMut && !symMut) return true;
            let nc = c;
            if (writeVal) {
              nc = D.cellWithMeta(nc, 'computedWrite', writeVal);
              if (writeKeyVal && writeKeyVal.kind !== D.V.BOTTOM) {
                nc = D.cellWithMeta(nc, 'computedWriteKey', D.coercePropertyKeyForMeta(writeKeyVal, loc, ctx.typeDB));
              }
            }
            nc = applySymDelta(applyProtoDelta(nc));
            state = D.withHeap(state, D.overlaySet(state.heap, oid, nc));
            return true;
          }
          return false;
        };
        const forEachMutableArgOid = (cb) => {
          const seenMutable = new Set();
          const visit = (pi, argVal) => {
            if (!argVal || argVal.kind === D.V.BOTTOM) return;
            if (pi >= 0 && !canParamBeMutatedAtCall(ctx, state, calleeFn, calleeVariant, pi, effArgsForCall)) return;
            const variants = D.disjunctVariants(argVal);
            for (let vi = 0; vi < variants.length; vi++) {
              const vv = variants[vi];
              if (!vv || vv.kind !== D.V.OBJECT || !vv.objId || seenMutable.has(vv.objId)) continue;
              const oid = vv.objId;
              if (typeof oid === 'string' && oid.startsWith('builtin:')) continue;
              seenMutable.add(oid);
              if (cb(pi, oid) === false) return;
            }
          };
          if (thisValue) visit(-1, thisValue);
          if (effArgsForCall) {
            for (let ai = 0; ai < effArgsForCall.length; ai++) visit(ai, effArgsForCall[ai]);
          }
        };
        if (cutoffNeedsUnderApprox) {
          forEachMutableArgOid((pi, oid) => {
            if (applyEmptyAccWrite(oid, null, null, null, null)) { rf.cutoffUsedArgObj = true; return false; }
          });
        } else if (rf && rf.pass >= 2 && rf.pass < 6 && cutoffSummary) {
          forEachMutableArgOid((pi, oid) => {
            const c = D.overlayGet(state.heap, oid);
            if (!c || c.frozen) return;
            const isEmptyArr = c.kind === 'Array' && c.fields && c.fields.length &&
              c.fields.length.kind === D.V.CONCRETE && c.fields.length.value === 0;
            const isEmptyObj = (c.kind === 'Object' || c.kind === 'object') &&
              c.fields && Object.keys(c.fields).length === 0 &&
              !D.cellMeta(c, 'computedWrite');
            if (!isEmptyArr && !isEmptyObj) return;
            const seenKinds = cutoffSummary.seenArgKinds && cutoffSummary.seenArgKinds.get(pi);
            const normKind = c.kind === 'object' ? 'Object' : c.kind;
            const pm = cutoffSummary.argProtoMutated ? cutoffSummary.argProtoMutated.get(pi) : null;
            let matPm = pm;
            if (pm && !pm.protoUnbounded && pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM) {
              const matPO = materializeRecSummaryVal(state, pm.protoOpaque, cutoffSummary.cells, recChain, reached.labels);
              state = matPO.state;
              matPm = { protoIds: pm.protoIds, protoUnknown: pm.protoUnknown, protoUnbounded: false, protoOpaque: matPO.value };
            }
            const sm = cutoffSummary.argSymMutated ? cutoffSummary.argSymMutated.get(pi) : null;
            let matSm = null;
            if (sm && ((sm.syms && sm.syms.size > 0) || (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM))) {
              const matSyms = new Map();
              if (sm.syms) {
                for (const [sk, sv] of sm.syms) {
                  if (!sv || sv.kind === D.V.BOTTOM) continue;
                  const ms = materializeRecSummaryVal(state, sv, cutoffSummary.cells, recChain, reached.labels);
                  state = ms.state;
                  matSyms.set(sk, ms.value);
                }
              }
              let matAnySym = null;
              if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
                const ma = materializeRecSummaryVal(state, sm.anySymbol, cutoffSummary.cells, recChain, reached.labels);
                state = ma.state;
                matAnySym = ma.value;
              }
              matSm = { syms: matSyms, anySymbol: matAnySym };
            }
            if (!seenKinds || !seenKinds.has(normKind)) {
              if (rf.pass < 5) {
                rf.unseenArgKindHit = true;
              } else {
                applyEmptyAccWrite(oid, recTaint, null, matPm, matSm);
              }
            } else if ((cutoffSummary.argWrites && cutoffSummary.argWrites.has(pi)) || matPm || matSm) {
              let matVal = null;
              let wk = null;
              if (cutoffSummary.argWrites && cutoffSummary.argWrites.has(pi)) {
                const matW = materializeRecSummaryVal(state, cutoffSummary.argWrites.get(pi), cutoffSummary.cells, recChain, reached.labels);
                state = matW.state;
                matVal = matW.value;
                wk = cutoffSummary.argWriteKeys ? cutoffSummary.argWriteKeys.get(pi) : null;
              }
              applyEmptyAccWrite(oid, matVal, wk || null, matPm, matSm);
            }
          });
        } else {
          forEachMutableArgOid((pi, oid) => {
            applyEmptyAccWrite(oid, recTaint, null, null, null);
          });
        }
      }
      state = markMayThrow(state);
      return { state, value: recRet };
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
    if (cacheAllowed && !dynIdxBypassCache) {
      if (trackMiss && calleeFn._summaryCache.size === 0) missReason = 'cold';
      let lastGuardReason = 'mutCountDiff';
      let lastGuardDetail = null;
      const mutCountOk = (e) => {
        if (e.requiredMutCount != null && e.requiredMutCount !== preEp.mutCount) {
          if (trackMiss) {
            lastGuardReason = 'mutCountDiff';
            if (needGuardDetail) lastGuardDetail = 'mutCount:' + e.requiredMutCount + '->' + preEp.mutCount;
          }
          return false;
        }
        if (e.deadGcObjIds && e.deadGcObjIds.length > 0) {
          for (let di = 0; di < e.deadGcObjIds.length; di++) {
            if (!isObjIdDeadGarbage(ctx, state, e.deadGcObjIds[di], null)) {
              if (trackMiss) {
                lastGuardReason = 'deadGcDiff';
                if (needGuardDetail) lastGuardDetail = 'deadGc:' + e.deadGcObjIds[di];
              }
              return false;
            }
          }
        }
        if (e.stackAllocChecks && e.stackAllocChecks.length > 0) {
          const cs = state.callStack;
          for (let si = 0; si < e.stackAllocChecks.length; si += 2) {
            const bid = e.stackAllocChecks[si];
            const wantMask = e.stackAllocChecks[si + 1];
            const curMask = stackAllocMask(cs, bid);
            if (curMask !== wantMask) {
              if (trackMiss) {
                lastGuardReason = 'stackAllocDiff';
                if (needGuardDetail) lastGuardDetail = 'stackAlloc:' + bid + '(' + wantMask + '->' + curMask + ')';
              }
              return false;
            }
          }
        }
        return true;
      };
      let lastDynFailDetail = null;
      const dynIdxSafeHit = (e) => {
        if (!entryDynCellChecks) return true;
        if (!e || e.readLogFullScan) {
          if (needDynDetail) lastDynFailDetail = 'readLogFullScan';
          return false;
        }
        if (e.isPureHit) return true;
        const rks = e.readKeysSet;
        if (!rks) {
          if (needDynDetail) lastDynFailDetail = 'noReadKeysSet';
          return false;
        }
        for (let ci = 0; ci < entryDynCellChecks.length; ci++) {
          const chk = entryDynCellChecks[ci];
          if (!rks.has(chk.cid)) continue;
          if (chk.prop !== null && e.fieldReadSnap && e.fieldReadSnap.length > 0) {
            let inFull = false;
            if (e.readSnap) {
              for (let si = 0; si < e.readSnap.length; si += 2) {
                if (e.readSnap[si] === chk.cid) { inFull = true; break; }
              }
            }
            if (!inFull) {
              let propTouched = false;
              let foundInField = false;
              for (let fi = 0; fi < e.fieldReadSnap.length; fi += 3) {
                if (e.fieldReadSnap[fi] === chk.cid) {
                  foundInField = true;
                  if (e.fieldReadSnap[fi + 2].indexOf(chk.prop) !== -1) propTouched = true;
                  break;
                }
              }
              if (foundInField && !propTouched) continue;
            }
          }
          if (needDynDetail) lastDynFailDetail = 'cell:' + chk.cid + (chk.prop != null ? '.' + chk.prop : '');
          return false;
        }
        return true;
      };
      const matchMapSlot = (slot, pred) => {
        if (!slot) return null;
        if (Array.isArray(slot)) {
          for (let bi = slot.length - 1; bi >= 0; bi--) {
            if (pred(slot[bi])) return slot[bi];
          }
          return null;
        }
        return pred(slot) ? slot : null;
      };
      if (pureCacheKey) {
        const hit = matchMapSlot(calleeFn._summaryCache.get(pureCacheKey),
          (e) => mutCountOk(e) && dynIdxSafeHit(e) && matchSlotReadSnap(e.slotReadSnap));
        if (hit) {
          calleeResult = hit;
          cacheHit = true;
          hitKind = 'pure';
        } else if (pureAnyPathKey) {
          const apHit = matchMapSlot(calleeFn._summaryCache.get(pureAnyPathKey),
            (e) => mutCountOk(e) && dynIdxSafeHit(e) && pathProjOk(e) && matchSlotReadSnap(e.slotReadSnap));
          if (apHit) {
            calleeResult = apHit;
            cacheHit = true;
            hitKind = 'pureAnyPath';
          }
        }
      }
      if (!cacheHit) {
        const bHit = matchMapSlot(calleeFn._summaryCache.get(baseCacheKey),
          (e) => mutCountOk(e) && dynIdxSafeHit(e) && matchSlotReadSnap(e.slotReadSnap));
        if (bHit) {
          calleeResult = bHit;
          cacheHit = true;
          hitKind = 'exactBase';
        } else {
          const sHit = matchMapSlot(calleeFn._summaryCache.get(siteCacheKey),
            (e) => mutCountOk(e) && dynIdxSafeHit(e) && exactFlowOk(e) && matchSlotReadSnap(e.slotReadSnap, !!e.exactFlowOnly));
          if (sHit) {
            calleeResult = sHit;
            cacheHit = true;
            hitKind = 'exactSite';
          }
        }
      }
      if (!cacheHit) {
        // Read-footprint summary lookup: match across unrelated heap and
        // live-slot mutations whenever every heap cell and enclosing live slot
        // actually read (or written) by the cached walk matches in the current
        // pre-call state.
        let heapLookupCache = null;
        const readCellCached = (k) => {
          if (heapLookupCache) {
            const hit = heapLookupCache.get(k);
            if (hit !== undefined) return hit === null ? undefined : hit;
            const c = D.overlayGetRaw(rawPreCallHeap, k);
            heapLookupCache.set(k, c === undefined ? null : c);
            return c;
          }
          return D.overlayGetRaw(rawPreCallHeap, k);
        };
        const cellsFieldsFlowMetaEqual = (ca, cb, fieldNames) => {
          if (ca === cb) return true;
          if (!ca || !cb) return false;
          const fa = ca.fields;
          const fb = cb.fields;
          for (let i = 0; i < fieldNames.length; i++) {
            const f = fieldNames[i];
            const va = (fa && Object.prototype.hasOwnProperty.call(fa, f)) ? fa[f] : undefined;
            const vb = (fb && Object.prototype.hasOwnProperty.call(fb, f)) ? fb[f] : undefined;
            if (va === vb) continue;
            if (valueFlowMetaSig(va) !== valueFlowMetaSig(vb)) return false;
          }
          return true;
        };
        const recordGuardMiss = () => {
          missReason = lastGuardReason;
          if (needGuardDetail && !missDetail && lastGuardDetail) missDetail = lastGuardDetail;
        };
        const recordDynMiss = () => {
          missReason = 'dynIdxBypass';
          if (needDynDetail && !missDetail && lastDynFailDetail) missDetail = lastDynFailDetail;
        };
        const recordHeapMiss = (cid, curCell, cachedCell, fieldNames) => {
          missReason = 'heapCellDiff';
          if (needHeapDetail && !missDetail) {
            missDetail = describeCellDiffForProfile(cid, curCell, cachedCell, fieldNames);
          }
        };
        const matchEntrySnap = (entry, startIdx, checkProj) => {
          if (!mutCountOk(entry)) { if (trackMiss) recordGuardMiss(); return false; }
          if (!dynIdxSafeHit(entry)) { if (trackMiss) recordDynMiss(); return false; }
          if (!exactFlowOk(entry)) { if (trackMiss) missReason = 'flowMetaDiff'; return false; }
          if (checkProj && !pathProjOk(entry)) { if (trackMiss) missReason = 'pathProjDiff'; return false; }
          const checkFlow = !!entry.exactFlowOnly;
          const snap = entry.readSnap;
          const hotIdx = entry._hotIdx || 0;
          if (hotIdx >= startIdx && hotIdx < snap.length) {
            const hc = readCellCached(snap[hotIdx]);
            const hCached = snap[hotIdx + 1];
            if (hc !== hCached && (!D.cellsEquivalentForCache(hc, hCached) || (checkFlow && !cellsFlowMetaEqual(hc, hCached)))) {
              if (trackMiss) recordHeapMiss(snap[hotIdx], hc, hCached, null);
              return false;
            }
          }
          for (let si = startIdx; si < snap.length; si += 2) {
            if (si === hotIdx && hotIdx >= startIdx) continue;
            const curCell = readCellCached(snap[si]);
            const cachedCell = snap[si + 1];
            if (curCell !== cachedCell && (!D.cellsEquivalentForCache(curCell, cachedCell) || (checkFlow && !cellsFlowMetaEqual(curCell, cachedCell)))) {
              entry._hotIdx = si;
              if (trackMiss) recordHeapMiss(snap[si], curCell, cachedCell, null);
              return false;
            }
          }
          const fSnap = entry.fieldReadSnap;
          if (fSnap && fSnap.length > 0) {
            for (let fi = 0; fi < fSnap.length; fi += 3) {
              const curCell = readCellCached(fSnap[fi]);
              const cachedCell = fSnap[fi + 1];
              const fNames = fSnap[fi + 2];
              if (curCell !== cachedCell && (!D.cellsFieldsEquivForCache(curCell, cachedCell, fNames) || (checkFlow && !cellsFieldsFlowMetaEqual(curCell, cachedCell, fNames)))) {
                if (trackMiss) recordHeapMiss(fSnap[fi], curCell, cachedCell, fNames);
                return false;
              }
            }
          }
          if (!matchSlotReadSnap(entry.slotReadSnap, checkFlow)) {
            if (trackMiss) missReason = 'slotDiff';
            return false;
          }
          return true;
        };
        let lastPassFailDetail = null;
        const matchFpBucket = (targetMap, bKey, checkProj, extraOk) => {
          const bucket = targetMap.get(bKey);
          if (!bucket) return null;
          if (!heapLookupCache) heapLookupCache = new Map();
          if (bucket.byFirst) {
            for (const [firstId, fpMap] of bucket.byFirst) {
              const curCell = readCellCached(firstId);
              const list = fpMap.get(D.cellCacheFingerprint(curCell));
              if (!list) {
                if (trackMiss && !missReason) {
                  missReason = 'heapCellDiff';
                  if (needHeapDetail && !missDetail) {
                    const firstBucketList = fpMap.values().next().value;
                    const sampleEntry = Array.isArray(firstBucketList) && firstBucketList.length > 0 ? firstBucketList[firstBucketList.length - 1] : null;
                    let cachedFirst = undefined;
                    if (sampleEntry && sampleEntry.readSnap) {
                      for (let si = 0; si < sampleEntry.readSnap.length; si += 2) {
                        if (sampleEntry.readSnap[si] === firstId) { cachedFirst = sampleEntry.readSnap[si + 1]; break; }
                      }
                    }
                    missDetail = describeCellDiffForProfile(firstId, curCell, cachedFirst, null);
                  }
                }
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (extraOk && !extraOk(list[bi])) {
                  if (trackMiss && !missReason) {
                    missReason = 'passMetaDiff';
                    if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
                  }
                  continue;
                }
                if (matchEntrySnap(list[bi], 0, checkProj)) return list[bi];
              }
            }
          }
          if (bucket.byFirstField) {
            for (const fSlot of bucket.byFirstField.values()) {
              const curCell = readCellCached(fSlot.firstId);
              const list = fSlot.fpMap.get(D.cellFieldsCacheFingerprint(curCell, fSlot.fieldNames));
              if (!list) {
                if (trackMiss && !missReason) {
                  missReason = 'heapCellDiff';
                  if (needHeapDetail && !missDetail) {
                    const firstBucketList = fSlot.fpMap.values().next().value;
                    const sampleEntry = Array.isArray(firstBucketList) && firstBucketList.length > 0 ? firstBucketList[firstBucketList.length - 1] : null;
                    let cachedFirst = undefined;
                    if (sampleEntry && sampleEntry.fieldReadSnap) {
                      for (let fi = 0; fi < sampleEntry.fieldReadSnap.length; fi += 3) {
                        if (sampleEntry.fieldReadSnap[fi] === fSlot.firstId) { cachedFirst = sampleEntry.fieldReadSnap[fi + 1]; break; }
                      }
                    }
                    missDetail = describeCellDiffForProfile(fSlot.firstId, curCell, cachedFirst, fSlot.fieldNames);
                  }
                }
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (extraOk && !extraOk(list[bi])) {
                  if (trackMiss && !missReason) {
                    missReason = 'passMetaDiff';
                    if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
                  }
                  continue;
                }
                if (matchEntrySnap(list[bi], 0, checkProj)) return list[bi];
              }
            }
          }
          if (bucket.empty) {
            for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
              const e = bucket.empty[bi];
              if (extraOk && !extraOk(e)) {
                if (trackMiss && !missReason) {
                  missReason = 'passMetaDiff';
                  if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
                }
                continue;
              }
              if (!mutCountOk(e)) { if (trackMiss) recordGuardMiss(); continue; }
              if (!dynIdxSafeHit(e)) { if (trackMiss) recordDynMiss(); continue; }
              if (!exactFlowOk(e)) { if (trackMiss) missReason = 'flowMetaDiff'; continue; }
              if (checkProj && !pathProjOk(e)) { if (trackMiss) missReason = 'pathProjDiff'; continue; }
              if (!matchSlotReadSnap(e.slotReadSnap, !!e.exactFlowOnly)) { if (trackMiss) missReason = 'slotDiff'; continue; }
              return e;
            }
          }
          return null;
        };
        const fpHit = matchFpBucket(calleeFn._summaryCache, fpBaseKey, false) ||
          matchFpBucket(calleeFn._summaryCache, fpSiteKey, false) ||
          matchFpBucket(calleeFn._summaryCache, fpAnyPBaseKey, true) ||
          matchFpBucket(calleeFn._summaryCache, fpAnyPSiteKey, true);
        if (fpHit) {
          calleeResult = fpHit;
          cacheHit = true;
          hitKind = 'fp';
          isFpHit = true;
        }
        if (!cacheHit && calleeFn._hasStructCache) {
          const sc = getStructCanon();
          if (sc) {
            const matchStructList = (list, checkProj) => {
              if (!list) return null;
              if (!heapLookupCache) heapLookupCache = new Map();
              for (let bi = list.length - 1; bi >= 0; bi--) {
                const e = list[bi];
                if (!mutCountOk(e)) { if (trackMiss) recordGuardMiss(); continue; }
                if (!dynIdxSafeHit(e)) { if (trackMiss) recordDynMiss(); continue; }
                if (checkProj && !pathProjOk(e)) { if (trackMiss) missReason = 'pathProjDiff'; continue; }
                if (!e.canonCells || e.canonCells.length !== sc.canonCells.length) {
                  if (trackMiss && !missReason) missReason = 'structCellDiff';
                  continue;
                }
                let cellsOk = true;
                for (let ci = 0; ci < sc.canonCells.length; ci++) {
                  const ca = sc.canonCells[ci];
                  const cb = e.canonCells[ci];
                  if (ca !== cb && !D.cellsEquivalentForCache(ca, cb)) { cellsOk = false; break; }
                }
                if (!cellsOk) { if (trackMiss) missReason = 'structCellDiff'; continue; }
                const os = e.otherReadSnap;
                let otherOk = true;
                for (let si = 0; si < os.length; si += 2) {
                  const curC = readCellCached(os[si]);
                  const cabC = os[si + 1];
                  if (curC !== cabC && !D.cellsEquivalentForCache(curC, cabC)) {
                    otherOk = false;
                    if (trackMiss) recordHeapMiss(os[si], curC, cabC, null);
                    break;
                  }
                }
                if (!otherOk) continue;
                const ofs = e.otherFieldReadSnap;
                if (ofs && ofs.length > 0) {
                  let fieldOk = true;
                  for (let fi = 0; fi < ofs.length; fi += 3) {
                    const curC = readCellCached(ofs[fi]);
                    const cabC = ofs[fi + 1];
                    if (curC !== cabC && !D.cellsFieldsEquivForCache(curC, cabC, ofs[fi + 2])) {
                      fieldOk = false;
                      if (trackMiss) recordHeapMiss(ofs[fi], curC, cabC, ofs[fi + 2]);
                      break;
                    }
                  }
                  if (!fieldOk) continue;
                }
                if (!matchSlotReadSnap(e.slotReadSnap)) { if (trackMiss) missReason = 'slotDiff'; continue; }
                return e;
              }
              return null;
            };
            const stHit = matchStructList(calleeFn._summaryCache.get(sc.structKey), false) ||
              matchStructList(calleeFn._summaryCache.get(sc.structAnyPKey), true);
            if (stHit) {
              calleeResult = stHit;
              cacheHit = true;
              hitKind = 'struct';
              isFpHit = true;
              isStructHit = true;
            }
          }
        }
        const pickPureSlot = (map, pKey, pAnyKey, extraOk) => {
          if (pKey) {
            const pv = map.get(pKey);
            if (Array.isArray(pv)) {
              for (let bi = pv.length - 1; bi >= 0; bi--) {
                const e = pv[bi];
                if ((!extraOk || extraOk(e)) && mutCountOk(e) && dynIdxSafeHit(e) && matchSlotReadSnap(e.slotReadSnap)) return e;
              }
            } else if (pv && (!extraOk || extraOk(pv)) && mutCountOk(pv) && dynIdxSafeHit(pv) && matchSlotReadSnap(pv.slotReadSnap)) {
              return pv;
            }
          }
          if (pAnyKey) {
            const pav = map.get(pAnyKey);
            if (Array.isArray(pav)) {
              for (let bi = pav.length - 1; bi >= 0; bi--) {
                const e = pav[bi];
                if ((!extraOk || extraOk(e)) && mutCountOk(e) && dynIdxSafeHit(e) && pathProjOk(e) && matchSlotReadSnap(e.slotReadSnap)) return e;
              }
            } else if (pav && (!extraOk || extraOk(pav)) && mutCountOk(pav) && dynIdxSafeHit(pav) && pathProjOk(pav) && matchSlotReadSnap(pav.slotReadSnap)) {
              return pav;
            }
          }
          return null;
        };
        const tryAlphaLookup = (map, ac, extraOk) => {
          if (!ac) return null;
          let hit = null;
          let fp = false;
          if (ac.pureKey || ac.pureAnyPKey) {
            hit = pickPureSlot(map, ac.pureKey, ac.pureAnyPKey, extraOk);
          }
          if (!hit) {
            const afh = matchFpBucket(map, ac.fpBaseKey, false, extraOk) ||
              matchFpBucket(map, ac.fpSiteKey, false, extraOk) ||
              matchFpBucket(map, ac.fpAnyPBaseKey, true, extraOk) ||
              matchFpBucket(map, ac.fpAnyPSiteKey, true, extraOk);
            if (afh) { hit = afh; fp = true; }
          }
          return hit ? { entry: hit, isFp: fp, ac } : null;
        };
        const tryMaskedLookup = (map, extraOk) => {
          if (!canParamMask || !calleeFn._usedParamMasks || calleeFn._usedParamMasks.size === 0) return null;
          const siteSfx = '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
          for (const maskStr of calleeFn._usedParamMasks) {
            const mArgsFp = buildMaskedArgsFp(maskStr);
            const mEp = buildMaskedEpochKey(maskStr);
            const mPureKey = 'mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp;
            const mPureAnyPKey = 'mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp;
            const mpHit = pickPureSlot(map, mPureKey, mPureAnyPKey, extraOk);
            if (mpHit) return { entry: mpHit, isFp: false, isAlpha: false, ac: null };
            const mFpBase = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp;
            const mFpAnyP = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp;
            const mfh = matchFpBucket(map, mFpBase, false, extraOk) ||
              matchFpBucket(map, mFpBase + siteSfx, false, extraOk) ||
              matchFpBucket(map, mFpAnyP, true, extraOk) ||
              matchFpBucket(map, mFpAnyP + siteSfx, true, extraOk);
            if (mfh) return { entry: mfh, isFp: true, isAlpha: false, ac: null };
            if (calleeFn._hasAlphaCache) {
              const mac = buildAlphaCanonFor(maskStr, !extraArgsTag, mEp);
              const mah = tryAlphaLookup(map, mac, extraOk);
              if (mah) return { entry: mah.entry, isFp: mah.isFp, isAlpha: true, ac: mah.ac };
            }
          }
          return null;
        };
        if (!cacheHit && calleeFn._hasAlphaCache) {
          const ah = tryAlphaLookup(calleeFn._summaryCache, getAlphaCanon(), null);
          if (ah) {
            calleeResult = ah.entry;
            cacheHit = true;
            hitKind = ah.isFp ? 'alphaFp' : 'alphaPure';
            isFpHit = ah.isFp;
            isAlphaHit = true;
            hitAlphaCanon = ah.ac;
          }
        }
        if (!cacheHit && calleeFn._usedParamMasks && calleeFn._usedParamMasks.size > 0) {
          const mh = tryMaskedLookup(calleeFn._summaryCache, null);
          if (mh) {
            calleeResult = mh.entry;
            cacheHit = true;
            hitKind = mh.isAlpha ? 'maskedAlpha' : (mh.isFp ? 'maskedFp' : 'maskedPure');
            isFpHit = mh.isFp;
            isAlphaHit = mh.isAlpha;
            hitAlphaCanon = mh.ac;
          }
        }
        // Pass-scoped recursion cache: reuse summaries computed earlier in the
        // exact same active ancestor Tarski fixpoint pass(es), validated against
        // every ancestor frame whose funcId was invoked during the cached walk.
        if (!cacheHit && state.callStack && state.callStack.length > 0) {
          let activeRfSet = null;
          let curSiteCtxSuffix = null;
          let curAncPass1Cutoff = null;
          const curTopInLoop = !!(state.callStack[state.callStack.length - 1] &&
            state.callStack[state.callStack.length - 1].inLoop);
          const findLiveRf = (h) => {
            for (let ai = 0; ai < state.callStack.length; ai++) {
              const af = state.callStack[ai];
              if (!af || !af.recFixpoint) continue;
              if (af.funcId === h.funcId && (af.argFnKey || '') === h.argFnKey) {
                return af.recFixpoint;
              }
            }
            return null;
          };
          const passMetaOk = (entry) => {
            const pm = entry && entry.passMeta;
            if (!pm) { if (needPassDetail) lastPassFailDetail = 'noPassMeta'; return false; }
            if (pm.topInLoop !== curTopInLoop) {
              if (needPassDetail) lastPassFailDetail = 'topInLoop:' + pm.topInLoop + '->' + curTopInLoop;
              return false;
            }
            if (pm.ancPass1Cutoff) {
              if (curAncPass1Cutoff === null) {
                curAncPass1Cutoff = false;
                for (let ci = 0; ci < state.callStack.length; ci++) {
                  const fr = state.callStack[ci];
                  if (fr && fr.recFixpoint && fr.recFixpoint.pass === 1 && fr.recFixpoint.cutoffHit &&
                      (fr.recFixpoint.cutoffUsedRet || fr.recFixpoint.cutoffUsedArgObj)) {
                    curAncPass1Cutoff = true;
                    break;
                  }
                }
              }
              if (!curAncPass1Cutoff) {
                if (needPassDetail) lastPassFailDetail = 'ancPass1Cutoff';
                return false;
              }
            }
            for (let hi = 0; hi < pm.hitList.length; hi++) {
              const h = pm.hitList[hi];
              const liveRf = findLiveRf(h);
              if (!liveRf || liveRf.pass !== h.pass || liveRf.summary !== h.summary ||
                  (liveRf.sccSummaries || null) !== (h.sccSummaries || null) ||
                  (liveRf.sccMembers ? liveRf.sccMembers.size : 0) !== (h.sccMemberCount || 0)) {
                if (needPassDetail) lastPassFailDetail = 'hitList:' + h.funcId + '(p' + h.pass + ')';
                return false;
              }
            }
            if (pm.siteCtxSuffix !== null) {
              if (curSiteCtxSuffix === null) curSiteCtxSuffix = siteContextSuffix(state, true);
              if (pm.siteCtxSuffix !== curSiteCtxSuffix) {
                if (needPassDetail) lastPassFailDetail = 'siteCtxSuffix';
                return false;
              }
            }
            if (pm.forInKey !== activeForInKey) {
              if (needPassDetail) lastPassFailDetail = 'forInKey:' + String(pm.forInKey) + '->' + String(activeForInKey);
              return false;
            }
            if (pm.calledFns && pm.calledFns.size > 0) {
              const rhSet = entry.rootHeapUsedFns;
              for (const [fid, reqSigs] of pm.ancFrameSigs) {
                const incRh = !!(rhSet && rhSet.has(fid));
                let idx = 0;
                for (let si = 0; si < state.callStack.length; si++) {
                  const sf = state.callStack[si];
                  if (sf && sf.funcId === fid) {
                    if (idx >= reqSigs.length || recFrameSig(ctx, sf, incRh) !== reqSigs[idx]) {
                      if (needPassDetail) lastPassFailDetail = 'ancFrameSig:' + fid;
                      return false;
                    }
                    idx++;
                  }
                }
                if (idx !== reqSigs.length) {
                  if (needPassDetail) lastPassFailDetail = 'ancFrameCount:' + fid;
                  return false;
                }
              }
              for (let si = 0; si < state.callStack.length; si++) {
                const sf = state.callStack[si];
                if (sf && pm.calledFns.has(sf.funcId) && !pm.ancFrameSigs.has(sf.funcId)) {
                  if (needPassDetail) lastPassFailDetail = 'extraAnc:' + sf.funcId;
                  return false;
                }
              }
            }
            return true;
          };
          const pickPassSlot = (val, checkProj) => {
            if (!val) return null;
            if (Array.isArray(val)) {
              for (let bi = val.length - 1; bi >= 0; bi--) {
                const e = val[bi];
                if (!passMetaOk(e)) {
                  if (trackMiss && !missReason) {
                    missReason = 'passMetaDiff';
                    if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
                  }
                  continue;
                }
                if (mutCountOk(e) && dynIdxSafeHit(e) && exactFlowOk(e) && (!checkProj || pathProjOk(e)) && matchSlotReadSnap(e.slotReadSnap, !!e.exactFlowOnly)) return e;
              }
              return null;
            }
            if (!passMetaOk(val)) {
              if (trackMiss && !missReason) {
                missReason = 'passMetaDiff';
                if (needPassDetail && !missDetail && lastPassFailDetail) missDetail = lastPassFailDetail;
              }
              return null;
            }
            return (mutCountOk(val) && dynIdxSafeHit(val) && exactFlowOk(val) && (!checkProj || pathProjOk(val)) && matchSlotReadSnap(val.slotReadSnap, !!val.exactFlowOnly)) ? val : null;
          };
          for (let ci = state.callStack.length - 1; ci >= 0 && !cacheHit; ci--) {
            const rf = state.callStack[ci] && state.callStack[ci].recFixpoint;
            if (!rf || !rf.passCache || rf.passCache.size === 0) continue;
            const pcMap = rf.passCache.get(calleeFn.id);
            if (!pcMap || pcMap.size === 0) continue;
            if (!activeRfSet) {
              activeRfSet = new Set();
              for (let ai = 0; ai < state.callStack.length; ai++) {
                const arf = state.callStack[ai] && state.callStack[ai].recFixpoint;
                if (arf) activeRfSet.add(arf);
              }
            }
            if (trackMiss && missReason === 'cold') missReason = null;
            let pcHit = null;
            let pcKind = null;
            let pcFp = false;
            let pcAlpha = false;
            let pcAc = null;
            if (pureCacheKey) {
              pcHit = pickPassSlot(pcMap.get(pureCacheKey), false) ||
                (pureAnyPathKey ? pickPassSlot(pcMap.get(pureAnyPathKey), true) : null);
              if (pcHit) pcKind = 'passCache:pure';
            }
            if (!pcHit) {
              pcHit = pickPassSlot(pcMap.get(baseCacheKey), false) ||
                pickPassSlot(pcMap.get(siteCacheKey), false);
              if (pcHit) pcKind = 'passCache:exact';
            }
            if (!pcHit) {
              const fh = matchFpBucket(pcMap, fpBaseKey, false, passMetaOk) ||
                matchFpBucket(pcMap, fpSiteKey, false, passMetaOk) ||
                matchFpBucket(pcMap, fpAnyPBaseKey, true, passMetaOk) ||
                matchFpBucket(pcMap, fpAnyPSiteKey, true, passMetaOk);
              if (fh) { pcHit = fh; pcFp = true; pcKind = 'passCache:fp'; }
            }
            if (!pcHit && calleeFn._hasAlphaCache) {
              const ah = tryAlphaLookup(pcMap, getAlphaCanon(), passMetaOk);
              if (ah) { pcHit = ah.entry; pcFp = ah.isFp; pcAlpha = true; pcAc = ah.ac; pcKind = 'passCache:alpha'; }
            }
            if (!pcHit && calleeFn._usedParamMasks && calleeFn._usedParamMasks.size > 0) {
              const mh = tryMaskedLookup(pcMap, passMetaOk);
              if (mh) { pcHit = mh.entry; pcFp = mh.isFp; pcAlpha = mh.isAlpha; pcAc = mh.ac; pcKind = mh.isAlpha ? 'passCache:maskedAlpha' : 'passCache:masked'; }
            }
            if (pcHit) {
              calleeResult = pcHit;
              cacheHit = true;
              hitKind = pcKind;
              isFpHit = pcFp;
              isAlphaHit = pcAlpha;
              hitAlphaCanon = pcAc;
              const hitList = pcHit.passMeta.hitList;
              for (let hi = 0; hi < hitList.length; hi++) {
                const h = hitList[hi];
                const liveRf = findLiveRf(h);
                if (!liveRf) continue;
                if (h.cutoffInc) {
                  liveRf.cutoffCount++;
                  if (h.flags) {
                    if (h.flags.hit) liveRf.cutoffHit = true;
                    if (h.flags.usedRet) liveRf.cutoffUsedRet = true;
                    if (h.flags.usedArgObj) liveRf.cutoffUsedArgObj = true;
                    if (h.flags.unseenKind) liveRf.unseenArgKindHit = true;
                    if (h.flags.sccMemberAdded) liveRf.sccMemberAddedThisPass = true;
                  }
                }
                if (h.obsInc && (h.obsSnap || h.sccObsSnap)) {
                  if (liveRf !== h.rf) {
                    if (h.obsSnap) mergeRecPassObs(liveRf.obs, h.obsSnap, ctx.typeDB);
                    if (h.sccObsSnap) {
                      for (const [mk, mSnap] of h.sccObsSnap) {
                        mergeRecPassObs(getOrCreateSccObs(liveRf, mk), mSnap, ctx.typeDB);
                      }
                    }
                  }
                  liveRf.obsCount = (liveRf.obsCount || 0) + 1;
                }
              }
            }
          }
        }
      }
      if (!cacheHit && trackMiss && !missReason) missReason = 'argsOrPathMiss';
    } else if (trackMiss) {
      missReason = !cacheAllowed ? 'ineligible' : 'dynIdxBypass';
      if (missReason === 'dynIdxBypass' && dynIdxBypassDetail) missDetail = dynIdxBypassDetail;
    }
    if (ctx && ctx.profiler) {
      if (cacheHit) profilerRecordSummaryHit(ctx.profiler, calleeFn, hitKind);
      else profilerRecordSummaryMiss(ctx.profiler, calleeFn, missReason, { argsFp: cacheArgsFp, epochKey, pathKey, siteId: instr._id }, missDetail);
    }
    if (cacheHit) {
      if (isAlphaHit && hitAlphaCanon && calleeResult &&
          (calleeResult.alphaRetRenamed || calleeResult.alphaSplitRenamed || calleeResult.alphaPatchRenamed)) {
        const revMap = new Map();
        for (let ai = 0; ai < hitAlphaCanon.idxToSym.length; ai++) {
          revMap.set('$ALPHA_' + ai + '$', hitAlphaCanon.idxToSym[ai]);
        }
        const nextRet = calleeResult.alphaRetRenamed
          ? renameValFormulas(calleeResult.returnValue, revMap)
          : calleeResult.returnValue;
        const nextWP = calleeResult.alphaPatchRenamed
          ? renamePatchFormulas(calleeResult.writtenPatch, revMap)
          : calleeResult.writtenPatch;
        const nextWFP = calleeResult.alphaPatchRenamed
          ? renameFieldPatchFormulas(calleeResult.writtenFieldPatch, revMap)
          : calleeResult.writtenFieldPatch;
        let nextSplits = calleeResult.splitSummaries;
        if ((calleeResult.alphaSplitRenamed || calleeResult.alphaPatchRenamed) && Array.isArray(calleeResult.splitSummaries)) {
          nextSplits = calleeResult.splitSummaries.map((sb) => {
            let nextPn = sb.paramNarrowings;
            if (calleeResult.alphaSplitRenamed && Array.isArray(sb.paramNarrowings)) {
              nextPn = sb.paramNarrowings.map(pn => ({ pi: pn.pi, val: renameValFormulas(pn.val, revMap) }));
            }
            return Object.assign({}, sb, {
              value: calleeResult.alphaSplitRenamed ? renameValFormulas(sb.value, revMap) : sb.value,
              param0: (calleeResult.alphaSplitRenamed && sb.param0) ? renameValFormulas(sb.param0, revMap) : sb.param0,
              pathDelta: (calleeResult.alphaSplitRenamed && sb.pathDelta) ? SMT.renameSymbols(sb.pathDelta, revMap) : sb.pathDelta,
              paramNarrowings: nextPn,
              writtenPatch: calleeResult.alphaPatchRenamed ? renamePatchFormulas(sb.writtenPatch, revMap) : sb.writtenPatch,
              writtenFieldPatch: calleeResult.alphaPatchRenamed ? renameFieldPatchFormulas(sb.writtenFieldPatch, revMap) : sb.writtenFieldPatch,
            });
          });
        }
        calleeResult = Object.assign({}, calleeResult, {
          returnValue: nextRet,
          writtenPatch: nextWP,
          writtenFieldPatch: nextWFP,
          splitSummaries: nextSplits,
        });
      }
      if (parentCalledFns && calleeResult && calleeResult.calledFns) {
        for (const fid of calleeResult.calledFns) parentCalledFns.add(fid);
      }
      if (parentRootHeapUsedFns && calleeResult && calleeResult.rootHeapUsedFns) {
        for (const fid of calleeResult.rootHeapUsedFns) parentRootHeapUsedFns.add(fid);
      }
      if (calleeResult && calleeResult.mutatedRefinements && ctx._hasRefinements) {
        ctx._mutCount = (ctx._mutCount || 0) + 1;
      }
      if (parentBranchTestSyms && calleeResult) {
        if (calleeResult.testedSyms) {
          for (const sn of calleeResult.testedSyms) parentBranchTestSyms.add(sn);
        }
        if (isAlphaHit && hitAlphaCanon && calleeResult.testedAlphaIndices) {
          for (let ti = 0; ti < calleeResult.testedAlphaIndices.length; ti++) {
            const mapped = hitAlphaCanon.idxToSym[calleeResult.testedAlphaIndices[ti]];
            if (mapped) parentBranchTestSyms.add(mapped);
          }
        }
      }
      if (parentReadLog !== undefined) {
        const markParentFull = (cid) => {
          parentReadLog.add(cid);
          if (parentReadLog._full) parentReadLog._full.add(cid);
        };
        const markParentFields = (cid, fieldNames) => {
          parentReadLog.add(cid);
          if (!parentReadLog._full || parentReadLog._full.has(cid)) return;
          let fset = parentReadLog._fields.get(cid);
          if (!fset) {
            fset = new Set();
            parentReadLog._fields.set(cid, fset);
          }
          for (let fi = 0; fi < fieldNames.length; fi++) fset.add(fieldNames[fi]);
        };
        if (isStructHit && structCanon) {
          for (let ci = 0; ci < structCanon.canonOids.length; ci++) {
            markParentFull(structCanon.canonOids[ci]);
          }
          const os = calleeResult.otherReadSnap;
          if (os) {
            for (let si = 0; si < os.length; si += 2) markParentFull(os[si]);
          }
          const ofs = calleeResult.otherFieldReadSnap;
          if (ofs) {
            for (let fi = 0; fi < ofs.length; fi += 3) markParentFields(ofs[fi], ofs[fi + 2]);
          }
        } else if (calleeResult.readSnap || calleeResult.fieldReadSnap) {
          if (calleeResult.readSnap) {
            for (let si = 0; si < calleeResult.readSnap.length; si += 2) {
              markParentFull(calleeResult.readSnap[si]);
            }
          }
          if (calleeResult.fieldReadSnap) {
            for (let fi = 0; fi < calleeResult.fieldReadSnap.length; fi += 3) {
              markParentFields(calleeResult.fieldReadSnap[fi], calleeResult.fieldReadSnap[fi + 2]);
            }
          }
        } else if (!calleeResult.isPureHit) {
          parentReadLog._fullScan = true;
        }
      }
      if (parentSlotReadLog && calleeResult.slotReadSnap && calleeResult.slotReadSnap.length > 0) {
        const ck = getCallerCapturedKeys();
        const ss = calleeResult.slotReadSnap;
        for (let si = 0; si < ss.length; si += 2) {
          if (!callerShadowsLiveSlot(state, callerLiveBindings, callerFinalSlots, ck, ss[si])) {
            parentSlotReadLog.add(ss[si]);
          }
        }
      }
      if (calleeResult.deadGcObjIds && calleeResult.deadGcObjIds.length > 0) {
        if (!ctx._deadGcObjIds) ctx._deadGcObjIds = new Set();
        for (let di = 0; di < calleeResult.deadGcObjIds.length; di++) {
          ctx._deadGcObjIds.add(calleeResult.deadGcObjIds[di]);
        }
      }
      if (calleeResult.stackAllocChecks && calleeResult.stackAllocChecks.length > 0) {
        if (!ctx._stackAllocObjIds) ctx._stackAllocObjIds = new Set();
        for (let si = 0; si < calleeResult.stackAllocChecks.length; si += 2) {
          ctx._stackAllocObjIds.add(calleeResult.stackAllocChecks[si]);
        }
      }
      if (calleeResult.shrunkArrLength) {
        noteArrayLengthShrunk(ctx);
      }
      ctx.assumptions.raise(
        REASONS.SUMMARY_REUSED,
        'call to `' + (calleeFn.name || calleeFn.id) + '` replayed from summary cache instead of walking fresh',
        loc
      );
    }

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
      const isCallerArgLiveAfterCall = (pi) => {
        if (!callerFn || !instr || !Array.isArray(instr.args) ||
            (instr.spreadIndices && instr.spreadIndices.length > 0)) {
          return true;
        }
        if (pi >= instr.args.length) {
          return !!(effectiveArgs && pi < effectiveArgs.length);
        }
        const argReg = instr.args[pi];
        if (argReg == null) return false;
        if (origCallerEffectiveArgs && pi < origCallerEffectiveArgs.length &&
            D.getReg(state, argReg) !== origCallerEffectiveArgs[pi]) {
          return true;
        }
        const isParamOrDerivedAlias = (r) => {
          if (!callerFn.params || callerFn.params.length === 0) return false;
          if (callerFn.params.indexOf(r) !== -1) return true;
          if (!callerFn._defs) return false;
          const seen = new Set();
          const stack = [r];
          let reachedParam = false;
          while (stack.length > 0) {
            const cur = stack.pop();
            if (cur == null || seen.has(cur)) continue;
            seen.add(cur);
            if (callerFn.params.indexOf(cur) !== -1) { reachedParam = true; continue; }
            const def = callerFn._defs.get(cur);
            if (!def) return false;
            if (def.op === OP.PHI && Array.isArray(def.incoming) && def.incoming.length > 0) {
              for (let ki = 0; ki < def.incoming.length; ki++) {
                stack.push(def.incoming[ki].value);
              }
            } else if (def.op === OP.CALL && Array.isArray(def.args) && def.args.length === 1) {
              const cDef = callerFn._defs.get(def.callee);
              if (cDef && cDef.op === OP.GET_GLOBAL && cDef.name === 'String') {
                stack.push(def.args[0]);
              } else {
                return false;
              }
            } else {
              return false;
            }
          }
          return reachedParam;
        };
        if (isParamOrDerivedAlias(argReg)) return true;
        const isRegLiveInSuccs = (r) => {
          if (r == null) return false;
          if (callerFn.params && callerFn.params.indexOf(r) !== -1) return true;
          const rDef = callerFn._defs && callerFn._defs.get(r);
          if (rDef && rDef.op === OP.LOAD_CELL) return true;
          const blkId0 = ctx.currentBlockId;
          const blk0 = (blkId0 != null && callerFn.cfg && callerFn.cfg.blocks)
            ? callerFn.cfg.blocks.get(blkId0) : null;
          if (blk0 && callerFn._liveAfterPhis) {
            const succs0 = blk0.succs || [];
            for (let si0 = 0; si0 < succs0.length; si0++) {
              const sLive0 = callerFn._liveAfterPhis.get(succs0[si0]);
              if (sLive0 && sLive0.has(r)) return true;
            }
          }
          return false;
        };
        if (callerFn._defs) {
          const ad = callerFn._defs.get(argReg);
          if (ad && ad.op === OP.LOAD_CELL) return true;
          if (ad && ad.op === OP.GET_PROP && ad.object != null && isRegLiveInSuccs(ad.object)) {
            return true;
          }
          if (ad && ad.op === OP.GET_INDEX && ad.object != null && ad.key != null &&
              isRegLiveInSuccs(ad.object)) {
            const kv0 = D.getReg(state, ad.key);
            if ((kv0 && kv0.kind === D.V.CONCRETE) || isRegLiveInSuccs(ad.key)) return true;
          }
        }
        const blkId = ctx.currentBlockId;
        const blk = (blkId != null && callerFn.cfg && callerFn.cfg.blocks)
          ? callerFn.cfg.blocks.get(blkId) : null;
        if (!blk) return true;
        if (callerFn._branchPhiRefRegs) {
          const refSet = callerFn._branchPhiRefRegs.get(blkId);
          if (refSet && refSet.has(argReg)) return true;
        }
        const ins = blk.instructions;
        let seenSelf = false;
        for (let ii = 0; ii < ins.length; ii++) {
          const ci = ins[ii];
          if (!seenSelf) {
            if (ci === instr) seenSelf = true;
            continue;
          }
          if (!ci) continue;
          if (ci.operand === argReg || ci.left === argReg || ci.right === argReg ||
              ci.object === argReg || ci.key === argReg || ci.value === argReg ||
              ci.src === argReg || ci.source === argReg || ci.callee === argReg ||
              ci.thisArg === argReg || ci.ctor === argReg || ci.restSource === argReg ||
              ci.catchFallbackReg === argReg || ci.savedThrowReg === argReg || ci.savedDefReg === argReg) {
            return true;
          }
          if (ci.args && ci.args.indexOf(argReg) !== -1) return true;
          if (ci.elements && ci.elements.indexOf(argReg) !== -1) return true;
          if (ci.properties) {
            for (const pk in ci.properties) if (ci.properties[pk] === argReg) return true;
          }
          if (ci.liveBindings) {
            for (const lk in ci.liveBindings) if (ci.liveBindings[lk] === argReg) return true;
          }
          if (ci.captures) {
            for (let ki = 0; ki < ci.captures.length; ki++) {
              const cap = ci.captures[ki];
              if (cap && (cap.outerReg === argReg || cap.finalOuterReg === argReg)) return true;
            }
          }
          if (ci.fields) {
            for (let ki = 0; ki < ci.fields.length; ki++) {
              const pair = ci.fields[ki];
              if (Array.isArray(pair) && pair[1] === argReg) return true;
            }
          }
          if (ci.entries) {
            for (let ki = 0; ki < ci.entries.length; ki++) {
              const e = ci.entries[ki];
              if (e && (e.valReg === argReg || e.keyReg === argReg || e.reg === argReg)) return true;
            }
          }
          if (ci.computed) {
            for (let ki = 0; ki < ci.computed.length; ki++) {
              const p = ci.computed[ki];
              if (p && (p.keyReg === argReg || p.valReg === argReg)) return true;
            }
          }
          if (ci.spreads) {
            for (let ki = 0; ki < ci.spreads.length; ki++) {
              const sp = ci.spreads[ki];
              if (sp === argReg || (sp && sp.reg === argReg)) return true;
            }
          }
        }
        if (!seenSelf) return true;
        const term = blk.terminator;
        if (term && (term.cond === argReg || term.value === argReg || term.discriminant === argReg)) return true;
        const liveMap = callerFn._liveAfterPhis;
        if (!liveMap) return true;
        const succs = blk.succs || [];
        for (let si = 0; si < succs.length; si++) {
          const sid = succs[si];
          const sLive = liveMap.get(sid);
          if (sLive && sLive.has(argReg)) return true;
          const sBlk = callerFn.cfg.blocks.get(sid);
          if (sBlk) {
            for (let pi2 = 0; pi2 < sBlk.instructions.length; pi2++) {
              const phi = sBlk.instructions[pi2];
              if (phi.op !== OP.PHI) break;
              if (phi.incoming) {
                for (let ki = 0; ki < phi.incoming.length; ki++) {
                  const inc = phi.incoming[ki];
                  if (inc && inc.pred === blkId && inc.value === argReg) return true;
                }
              }
            }
          }
        }
        return false;
      };
      callerWantsExitSplits = false;
      hasDiscriminatedExitSplits = (() => {
        if (calleeFn.isAsync || calleeFn.isGenerator || isRecursive) return false;
        if (ctx._callbackFixpointWidening &&
            !(isEmptyOverlayOver(rawExitHeap, rawPreCallHeap) &&
              (!rawThrownHeap || isEmptyOverlayOver(rawThrownHeap, rawPreCallHeap)))) {
          return false;
        }
        if (!calleeResult || calleeResult.alwaysThrows) return false;
        const evs = calleeResult.exitVariants;
        const ervs = calleeResult.exitVariantReturns;
        if (!evs || evs.length < 2 || !ervs || ervs.length !== evs.length) return false;
        const callerP = state.path || null;
        let hasDistinctPath = false;
        const path0 = evs[0] && evs[0].path ? evs[0].path : null;
        for (let vi = 1; vi < evs.length; vi++) {
          const pv = evs[vi] && evs[vi].path ? evs[vi].path : null;
          if (pv !== path0 && (pv !== callerP || path0 !== callerP)) {
            hasDistinctPath = true;
            break;
          }
        }
        const candObjIds = new Set();
        const collectObjIds = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return;
          for (const vv of D.disjunctVariants(v)) {
            if (vv && vv.kind === D.V.OBJECT && vv.objId) candObjIds.add(vv.objId);
          }
        };
        for (let vi = 0; vi < ervs.length; vi++) collectObjIds(ervs[vi]);
        if (effectiveArgs) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) collectObjIds(effectiveArgs[ai]);
        }
        const sanSig = (v) => {
          if (!v) return '';
          const lbl = v.labels && v.labels.size > 0 ? 'T:' : 'C:';
          if (!v.sanitizedFor || v.sanitizedFor.size === 0) return lbl;
          return lbl + Array.from(v.sanitizedFor).sort().join(',');
        };
        let hasSanOrTaintSplit = false;
        let hasCallerSanOrTaintSplit = false;
        const rvSig0 = sanSig(ervs[0]);
        for (let vi = 1; vi < ervs.length; vi++) {
          if (sanSig(ervs[vi]) !== rvSig0) {
            hasSanOrTaintSplit = true;
            hasCallerSanOrTaintSplit = true;
            break;
          }
        }
        let hasLiveParamSplit = false;
        if (calleeFn.params && calleeFn.params.length > 0) {
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            if (pi === calleeFn.restParamIndex) continue;
            const pr = calleeFn.params[pi];
            const pv0 = evs[0] && D.getReg(evs[0], pr);
            const pSig0 = sanSig(pv0);
            const origArg = effectiveArgs && effectiveArgs[pi];
            const isNarrowableArg = !!(origArg && (origArg.kind === D.V.DISJUNCT ||
              origArg.kind === D.V.TOP || (origArg.kind === D.V.OPAQUE && !origArg.typeName)));
            const fp0 = pv0 ? paramSplitFp(pv0) : null;
            let paramDiffered = false;
            let paramSanOrNarrow = false;
            for (let vi = 1; vi < evs.length; vi++) {
              const pvi = evs[vi] && D.getReg(evs[vi], pr);
              if (sanSig(pvi) !== pSig0) {
                hasSanOrTaintSplit = true;
                paramSanOrNarrow = true;
                paramDiffered = true;
                break;
              }
              if (pvi && (pv0 !== origArg || pvi !== origArg) &&
                  paramSplitFp(pvi) !== fp0) {
                const typedOpaqueRefined = !!(origArg && origArg.kind === D.V.OPAQUE && origArg.typeName &&
                  ((pv0 && pv0.refinedProps) !== (pvi && pvi.refinedProps) ||
                   (pv0 && pv0.typeName) !== (pvi && pvi.typeName)));
                if (isNarrowableArg || typedOpaqueRefined) { hasSanOrTaintSplit = true; paramSanOrNarrow = true; }
                paramDiffered = true;
              }
            }
            if (paramDiffered) {
              if (isCallerArgLiveAfterCall(pi)) {
                hasLiveParamSplit = true;
                if (paramSanOrNarrow) hasCallerSanOrTaintSplit = true;
                if (!splitChangedParamIndices) splitChangedParamIndices = [];
                splitChangedParamIndices.push(pi);
                if (isEmptyOverlayOver(rawExitHeap, rawPreCallHeap)) {
                  let sawObjP = false;
                  let sawFnP = false;
                  for (let vi = 0; vi < evs.length; vi++) {
                    const ct = paramCallabilityTag(evs[vi] && D.getReg(evs[vi], pr), ctx.typeDB);
                    if (ct === 'obj') sawObjP = true;
                    else if (ct === 'fn') sawFnP = true;
                  }
                  if (sawObjP && sawFnP) hasParamCallabilitySplit = true;
                }
              }
            }
          }
        }
        const valueTypeTag = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return null;
          if (v.kind === D.V.CONCRETE) return v.value === null ? 'null' : typeof v.value;
          if (v.kind === D.V.OBJECT) {
            return ((v.typeName && v.typeName.startsWith('class:')) || v.objId === 'builtin:Function.prototype') ? 'function' : 'object';
          }
          if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) return 'function';
          if (v.kind === D.V.INTERVAL) return 'number';
          if (v.kind === D.V.ONE_OF && v.typeName) return v.typeName;
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
            let uniform = null;
            for (let i = 0; i < v.variants.length; i++) {
              const t = valueTypeTag(v.variants[i]);
              if (t === null) return null;
              if (uniform === null) uniform = t;
              else if (uniform !== t) return null;
            }
            return uniform;
          }
          return null;
        };
        let hasDiscriminator = hasParamCallabilitySplit;
        const finiteValsOf = (v) => {
          if (!v) return null;
          if (v.kind === D.V.CONCRETE) return [v.value];
          if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) return v.values;
          return null;
        };
        const setsDisjoint = (a, b) => {
          for (let i = 0; i < a.length; i++) {
            for (let j = 0; j < b.length; j++) {
              if (Object.is(a[i], b[j])) return false;
            }
          }
          return true;
        };
        const tr0 = D.truthiness(ervs[0]);
        const tag0 = valueTypeTag(ervs[0]);
        const fvs = ervs.map(finiteValsOf);
        const labelsLeqSimple = (a, b) => {
          if (!a || !a.labels || a.labels.size === 0) return true;
          if (!b || !b.labels || b.labels.size === 0) return false;
          for (const l of a.labels) if (!b.labels.has(l)) return false;
          return true;
        };
        const sanLeqSimple = (a, b) => {
          if (!a || !a.sanitizedFor || a.sanitizedFor.size === 0) return true;
          if (!b || !b.sanitizedFor || b.sanitizedFor.size === 0) return false;
          for (const f of a.sanitizedFor) if (!b.sanitizedFor.has(f)) return false;
          return true;
        };
        for (let vi = 1; vi < ervs.length; vi++) {
          const tri = D.truthiness(ervs[vi]);
          if ((tr0 !== null || tri !== null) && tr0 !== tri) {
            if (tr0 !== null && tri !== null) {
              hasDiscriminator = true;
              break;
            }
            // One side has definite truthiness and the other is unknown (`null`).
            // Pruning the definite side on its opposite branch improves precision
            // when exits have distinct paths, narrow a live caller parameter (e.g.
            // `safeGet(o, k) => k === '__proto__' ? undefined : o[k]`), or when the
            // definite side carries extra taint / fewer sanitizer facts.
            const defV = tr0 !== null ? ervs[0] : ervs[vi];
            const nullV = tr0 !== null ? ervs[vi] : ervs[0];
            if (hasDistinctPath || hasLiveParamSplit || !labelsLeqSimple(defV, nullV) || !sanLeqSimple(nullV, defV)) {
              hasDiscriminator = true;
              break;
            }
          }
          const tagi = valueTypeTag(ervs[vi]);
          if (tag0 !== null && tagi !== null && tag0 !== tagi) {
            hasDiscriminator = true;
            break;
          }
        }
        if (!hasDiscriminator && fvs.every(Boolean)) {
          for (let i = 0; i < fvs.length && !hasDiscriminator; i++) {
            for (let j = i + 1; j < fvs.length; j++) {
              if (setsDisjoint(fvs[i], fvs[j])) {
                hasDiscriminator = true;
                break;
              }
            }
          }
        }
        // Distinct returned Array lengths (e.g. `return bad ? [] : arr`) directly
        // discriminate exits for callers testing `res.length === 0` or iterating
        // `for (let i = 0; i < res.length; i++)`.
        if (!hasDiscriminator) {
          let sawZeroLen = false;
          let sawNonZeroLen = false;
          for (let vi = 0; vi < ervs.length; vi++) {
            const rv = ervs[vi];
            if (rv && rv.kind === D.V.OBJECT && rv.objId && evs[vi] && evs[vi].heap) {
              const rc = D.overlayGetRaw(evs[vi].heap, rv.objId);
              if (rc && rc.kind === 'Array' && rc.fields && rc.fields.length) {
                const lv = rc.fields.length;
                if (lv.kind === D.V.CONCRETE && lv.value === 0) sawZeroLen = true;
                else sawNonZeroLen = true;
              }
            }
          }
          if (sawZeroLen && sawNonZeroLen) hasDiscriminator = true;
        }
        // Distinct returned object-identity sets (e.g. `builtin:Object.prototype`
        // vs `Disj[O:a, O:oc, builtin:Object.prototype]` from `Object.getPrototypeOf`
        // wrappers) directly discriminate exits when a live caller parameter is narrowed.
        if (!hasDiscriminator && hasLiveParamSplit) {
          const objSetSig = (rv) => {
            if (!rv || rv.kind === D.V.BOTTOM) return null;
            const vs = D.disjunctVariants(rv);
            if (vs.length === 0) return null;
            const ids = [];
            for (let ii = 0; ii < vs.length; ii++) {
              const v = vs[ii];
              if (!v || v.kind === D.V.BOTTOM) continue;
              if (v.kind === D.V.OBJECT && v.objId) ids.push('o:' + v.objId);
              else if (v.kind === D.V.CONCRETE && v.value === null) ids.push('null');
              else return null;
            }
            if (ids.length === 0) return null;
            if (ids.length > 1) ids.sort();
            return ids.join('|');
          };
          let firstSig = null;
          for (let vi = 0; vi < ervs.length; vi++) {
            const sig = objSetSig(ervs[vi]);
            if (sig === null) continue;
            if (firstSig === null) firstSig = sig;
            else if (firstSig !== sig) { hasDiscriminator = true; break; }
          }
        }
        const hasDirectReturnDiscriminator = hasDiscriminator;
        const calleeCanThrow = !!(calleeResult.mayThrow || calleeResult.thrownValue);
        if (calleeCanThrow && !hasDirectReturnDiscriminator) return false;
        const argObjIdSet = new Set();
        if (effectiveArgs) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) {
            const av = effectiveArgs[ai];
            if (!av || av.kind === D.V.BOTTOM) continue;
            for (const vv of D.disjunctVariants(av)) {
              if (vv && vv.kind === D.V.OBJECT && vv.objId) argObjIdSet.add(vv.objId);
            }
          }
        }
        let hasArgObjSplit = false;
        if (!hasSanOrTaintSplit || !hasDiscriminator || evs.length > 2) {
          for (const oid of candObjIds) {
            const cells = new Array(evs.length);
            const allKeys = new Set();
            let anyObj = false;
            let anyArr = false;
            for (let vi = 0; vi < evs.length; vi++) {
              const c = evs[vi] && evs[vi].heap ? D.overlayGetRaw(evs[vi].heap, oid) : null;
              cells[vi] = c;
              if (c && c.fields && (c.kind === 'Object' || c.kind === 'object')) {
                anyObj = true;
                for (const k in c.fields) allKeys.add(k);
              } else if (c && c.kind === 'Array') {
                anyArr = true;
                if (c.fields) {
                  for (const k in c.fields) allKeys.add(k);
                }
              }
            }
            if (anyArr && !hasSanOrTaintSplit) {
              for (const mk of ['any', 'computedWrite']) {
                let firstMetaSan = null;
                for (let vi = 0; vi < evs.length; vi++) {
                  const c = cells[vi];
                  const mv = c && c.meta ? c.meta[mk] : undefined;
                  const ms = sanSig(mv);
                  if (firstMetaSan === null) firstMetaSan = ms;
                  else if (firstMetaSan !== ms) {
                    hasSanOrTaintSplit = true;
                    hasCallerSanOrTaintSplit = true;
                    if (argObjIdSet.has(oid)) hasArgObjSplit = true;
                    break;
                  }
                }
                if (hasSanOrTaintSplit) break;
              }
            }
            if (!anyObj && !anyArr) continue;
            for (const k of allKeys) {
              let sawDefPresent = false;
              let sawAbsent = false;
              let sawTrue = false;
              let sawFalse = false;
              let firstConc;
              let hasConc = false;
              let diffConc = false;
              let firstSan = null;
              let propSanDiff = false;
              for (let vi = 0; vi < evs.length; vi++) {
                const c = cells[vi];
                const hasK = !!(c && c.fields && Object.prototype.hasOwnProperty.call(c.fields, k));
                const isMa = !!(c && c.maybeAbsentFields && c.maybeAbsentFields.has(k));
                if (hasK && !isMa) {
                  sawDefPresent = true;
                  const fv = c.fields[k];
                  const t = D.truthiness(fv);
                  if (t === true) sawTrue = true;
                  else if (t === false) sawFalse = true;
                  if (fv && fv.kind === D.V.CONCRETE) {
                    if (!hasConc) { hasConc = true; firstConc = fv.value; }
                    else if (!Object.is(firstConc, fv.value)) diffConc = true;
                  }
                  const ss = sanSig(fv);
                  if (firstSan === null) firstSan = ss;
                  else if (firstSan !== ss) { hasSanOrTaintSplit = true; hasCallerSanOrTaintSplit = true; propSanDiff = true; }
                } else if (!hasK) {
                  sawAbsent = true;
                }
              }
              if ((sawDefPresent && sawAbsent) || (sawTrue && sawFalse) || diffConc || propSanDiff) {
                if ((sawDefPresent && sawAbsent) || (sawTrue && sawFalse) || diffConc) {
                  hasDiscriminator = true;
                }
                if (argObjIdSet.has(oid)) hasArgObjSplit = true;
                if (!anyArr || k === 'length') {
                  if (!splitDiscPropPairs) splitDiscPropPairs = [];
                  splitDiscPropPairs.push({ oid, k });
                }
              }
            }
          }
        }
        let hasDynSplit = false;
        if (!hasSanOrTaintSplit && hasDiscriminator) {
          const dynSig = (st) => {
            const rb = st && st.dynIdx
              ? rebindDynIdx(st.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn)
              : null;
            if (!rb || rb.length === 0) return '';
            const parts = [];
            for (let ri = 0; ri < rb.length; ri++) {
              parts.push(rb[ri].key + '=' + D.valueFingerprint(rb[ri].entry.val, true));
            }
            parts.sort();
            return parts.join(';');
          };
          const d0 = dynSig(evs[0]);
          for (let vi = 1; vi < evs.length; vi++) {
            if (dynSig(evs[vi]) !== d0) { hasSanOrTaintSplit = true; hasCallerSanOrTaintSplit = true; hasDynSplit = true; break; }
          }
        }
        const calleeWants = ctx._callbackFixpointWidening
          ? (hasSanOrTaintSplit && hasDiscriminator)
          : ((hasDistinctPath || hasSanOrTaintSplit) && hasDiscriminator);
        if (!calleeWants) return false;
        const callerRelevant = hasLiveParamSplit || hasDynSplit || hasArgObjSplit ||
          (hasCallerSanOrTaintSplit && hasDistinctPath) ||
          !callerFn || !callerFn._ctrlOrRetRegs ||
          (instr != null && instr.dest != null && callerFn._ctrlOrRetRegs.has(instr.dest));
        callerWantsExitSplits = callerRelevant && (hasDistinctPath || hasCallerSanOrTaintSplit);
        return true;
      })();
      const freshExitPath = (calleeResult && calleeResult.exitState && calleeResult.exitState.path) || null;
      const freshThrownPath = (calleeResult && calleeResult.thrownPath) || null;
      const freshHasThrown = !!(calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM);
      let freshParamAddedSan = null;
      let freshParamTruth = null;
      if (!calleeFn.isAsync && !calleeFn.isGenerator &&
          calleeResult && !calleeResult.alwaysThrows && calleeResult.exitState &&
          calleeFn.params && calleeFn.params.length > 0 && effectiveArgs) {
        const bvMap = calleeResult.blockVariants || null;
        const exitVars = calleeResult.exitVariants && calleeResult.exitVariants.length > 0
          ? calleeResult.exitVariants
          : [calleeResult.exitState];
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (pi === calleeFn.restParamIndex) {
            if (restEntryObjId && restEntryCell && !spreadTail) {
              const tailLen = effectiveArgs.length - pi;
              for (let rk = 0; rk < tailLen; rk++) {
                const origArg = effectiveArgs[pi + rk];
                if (!origArg || origArg.kind === D.V.BOTTOM || D.truthiness(origArg) !== null) continue;
                let commonTruth = null;
                let okTruth = true;
                for (let ei = 0; ei < exitVars.length; ei++) {
                  const ev = exitVars[ei];
                  const rc = ev && ev.heap ? D.overlayGetRaw(ev.heap, restEntryObjId) : null;
                  const rt = rc ? D.cellMeta(rc, 'rt:' + rk) : null;
                  if (!rt || rt.kind !== D.V.CONCRETE || typeof rt.value !== 'boolean') {
                    okTruth = false;
                    break;
                  }
                  if (commonTruth === null) commonTruth = rt.value;
                  else if (commonTruth !== rt.value) { okTruth = false; break; }
                }
                if (okTruth && (commonTruth === true || commonTruth === false)) {
                  if (!freshParamTruth) freshParamTruth = new Array(effectiveArgs.length).fill(null);
                  freshParamTruth[pi + rk] = commonTruth;
                }
              }
            }
            continue;
          }
          const origArg = effectiveArgs[pi];
          if (!origArg || origArg.kind === D.V.BOTTOM || D.truthiness(origArg) !== null) continue;
          const pReg = calleeFn.params[pi];
          let commonTruth = null;
          let okTruth = true;
          for (let ei = 0; ei < exitVars.length; ei++) {
            const ev = exitVars[ei];
            const pv = D.getReg(ev, pReg);
            if (!pv || pv.kind === D.V.BOTTOM) { okTruth = false; break; }
            if (pv.kind === D.V.OBJECT && pv.objId && ev.heap) {
              const pc = D.overlayGetRaw(ev.heap, pv.objId);
              if (pc && pc.kind === 'ClosureCell') { okTruth = false; break; }
            }
            const tr = D.truthiness(pv);
            if (tr === null) { okTruth = false; break; }
            if (commonTruth === null) commonTruth = tr;
            else if (commonTruth !== tr) { okTruth = false; break; }
          }
          if (okTruth && (commonTruth === true || commonTruth === false)) {
            if (!freshParamTruth) freshParamTruth = new Array(calleeFn.params.length).fill(null);
            freshParamTruth[pi] = commonTruth;
          }
        }
        const KEY_EXCLUSION_FACTS = new Set(['!__proto__', '!prototype', '!constructor']);
        const isPureToStringValue = (v, heap) => {
          if (!v || v.kind === D.V.BOTTOM) return true;
          const vars = D.disjunctVariants(v);
          for (let vi = 0; vi < vars.length; vi++) {
            const vv = vars[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            if (vv.kind === D.V.CONCRETE || vv.kind === D.V.INTERVAL ||
                vv.kind === D.V.STR_PATTERN || vv.kind === D.V.ONE_OF) continue;
            if (vv.kind === D.V.OPAQUE) {
              if (vv.typeName === 'String' || vv.typeName === 'Number' ||
                  vv.typeName === 'Boolean' || vv.typeName === 'BigInt' ||
                  (vv.jsonDecoded && !(ctx && (ctx._opaqueMetaMutated || ctx._opaqueJsonPropMutated)))) continue;
              return false;
            }
            if (vv.kind === D.V.OBJECT && vv.objId && heap) {
              const cell = D.overlayGet(heap, vv.objId);
              if (cell && (cell.kind === 'Array' || cell.kind === 'Object' || cell.kind === 'object') &&
                  !cell.protoUnknown && !D.cellMeta(cell, 'hasAccessor') &&
                  !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'computedWrite') &&
                  !(cell.fields && (Object.prototype.hasOwnProperty.call(cell.fields, 'toString') ||
                    Object.prototype.hasOwnProperty.call(cell.fields, 'valueOf'))) &&
                  !(cell.symbols && Object.prototype.hasOwnProperty.call(cell.symbols, 'Symbol.toPrimitive'))) {
                continue;
              }
              return false;
            }
            return false;
          }
          return true;
        };
        const collectParamPhiAliases = (paramReg, allowToStringCoercion) => {
          if (!bvMap || !calleeFn.cfg || !calleeFn.cfg.blocks) return null;
          const exactAliasSet = new Set([paramReg]);
          const coercedAliasSet = new Set();
          const isAnyAlias = (r) => exactAliasSet.has(r) || coercedAliasSet.has(r);
          let changed = true;
          while (changed) {
            changed = false;
            for (const [_bid, blk] of calleeFn.cfg.blocks) {
              const blkVars = bvMap.get(_bid);
              if (!blkVars || blkVars.length === 0) continue;
              const ins = blk.instructions;
              for (let ii = 0; ii < ins.length; ii++) {
                const inst = ins[ii];
                if (inst.op === OP.PHI) {
                  if (inst.dest == null || isAnyAlias(inst.dest) || !Array.isArray(inst.incoming)) continue;
                  let sawLive = false;
                  let allExact = true;
                  let allAny = true;
                  for (let ki = 0; ki < inst.incoming.length; ki++) {
                    const inc = inst.incoming[ki];
                    const pVars = bvMap.get(inc.pred);
                    if (!pVars || pVars.length === 0) continue;
                    sawLive = true;
                    if (!exactAliasSet.has(inc.value)) allExact = false;
                    if (!isAnyAlias(inc.value)) { allAny = false; break; }
                  }
                  if (sawLive && allExact) {
                    exactAliasSet.add(inst.dest);
                    changed = true;
                  } else if (sawLive && allAny && allowToStringCoercion) {
                    coercedAliasSet.add(inst.dest);
                    changed = true;
                  }
                } else if (allowToStringCoercion && inst.op === OP.CALL &&
                    inst.dest != null && !isAnyAlias(inst.dest) &&
                    Array.isArray(inst.args) && inst.args.length === 1 &&
                    isAnyAlias(inst.args[0]) && inst.callee != null) {
                  // Recognize pure `String(alias)` calls whose callee is provably GlobalStringCtor.
                  // Check `bvMap` on the block entry (when callee was defined in a dominator) OR
                  // an intra-block `GetGlobal("String")` (when `String` is loaded in this block
                  // and `globalThis.String` has not been shadowed on the heap).
                  let isStringCtor = false;
                  let allEntryStringCtor = true;
                  for (let bi = 0; bi < blkVars.length; bi++) {
                    const cv = D.getReg(blkVars[bi], inst.callee);
                    if (!cv || cv.kind !== D.V.OPAQUE || cv.typeName !== 'GlobalStringCtor') {
                      allEntryStringCtor = false;
                      break;
                    }
                  }
                  if (allEntryStringCtor) {
                    isStringCtor = true;
                  } else {
                    const globalStrOverwritten = !!(rawPreCallHeap && D.overlayGet(rawPreCallHeap, 'dom:global:String'));
                    if (!globalStrOverwritten) {
                      for (let pj = ii - 1; pj >= 0; pj--) {
                        if (ins[pj].dest === inst.callee) {
                          if (ins[pj].op === OP.GET_GLOBAL && ins[pj].name === 'String') {
                            isStringCtor = true;
                          }
                          break;
                        }
                      }
                    }
                  }
                  if (isStringCtor) {
                    coercedAliasSet.add(inst.dest);
                    changed = true;
                  }
                }
              }
            }
          }
          if (exactAliasSet.size <= 1 && coercedAliasSet.size === 0) return null;
          return { exact: exactAliasSet, coerced: coercedAliasSet };
        };
        const extractEffectiveSanForVariant = (vv) => {
          if (!vv || vv.kind === D.V.BOTTOM) return null;
          const out = new Set();
          if (vv.sanitizedFor && vv.sanitizedFor.size > 0) {
            for (const f of vv.sanitizedFor) out.add(f);
          }
          // ECMA-262 §7.1.12.1 / §7.1.17: non-string primitives never stringify
          // to magic prototype keys, and concrete strings exclude any magic key
          // they do not equal.
          const opaqueAllNonStrPrim = (v) => {
            if (v.kind !== D.V.OPAQUE) return false;
            const isPrim = (tn) => tn === 'Number' || tn === 'Boolean' || tn === 'BigInt';
            if (v.typeNames && v.typeNames.size > 0) {
              for (const tn of v.typeNames) if (!isPrim(tn)) return false;
              return true;
            }
            return isPrim(v.typeName);
          };
          const opaqueDefNonStr = (v) => {
            if (v.kind !== D.V.OPAQUE) return false;
            if (v.typeNames && v.typeNames.size > 0) {
              for (const tn of v.typeNames) {
                if (!tn || tn === 'String' || tn === 'string') return false;
              }
              return true;
            }
            return !!(v.typeName && v.typeName !== 'String' && v.typeName !== 'string');
          };
          if (vv.kind === D.V.INTERVAL || opaqueAllNonStrPrim(vv)) {
            out.add('!__proto__'); out.add('!prototype'); out.add('!constructor');
            out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
          } else if (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
              vv.kind === D.V.KEY_LIST || opaqueDefNonStr(vv)) {
            out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
          } else if (vv.kind === D.V.CONCRETE) {
            if (typeof vv.value === 'string') {
              if (vv.value !== '__proto__') { out.add('!__proto__'); out.add('!str:__proto__'); }
              if (vv.value !== 'prototype') { out.add('!prototype'); out.add('!str:prototype'); }
              if (vv.value !== 'constructor') { out.add('!constructor'); out.add('!str:constructor'); }
            } else if (typeof vv.value !== 'symbol') {
              out.add('!__proto__'); out.add('!prototype'); out.add('!constructor');
              out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
            } else {
              out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
            }
          } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
            let hasProto = false, hasPrototype = false, hasCtor = false, hasSym = false;
            let hasStrProto = false, hasStrPrototype = false, hasStrCtor = false;
            for (let wi = 0; wi < vv.values.length; wi++) {
              const wv = vv.values[wi];
              if (typeof wv === 'symbol') { hasSym = true; continue; }
              if (wv === '__proto__') { hasProto = true; hasStrProto = true; }
              else if (wv === 'prototype') { hasPrototype = true; hasStrPrototype = true; }
              else if (wv === 'constructor') { hasCtor = true; hasStrCtor = true; }
            }
            if (!hasSym) {
              if (!hasProto) out.add('!__proto__');
              if (!hasPrototype) out.add('!prototype');
              if (!hasCtor) out.add('!constructor');
            }
            if (!hasStrProto) out.add('!str:__proto__');
            if (!hasStrPrototype) out.add('!str:prototype');
            if (!hasStrCtor) out.add('!str:constructor');
          }
          return out.size > 0 ? out : null;
        };
        const extractEffectiveSan = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return null;
          if (v.kind !== D.V.DISJUNCT) return extractEffectiveSanForVariant(v);
          if (!Array.isArray(v.variants) || v.variants.length === 0) return null;
          let common = null;
          for (let vi = 0; vi < v.variants.length; vi++) {
            const vv = v.variants[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            const vSan = extractEffectiveSanForVariant(vv);
            if (!vSan || vSan.size === 0) return null;
            if (common === null) common = new Set(vSan);
            else {
              for (const f of common) if (!vSan.has(f)) common.delete(f);
              if (common.size === 0) return null;
            }
          }
          return common && common.size > 0 ? common : null;
        };
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (pi === calleeFn.restParamIndex) continue;
          const origArg = effectiveArgs[pi];
          if (!origArg || !(origArg.labels && origArg.labels.size > 0)) continue;
          const origEffSan = extractEffectiveSan(origArg);
          const allowToStr = isPureToStringValue(origArg, rawPreCallHeap);
          const candidateRegs = [{ reg: calleeFn.params[pi], keyExclOnly: false }];
          const phiAliases = collectParamPhiAliases(calleeFn.params[pi], allowToStr);
          if (phiAliases) {
            for (const r of phiAliases.exact) {
              if (r !== calleeFn.params[pi]) candidateRegs.push({ reg: r, keyExclOnly: false });
            }
            for (const r of phiAliases.coerced) {
              if (r !== calleeFn.params[pi]) candidateRegs.push({ reg: r, keyExclOnly: true });
            }
          }
          let addedSet = null;
          for (let ci = 0; ci < candidateRegs.length; ci++) {
            const cReg = candidateRegs[ci].reg;
            const keyExclOnly = candidateRegs[ci].keyExclOnly;
            // Every normal exit variant must define `cReg` and prove the fact
            // so an early return before `cReg` cannot smuggle an unguarded path.
            let common = null;
            let okAll = true;
            for (let ei = 0; ei < exitVars.length; ei++) {
              const ev = D.getReg(exitVars[ei], cReg);
              const evSan = extractEffectiveSan(ev);
              if (!evSan || evSan.size === 0) {
                okAll = false;
                break;
              }
              if (common === null) {
                common = new Set(evSan);
              } else {
                for (const f of common) {
                  if (!evSan.has(f)) common.delete(f);
                }
                if (common.size === 0) { okAll = false; break; }
              }
            }
            if (!okAll || !common || common.size === 0) continue;
            for (const f of common) {
              if (keyExclOnly && !KEY_EXCLUSION_FACTS.has(f)) continue;
              if (!origEffSan || !origEffSan.has(f)) {
                if (!addedSet) addedSet = new Set();
                addedSet.add(f);
              }
            }
          }
          if (addedSet && addedSet.size > 0) {
            if (!freshParamAddedSan) freshParamAddedSan = new Array(calleeFn.params.length).fill(null);
            freshParamAddedSan[pi] = D.freezeSet(addedSet);
          }
        }
      }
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
      if (cacheAllowed && (ancestorCutoffsClean || passCacheStoreRf) && !dynIdxBypassCache && !calleeHitEntryDynIdx && !exitDynBlocksCache && calleeResult && calleeResult.exitState && (flowsAfter === flowsBefore || exactNoOpFlowReplay)) {
        const rawExitHeapClean = isEmptyOverlayOver(rawExitHeap, rawPreCallHeap) ||
          (rawExitHeap && D.overlaysDelta(rawPreCallHeap, rawExitHeap).keys.size === 0);
        const thrownClean = !rawThrownHeap || isEmptyOverlayOver(rawThrownHeap, rawPreCallHeap) ||
          D.overlaysDelta(rawPreCallHeap, rawThrownHeap).keys.size === 0;
        // Cross-call-site caching is alias-safe whenever the callee does not
        // return an ObjectRef, Closure, DOM cell, or Promise resolution/rejection
        // payload referencing call-site-scoped state (factory functions still
        // cache per-call-site via siteCacheKey).
        const hasCallScopedRef = (root) => {
          if (!root) return false;
          const rvStack = [root];
          const rvSeen = new Set();
          while (rvStack.length > 0) {
            const v = rvStack.pop();
            if (!v || rvSeen.has(v)) continue;
            rvSeen.add(v);
            if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
                v.domCell || v.entityId || v.boundCall || v._promiseBox ||
                v.resolutionValue || v.rejectionValue) {
              return true;
            }
            if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
              for (let vi = 0; vi < v.variants.length; vi++) {
                if (v.variants[vi]) rvStack.push(v.variants[vi]);
              }
            }
          }
          return false;
        };
        const thrownHasCallScopedRef = !!(calleeResult.thrownValue && hasCallScopedRef(calleeResult.thrownValue));
        const thrownHeapKeys = thrownClean
          ? null
          : Array.from(D.overlaysDelta(rawPreCallHeap, rawThrownHeap).keys);
        let thrownOnlyNewCells = thrownClean;
        let thrownAllLocalKinds = thrownClean;
        if (!thrownClean && thrownHeapKeys && thrownHeapKeys.length > 0) {
          thrownOnlyNewCells = true;
          thrownAllLocalKinds = true;
          for (let ti = 0; ti < thrownHeapKeys.length; ti++) {
            const tk = thrownHeapKeys[ti];
            if (tk.startsWith('builtin:') || tk.startsWith('dom:') || tk.startsWith('env:')) {
              thrownOnlyNewCells = false;
              thrownAllLocalKinds = false;
              break;
            }
            if (D.overlayGetRaw(rawPreCallHeap, tk) !== undefined) {
              thrownOnlyNewCells = false;
            }
          }
        }
        const thrownLocalAllocOnly = thrownOnlyNewCells && !thrownHasCallScopedRef;
        const effThrownClean = thrownClean || thrownLocalAllocOnly;
        const heapClean = rawExitHeapClean && effThrownClean;
        const freshStrengthenedPath = !!(
          !calleeFn.isAsync && !calleeFn.isGenerator &&
          calleeResult && !calleeResult.alwaysThrows && freshHasThrown &&
          freshExitPath !== null &&
          freshExitPath !== callerPath &&
          !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshExitPath)))
        );
        let returnsObjRef = hasCallScopedRef(calleeResult.returnValue);
        let splitSummaries = null;
        let splitAllCleanDelta = false;
        let splitHasHeapOrSiteRef = false;
        let skipSplitStore = false;
        let skipSplitStoreReason = null;
        const postEp = snapshotEpochs(ctx);
        const canFpCacheBase = cbsAfter === cbsBefore &&
          calleeReadLog && !calleeReadLog._fullScan &&
          epochCacheTag(postEp, false) === baseEpochKey;
        const splitExtraFpKeys = new Set();
        if (hasDiscriminatedExitSplits) {
          // Cache discriminated exit-split predicates/helpers:
          //   - Pure splits (`heapClean && !returnsObjRef`) cache site-independently.
          //   - Heap-mutating / site-allocating splits (including guards that may
          //     throw freshly allocated Error/site-local objects without mutating
          //     pre-existing caller-reachable heap cells) cache site-specifically
          //     via per-bucket `writtenPatch` + `thrownPatch` whenever `canFpCacheBase` holds.
          const evs = calleeResult.exitVariants;
          const ervs = calleeResult.exitVariantReturns;
          const pureSplitEligible = heapClean && !returnsObjRef && !freshStrengthenedPath && effThrownClean;
          const siteSplitEligible = !pureSplitEligible && canFpCacheBase;
          const throwBlocksSplit = (freshHasThrown || calleeResult.mayThrow) && (
            calleeResult.alwaysThrows ||
            (!effThrownClean && !siteSplitEligible)
          );
          if ((!pureSplitEligible && !siteSplitEligible) ||
              throwBlocksSplit ||
              cbsAfter !== cbsBefore || freshEnvSnapshot ||
              !Array.isArray(evs) || !Array.isArray(ervs) || evs.length !== ervs.length || evs.length < 2) {
            skipSplitStore = true;
            skipSplitStoreReason = (!pureSplitEligible && !siteSplitEligible) ? 'split:notFpEligible'
              : throwBlocksSplit ? 'split:throwDirty'
              : cbsAfter !== cbsBefore ? 'split:callbacks'
              : freshEnvSnapshot ? 'split:envSnapshot'
              : 'split:noVariants';
          } else {
            if (!effThrownClean && (freshHasThrown || calleeResult.mayThrow)) {
              splitHasHeapOrSiteRef = true;
            }
            const buckets = [];
            const bMap = new Map();
            let allEvOk = true;
            for (let vi = 0; vi < evs.length; vi++) {
              const ev = evs[vi];
              if (!ev) continue;
              const rawVh = ev.heap ? D.overlayWithoutReadLog(ev.heap) : null;
              const evHasHeap = !!(rawVh && !isEmptyOverlayOver(rawVh, rawPreCallHeap));
              if (evHasHeap && !siteSplitEligible) { allEvOk = false; break; }
              if (evHasHeap) splitHasHeapOrSiteRef = true;
              if (ev.dynIdx) {
                const evDyn = rebindDynIdx(ev.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn);
                if (evDyn && evDyn.length > 0) { allEvOk = false; break; }
              }
              const vv = ervs[vi] || D.concrete(undefined, undefined, loc);
              if (hasCallScopedRef(vv)) {
                if (!siteSplitEligible) { allEvOk = false; break; }
                splitHasHeapOrSiteRef = true;
              }
              let pNarrow = null;
              let pKey = '';
              if (calleeFn.params && calleeFn.params.length > 0 && effectiveArgs) {
                for (let pi = 0; pi < calleeFn.params.length; pi++) {
                  if (pi === calleeFn.restParamIndex) continue;
                  const origArg = effectiveArgs[pi];
                  if (!origArg) continue;
                  const evParam = D.getReg(ev, calleeFn.params[pi]);
                  if (isValidParamNarrowing(evParam, origArg, ev.heap, ctx.typeDB)) {
                    if (!pNarrow) pNarrow = new Map();
                    pNarrow.set(pi, evParam);
                  }
                }
              }
              let splitParam0 = null;
              if (calleeFn.params && calleeFn.params.length > 0 && calleeFn.restParamIndex !== 0 &&
                  effectiveArgs && effectiveArgs[0]) {
                const p0 = D.getReg(ev, calleeFn.params[0]);
                const orig0 = effectiveArgs[0];
                const isClosureCellRef = !!(p0 && p0.kind === D.V.OBJECT && p0.objId && ev.heap &&
                  D.overlayGetRaw(ev.heap, p0.objId) && D.overlayGetRaw(ev.heap, p0.objId).kind === 'ClosureCell');
                if (p0 && p0.kind !== D.V.BOTTOM && !isClosureCellRef &&
                    (p0 === orig0 || isValidParamNarrowing(p0, orig0, ev.heap, ctx.typeDB))) {
                  splitParam0 = p0;
                }
              }
              let retKey;
              if (!vv || vv.kind === D.V.BOTTOM) retKey = 'B';
              else if (vv.kind === D.V.CONCRETE) retKey = 'C:' + typeof vv.value + ':' + String(vv.value);
              else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) retKey = 'O:' + vv.values.map(x => typeof x + ':' + String(x)).sort().join(',');
              else if (vv.kind === D.V.OBJECT && vv.objId && ev.heap) {
                const rc = D.overlayGetRaw(ev.heap, vv.objId);
                if (rc && rc.kind === 'Array') {
                  const lv = rc.fields && rc.fields.length;
                  retKey = 'A:' + (lv && lv.kind === D.V.CONCRETE && lv.value === 0 ? '0' : 'nz');
                } else {
                  retKey = 'R:' + vv.objId;
                }
              } else retKey = 'V:' + String(D.truthiness(vv)) + ':' + (vv.typeName || vv.kind);
              const retLbl = (vv && vv.labels && vv.labels.size > 0) ? Array.from(vv.labels).sort().join(',') : '';
              const retSan = (vv && vv.sanitizedFor && vv.sanitizedFor.size > 0) ? Array.from(vv.sanitizedFor).sort().join(',') : '';
              const retForm = (vv && vv.formula && vv.formula.expr) ? vv.formula.expr : '';
              pKey = '';
              if (calleeFn.params && calleeFn.params.length > 0) {
                for (let pi = 0; pi < calleeFn.params.length; pi++) {
                  if (pi === calleeFn.restParamIndex) continue;
                  const pv = D.getReg(ev, calleeFn.params[pi]);
                  const pLbl = (pv && pv.labels && pv.labels.size > 0) ? Array.from(pv.labels).sort().join(',') : '';
                  const pSan = (pv && pv.sanitizedFor && pv.sanitizedFor.size > 0) ? Array.from(pv.sanitizedFor).sort().join(',') : '';
                  if (pLbl || pSan) pKey += '|s' + pi + '=' + pLbl + '/' + pSan;
                }
              }
              if (splitChangedParamIndices && calleeFn.params && splitChangedParamIndices.length > 1) {
                for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
                  const pi = splitChangedParamIndices[ci];
                  const pv = D.getReg(ev, calleeFn.params[pi]);
                  pKey += '|' + pi + '=' + (pv ? paramSplitFp(pv) : '');
                }
              } else if (hasParamCallabilitySplit && splitChangedParamIndices && calleeFn.params) {
                for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
                  const pi = splitChangedParamIndices[ci];
                  const pv = D.getReg(ev, calleeFn.params[pi]);
                  const ct = paramCallabilityTag(pv, ctx.typeDB);
                  if (ct) pKey += '|pt' + pi + '=' + ct;
                }
              }
              let oKey = '';
              if (splitDiscPropPairs && ev.heap) {
                for (let oi = 0; oi < splitDiscPropPairs.length; oi++) {
                  const { oid, k } = splitDiscPropPairs[oi];
                  const oc = D.overlayGetRaw(ev.heap, oid);
                  const hasK = !!(oc && oc.fields && Object.prototype.hasOwnProperty.call(oc.fields, k));
                  const isMa = !!(oc && oc.maybeAbsentFields && oc.maybeAbsentFields.has(k));
                  if (hasK && !isMa) {
                    const fv = oc.fields[k];
                    if (k === 'length' && oc.kind === 'Array') {
                      oKey += '|' + oid + '.length=' + (fv && fv.kind === D.V.CONCRETE && fv.value === 0 ? '0' : 'nz');
                    } else {
                      oKey += '|' + oid + '.' + k + '=' + D.valueFingerprint(fv, true);
                    }
                  } else {
                    oKey += '|' + oid + '.' + k + '=' + (hasK ? '?' : '-');
                  }
                }
              }
              const bk = retKey + '\x01' + retLbl + '\x01' + retSan + '\x01' + retForm + '\x01' + pKey + '\x01' + oKey;
              const existingIdx = bMap.get(bk);
              if (existingIdx !== undefined) {
                const prev = buckets[existingIdx];
                const oldPrevPath = prev.path;
                prev.value = D.join(prev.value, vv, ctx.typeDB);
                prev.path = D.joinPaths(oldPrevPath, ev.path);
                if (evHasHeap || prev.heap) {
                  const pa = prev.heap || rawPreCallHeap;
                  const pb = rawVh || rawPreCallHeap;
                  prev.heap = pa === pb ? pa : D.joinStates(
                    D.withPath(D.withHeap(state, pa), oldPrevPath),
                    D.withPath(D.withHeap(state, pb), ev.path || null),
                    ctx.typeDB
                  ).heap;
                }
                if (prev.param0 && splitParam0 && prev.param0 !== splitParam0) {
                  prev.param0 = D.join(prev.param0, splitParam0, ctx.typeDB);
                } else if (!splitParam0) {
                  prev.param0 = null;
                }
                if (prev.pNarrow) {
                  for (const [pi, pv] of prev.pNarrow) {
                    const nv = pNarrow ? pNarrow.get(pi) : null;
                    if (!nv) prev.pNarrow.delete(pi);
                    else if (nv !== pv) prev.pNarrow.set(pi, D.join(pv, nv, ctx.typeDB));
                  }
                  if (prev.pNarrow.size === 0) prev.pNarrow = null;
                }
              } else {
                bMap.set(bk, buckets.length);
                buckets.push({ value: vv, path: ev.path || null, param0: splitParam0, pNarrow, heap: evHasHeap ? rawVh : null });
              }
            }
            if (!allEvOk || buckets.length < 2) {
              skipSplitStore = true;
              skipSplitStoreReason = !allEvOk ? 'split:evNotOk' : 'split:singleBucket';
            } else {
              splitAllCleanDelta = true;
              splitSummaries = new Array(buckets.length);
              for (let bi = 0; bi < buckets.length; bi++) {
                const b = buckets[bi];
                const dRes = SMT.extractPathDelta(callerPath, b.path);
                if (!dRes.ok) splitAllCleanDelta = false;
                let paramNarrowings = null;
                if (b.pNarrow && b.pNarrow.size > 0) {
                  paramNarrowings = [];
                  for (const [pi, val] of b.pNarrow) paramNarrowings.push({ pi, val });
                }
                let bWrittenPatch = null;
                let bDeletedKeys = null;
                if (b.heap) {
                  const bDelta = Array.from(D.overlaysDelta(rawPreCallHeap, b.heap).keys);
                  if (bDelta.length > 0) {
                    bWrittenPatch = new Map();
                    for (let di = 0; di < bDelta.length; di++) {
                      const dk = bDelta[di];
                      splitExtraFpKeys.add(dk);
                      const dv = D.overlayGetRaw(b.heap, dk);
                      if (dv === undefined) {
                        if (!bDeletedKeys) bDeletedKeys = [];
                        bDeletedKeys.push(dk);
                      } else {
                        bWrittenPatch.set(dk, dv);
                      }
                    }
                  }
                }
                splitSummaries[bi] = {
                  value: b.value,
                  param0: b.param0,
                  hasCleanDelta: dRes.ok,
                  pathDelta: dRes.ok ? dRes.delta : null,
                  absPath: dRes.ok ? null : b.path,
                  paramNarrowings,
                  writtenPatch: bWrittenPatch,
                  deletedKeys: bDeletedKeys,
                };
              }
            }
          }
        }
        if (!skipSplitStore) {
        let slotReadSnap = null;
        let readCellHasRefinedProps = false;
        if (calleeSlotReadLog && calleeSlotReadLog.size > 0) {
          slotReadSnap = new Array(calleeSlotReadLog.size * 2);
          let ssi = 0;
          for (const sk of calleeSlotReadLog) {
            const sv = readLiveSlotFrame(mergedLiveSlots, sk);
            if (!readCellHasRefinedProps && ctx._hasRefinements && sv && valHasRefinedProps(sv, preEp.mutCount)) {
              readCellHasRefinedProps = true;
            }
            slotReadSnap[ssi++] = sk;
            slotReadSnap[ssi++] = sv;
          }
        }
        const writtenHeapKeys = rawExitHeapClean
          ? null
          : Array.from(D.overlaysDelta(rawPreCallHeap, rawExitHeap).keys);
        // Calls that allocate only dead local temporaries (e.g. `var t = [e]; ... return t.join('\n')`),
        // mutating zero pre-existing/global/DOM/builtin/env heap cells and escaping zero object refs,
        // are observationally heap-clean and eligible for site-free & structural summary reuse.
        let localAllocOnly = false;
        if (!rawExitHeapClean && writtenHeapKeys && writtenHeapKeys.length > 0 &&
            !returnsObjRef && !freshEnvSnapshot && !splitHasHeapOrSiteRef &&
            !thrownHasCallScopedRef) {
          localAllocOnly = true;
          for (let wi = 0; wi < writtenHeapKeys.length; wi++) {
            const wk = writtenHeapKeys[wi];
            if (wk.startsWith('builtin:') || wk.startsWith('dom:') || wk.startsWith('env:') ||
                D.overlayGetRaw(rawPreCallHeap, wk) !== undefined) {
              localAllocOnly = false;
              break;
            }
          }
        }
        const effHeapClean = (rawExitHeapClean || localAllocOnly) && effThrownClean;
        const isPureStore = !exactNoOpFlowReplay && !cachedExitDynIdx && !!(pureCacheKey && effHeapClean && !returnsObjRef && !slotReadSnap && !splitHasHeapOrSiteRef);
        const storeKey = isPureStore
          ? pureCacheKey
          : ((!exactNoOpFlowReplay && !cachedExitDynIdx && effHeapClean && !returnsObjRef && !splitHasHeapOrSiteRef) ? baseCacheKey : siteCacheKey);
        let readSnap = null;
        let fieldReadSnap = null;
        let writtenPatch = null;
        let writtenFieldPatch = null;
        let deletedKeys = null;
        let thrownPatch = null;
        let thrownFieldPatch = null;
        const mutatedRefinements = postEp.mutCount !== preEp.mutCount;
        const canFpCache = !isPureStore && canFpCacheBase;
        if (canFpCache) {
          const fpKeys = new Set(calleeReadLog);
          for (const sk of splitExtraFpKeys) fpKeys.add(sk);
          if (writtenHeapKeys && !localAllocOnly) {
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
          if (!effThrownClean && rawThrownHeap && thrownHeapKeys && thrownHeapKeys.length > 0) {
            thrownPatch = new Map();
            for (let ti = 0; ti < thrownHeapKeys.length; ti++) {
              const tk = thrownHeapKeys[ti];
              fpKeys.add(tk);
              const tv = D.overlayGetRaw(rawThrownHeap, tk);
              if (tv !== undefined) thrownPatch.set(tk, tv);
            }
          }
          const snapKeys = [];
          for (const rk of fpKeys) {
            if ((localAllocOnly || thrownLocalAllocOnly) &&
                D.overlayGetRaw(rawPreCallHeap, rk) === undefined &&
                !rk.startsWith('builtin:') && !rk.startsWith('dom:') && !rk.startsWith('env:') &&
                !(writtenPatch && writtenPatch.has(rk)) &&
                !(thrownPatch && thrownPatch.has(rk))) {
              continue;
            }
            snapKeys.push(rk);
          }
          const fullSnapArr = [];
          const fieldSnapArr = [];
          const rlFull = calleeReadLog && calleeReadLog._full;
          const rlFields = calleeReadLog && calleeReadLog._fields;
          for (let ki = 0; ki < snapKeys.length; ki++) {
            const rk = snapKeys[ki];
            const rc = D.overlayGetRaw(rawPreCallHeap, rk);
            let useFieldGranular = false;
            let fieldNames = null;
            let wDelta = null;
            let tDelta = null;
            let sbDeltas = null;
            if (rlFull && rlFields && !rlFull.has(rk) && rc && !rc.isDomCell &&
                (rc.kind === 'Object' || rc.kind === 'object' || rc.kind === 'Array' || rc.kind === 'Function') &&
                !(deletedKeys && deletedKeys.indexOf(rk) !== -1)) {
              const rFields = rlFields.get(rk);
              let ok = !!rFields;
              if (ok && writtenPatch && writtenPatch.has(rk)) {
                wDelta = D.buildCellFieldDeltaPatch(rc, writtenPatch.get(rk));
                if (!wDelta) ok = false;
              }
              if (ok && thrownPatch && thrownPatch.has(rk)) {
                tDelta = D.buildCellFieldDeltaPatch(rc, thrownPatch.get(rk));
                if (!tDelta) ok = false;
              }
              if (ok && splitSummaries) {
                for (let bi = 0; bi < splitSummaries.length; bi++) {
                  const sb = splitSummaries[bi];
                  if (sb.deletedKeys && sb.deletedKeys.indexOf(rk) !== -1) { ok = false; break; }
                  if (sb.writtenPatch && sb.writtenPatch.has(rk)) {
                    const sd = D.buildCellFieldDeltaPatch(rc, sb.writtenPatch.get(rk));
                    if (!sd) { ok = false; break; }
                    if (!sbDeltas) sbDeltas = [];
                    sbDeltas.push({ sb, delta: sd });
                  }
                }
              }
              if (ok) {
                const fSet = new Set(rFields);
                if (wDelta) for (let di = 0; di < wDelta.keys.length; di++) fSet.add(wDelta.keys[di]);
                if (tDelta) for (let di = 0; di < tDelta.keys.length; di++) fSet.add(tDelta.keys[di]);
                if (sbDeltas) {
                  for (let si2 = 0; si2 < sbDeltas.length; si2++) {
                    const sks = sbDeltas[si2].delta.keys;
                    for (let di = 0; di < sks.length; di++) fSet.add(sks[di]);
                  }
                }
                fieldNames = Object.freeze(Array.from(fSet).sort());
                useFieldGranular = true;
              }
            }
            if (useFieldGranular) {
              if (!readCellHasRefinedProps && ctx._hasRefinements && rc && rc.fields) {
                for (let fi = 0; fi < fieldNames.length; fi++) {
                  const fk = fieldNames[fi];
                  if (Object.prototype.hasOwnProperty.call(rc.fields, fk) && valHasRefinedProps(rc.fields[fk], preEp.mutCount)) {
                    readCellHasRefinedProps = true;
                    break;
                  }
                }
              }
              fieldSnapArr.push(rk, rc, fieldNames);
              if (wDelta) {
                writtenPatch.delete(rk);
                if (wDelta.entries.length > 0) {
                  if (!writtenFieldPatch) writtenFieldPatch = new Map();
                  writtenFieldPatch.set(rk, wDelta);
                }
              }
              if (tDelta) {
                thrownPatch.delete(rk);
                if (tDelta.entries.length > 0) {
                  if (!thrownFieldPatch) thrownFieldPatch = new Map();
                  thrownFieldPatch.set(rk, tDelta);
                }
              }
              if (sbDeltas) {
                for (let si2 = 0; si2 < sbDeltas.length; si2++) {
                  const { sb, delta } = sbDeltas[si2];
                  sb.writtenPatch.delete(rk);
                  if (delta.entries.length > 0) {
                    if (!sb.writtenFieldPatch) sb.writtenFieldPatch = new Map();
                    sb.writtenFieldPatch.set(rk, delta);
                  }
                }
              }
            } else {
              if (!readCellHasRefinedProps && ctx._hasRefinements && rc) {
                if (rc.fields) {
                  for (const fk in rc.fields) {
                    if (valHasRefinedProps(rc.fields[fk], preEp.mutCount)) { readCellHasRefinedProps = true; break; }
                  }
                }
                if (!readCellHasRefinedProps && rc.meta) {
                  if (valHasRefinedProps(rc.meta.any, preEp.mutCount) ||
                      valHasRefinedProps(rc.meta.computedWrite, preEp.mutCount) ||
                      valHasRefinedProps(rc.meta.opaqueSource, preEp.mutCount)) {
                    readCellHasRefinedProps = true;
                  }
                }
              }
              fullSnapArr.push(rk, rc);
            }
          }
          readSnap = fullSnapArr;
          if (fieldSnapArr.length > 0) fieldReadSnap = fieldSnapArr;
        }
        let thrownPathClean = true;
        let thrownPathDelta = null;
        if (freshHasThrown && freshThrownPath) {
          if (freshThrownPath !== callerPath &&
              !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshThrownPath)))) {
            const td = SMT.extractPathDelta(callerPath, freshThrownPath);
            if (td.ok) {
              thrownPathDelta = td.delta;
            } else {
              thrownPathClean = false;
            }
          }
        }
        const strictPathInvariant = splitSummaries
          ? (splitAllCleanDelta && thrownPathClean && (ctx._pathPrunedSeq || 0) === pathPrunedBefore &&
              (ctx._sinkObsSeq || 0) === sinkObsBefore &&
              cbsAfter === cbsBefore && !freshStrengthenedPath)
          : (thrownPathClean && (ctx._pathObsSeq || 0) === pathObsBefore &&
              (ctx._sinkObsSeq || 0) === sinkObsBefore &&
              cbsAfter === cbsBefore && !freshStrengthenedPath);
        // Projected-path summary invariance: when the callee emitted no
        // sinks/DOM mutations/callbacks/non-projectable prunes, preserved the
        // exit path (and any thrown path is a clean delta over `callerPath`),
        // and did not embed unrelated caller-path symbols into any output
        // formula (e.g. via `guardedFieldFormula`), the summary depends ONLY on
        // the projection of `callerPath` onto the symbols actually tested inside
        // the callee (`calleeBranchSyms`). By disjoint-support satisfiability,
        // even caller-path branch prunes over symbols in `calleeBranchSyms` are
        // identically preserved whenever `projectPathKeyForSyms(callerPath, calleeBranchSyms)`
        // matches.
        let projPathInvariant = false;
        let testedSymsForEntry = null;
        let projPathKeyForEntry = '';
        if (!strictPathInvariant && thrownPathClean &&
            (ctx._sinkObsSeq || 0) === sinkObsBefore &&
            cbsAfter === cbsBefore && !freshStrengthenedPath &&
            (!splitSummaries || splitAllCleanDelta)) {
          const sameExitP = splitSummaries || calleeResult.alwaysThrows ||
            freshExitPath === callerPath ||
            (callerPath && freshExitPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshExitPath)));
          if (sameExitP) {
            const pKey = projectPathKeyForSyms(callerPath, calleeBranchSyms);
            if (pKey !== null) {
              let leaksForeign = false;
              if (callerPath && callerPath.sorts) {
                let foreignSyms = null;
                for (const sn in callerPath.sorts) {
                  if (!calleeBranchSyms.has(sn)) {
                    if (!foreignSyms) foreignSyms = new Set();
                    foreignSyms.add(sn);
                  }
                }
                if (foreignSyms) {
                  const dropInputValSyms = (v) => {
                    if (!v || v.kind === D.V.BOTTOM || foreignSyms.size === 0) return;
                    if (v.formula && v.formula.sorts) {
                      for (const sn in v.formula.sorts) foreignSyms.delete(sn);
                    }
                    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                      for (let i = 0; i < v.variants.length; i++) dropInputValSyms(v.variants[i]);
                    }
                  };
                  if (thisValue) dropInputValSyms(thisValue);
                  if (effectiveArgs) {
                    for (let ai = 0; ai < effectiveArgs.length; ai++) dropInputValSyms(effectiveArgs[ai]);
                  }
                  if (slotReadSnap) {
                    for (let si = 1; si < slotReadSnap.length; si += 2) dropInputValSyms(slotReadSnap[si]);
                  }
                  if (readSnap && foreignSyms.size > 0) {
                    for (let si = 1; si < readSnap.length; si += 2) {
                      const rc = readSnap[si];
                      if (!rc) continue;
                      for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                        const m = rc[D.CELL_VALUE_MAPS[mi]];
                        if (!m) continue;
                        for (const fk in m) dropInputValSyms(m[fk]);
                      }
                      if (foreignSyms.size === 0) break;
                    }
                  }
                  if (fieldReadSnap && foreignSyms.size > 0) {
                    for (let fi = 0; fi < fieldReadSnap.length; fi += 3) {
                      const rc = fieldReadSnap[fi + 1];
                      const fns = fieldReadSnap[fi + 2];
                      if (!rc) continue;
                      for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                        const mName = D.CELL_VALUE_MAPS[mi];
                        const m = rc[mName];
                        if (!m) continue;
                        if (mName === 'fields') {
                          for (let k = 0; k < fns.length; k++) dropInputValSyms(m[fns[k]]);
                        } else {
                          for (const fk in m) dropInputValSyms(m[fk]);
                        }
                      }
                      if (foreignSyms.size === 0) break;
                    }
                  }
                }
                if (foreignSyms && foreignSyms.size > 0) {
                  const hasForeignSym = (sorts) => {
                    if (!sorts) return false;
                    for (const sn of foreignSyms) {
                      if (Object.prototype.hasOwnProperty.call(sorts, sn)) return true;
                    }
                    return false;
                  };
                  const formHasForeignIte = (f) => {
                    if (!f || !hasForeignSym(f.sorts)) return false;
                    const ast = SMT.astOf(f);
                    if (!ast) return true;
                    const st = [ast];
                    while (st.length > 0) {
                      const n = st.pop();
                      if (!n) continue;
                      if (n.op === 'ite') return true;
                      if (Array.isArray(n.args)) {
                        for (let ai = 0; ai < n.args.length; ai++) st.push(n.args[ai]);
                      }
                    }
                    return false;
                  };
                  const valLeaks = (v) => {
                    if (!v || v.kind === D.V.BOTTOM) return false;
                    if (v.formula && formHasForeignIte(v.formula)) return true;
                    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                      for (let i = 0; i < v.variants.length; i++) if (valLeaks(v.variants[i])) return true;
                    }
                    return false;
                  };
                  const patchLeaks = (patch) => {
                    if (!patch) return false;
                    for (const cell of patch.values()) {
                      if (!cell) continue;
                      for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                        const m = cell[D.CELL_VALUE_MAPS[mi]];
                        if (!m) continue;
                        for (const fk in m) if (valLeaks(m[fk])) return true;
                      }
                    }
                    return false;
                  };
                  const fieldPatchLeaks = (fPatch) => {
                    if (!fPatch) return false;
                    for (const delta of fPatch.values()) {
                      if (!delta || !delta.entries) continue;
                      for (let ei = 0; ei < delta.entries.length; ei++) {
                        if (delta.entries[ei].hasVal && valLeaks(delta.entries[ei].val)) return true;
                      }
                    }
                    return false;
                  };
                  if (valLeaks(calleeResult.returnValue) ||
                      valLeaks(calleeResult.thrownValue) ||
                      patchLeaks(writtenPatch) ||
                      fieldPatchLeaks(writtenFieldPatch) ||
                      patchLeaks(thrownPatch) ||
                      fieldPatchLeaks(thrownFieldPatch) ||
                      (thrownPathDelta && hasForeignSym(thrownPathDelta.sorts))) {
                    leaksForeign = true;
                  }
                  if (!leaksForeign && splitSummaries) {
                    for (let bi = 0; bi < splitSummaries.length; bi++) {
                      const sb = splitSummaries[bi];
                      if (valLeaks(sb.value) || patchLeaks(sb.writtenPatch) ||
                          fieldPatchLeaks(sb.writtenFieldPatch) ||
                          (sb.pathDelta && hasForeignSym(sb.pathDelta.sorts))) {
                        leaksForeign = true; break;
                      }
                    }
                  }
                  if (!leaksForeign && cachedExitDynIdx) {
                    for (const dk in cachedExitDynIdx) {
                      const de = cachedExitDynIdx[dk];
                      if (de && de.val && valLeaks(de.val)) { leaksForeign = true; break; }
                    }
                  }
                }
              }
              if (!leaksForeign) {
                projPathInvariant = true;
                testedSymsForEntry = calleeBranchSyms.size > 0 ? calleeBranchSyms : null;
                projPathKeyForEntry = pKey;
              }
            }
          }
        }
        const anyPathAllowed = !exactNoOpFlowReplay && (strictPathInvariant || projPathInvariant);
        const siteFreeEntry = !exactNoOpFlowReplay && !cachedExitDynIdx && effHeapClean && !returnsObjRef && !splitHasHeapOrSiteRef;
        let ctxSideEffects = null;
        if (sideEffBefore) {
          const bpFlipped = !sideEffBefore.bpTouched && !!ctx._builtinProtoTouched;
          const omFlipped = !sideEffBefore.opaqueMeta && !!ctx._opaqueMetaMutated;
          const oneFlipped = !sideEffBefore.opaqueNonEnum && !!ctx._opaqueNonEnumMutated;
          const otsFlipped = !sideEffBefore.opaqueToStringTag && !!ctx._opaqueToStringTagMutated;
          const oanFlipped = !sideEffBefore.opaqueArrayNonIdx && !!ctx._opaqueArrayNonIdxMutated;
          const oasFlipped = !sideEffBefore.opaqueArraySparse && !!ctx._opaqueArraySparseMutated;
          const ojpFlipped = !sideEffBefore.opaqueJsonProp && !!ctx._opaqueJsonPropMutated;
          const ojtFlipped = !sideEffBefore.opaqueJsonTree && !!ctx._opaqueJsonTreeMutated;
          const ojopFlipped = !sideEffBefore.opaqueJsonOrProto && !!ctx._opaqueJsonOrProtoMutated;
          let pwDelta = null;
          if (ctx._protoWrites && ctx._protoWrites.size > 0) {
            for (const [pk, arr] of ctx._protoWrites) {
              if (!arr || arr.length === 0) continue;
              const prevLen = sideEffBefore.pwLens ? (sideEffBefore.pwLens.get(pk) || 0) : 0;
              if (arr.length > prevLen) {
                if (!pwDelta) pwDelta = [];
                pwDelta.push([pk, arr.slice(prevLen)]);
              }
            }
          }
          let jsonEscDelta = null;
          if (ctx._jsonEscapedObjIds && ctx._jsonEscapedObjIds.size > 0) {
            for (const oid of ctx._jsonEscapedObjIds) {
              if (!sideEffBefore.jsonEscIds || !sideEffBefore.jsonEscIds.has(oid)) {
                if (!jsonEscDelta) jsonEscDelta = [];
                jsonEscDelta.push(oid);
              }
            }
          }
          let jsonProtoEscDelta = null;
          if (ctx._jsonOrProtoEscapedObjIds && ctx._jsonOrProtoEscapedObjIds.size > 0) {
            for (const oid of ctx._jsonOrProtoEscapedObjIds) {
              if (!sideEffBefore.jsonProtoEscIds || !sideEffBefore.jsonProtoEscIds.has(oid)) {
                if (!jsonProtoEscDelta) jsonProtoEscDelta = [];
                jsonProtoEscDelta.push(oid);
              }
            }
          }
          if (bpFlipped || omFlipped || oneFlipped || otsFlipped || oanFlipped || oasFlipped || ojpFlipped || ojtFlipped || ojopFlipped ||
              pwDelta || jsonEscDelta || jsonProtoEscDelta) {
            ctxSideEffects = {
              bpTouched: bpFlipped,
              opaqueMeta: omFlipped,
              opaqueNonEnum: oneFlipped,
              opaqueToStringTag: otsFlipped,
              opaqueArrayNonIdx: oanFlipped,
              opaqueArraySparse: oasFlipped,
              opaqueJsonProp: ojpFlipped,
              opaqueJsonTree: ojtFlipped,
              opaqueJsonOrProto: ojopFlipped,
              pwDelta,
              jsonEscDelta,
              jsonProtoEscDelta,
            };
          }
        }
        const readLogFullScan = !!(calleeReadLog && calleeReadLog._fullScan);
        let readKeysSet = null;
        if (!readLogFullScan && !isPureStore) {
          readKeysSet = new Set(calleeReadLog);
          for (const sk of splitExtraFpKeys) readKeysSet.add(sk);
          if (writtenHeapKeys) {
            for (let wi = 0; wi < writtenHeapKeys.length; wi++) readKeysSet.add(writtenHeapKeys[wi]);
          }
          if (thrownHeapKeys) {
            for (let ti = 0; ti < thrownHeapKeys.length; ti++) readKeysSet.add(thrownHeapKeys[ti]);
          }
        }
        const cacheEntry = {
          exitHeap: effHeapClean ? null : rawExitHeap,
          writtenHeapKeys: effHeapClean ? null : writtenHeapKeys,
          writtenPatch,
          writtenFieldPatch,
          deletedKeys,
          thrownPatch,
          thrownFieldPatch,
          readSnap,
          fieldReadSnap,
          readKeysSet,
          readLogFullScan,
          slotReadSnap,
          requiredMutCount: readCellHasRefinedProps ? preEp.mutCount : null,
          _hotIdx: 0,
          mutatedRefinements,
          isPureHit: isPureStore,
          envSnapshot: freshEnvSnapshot,
          returnValue: calleeResult.returnValue,
          thrownValue: calleeResult.thrownValue || null,
          thrownHeap: effThrownClean ? null : rawThrownHeap,
          exitPath: (anyPathAllowed && !freshStrengthenedPath) ? null : freshExitPath,
          thrownPath: anyPathAllowed ? null : freshThrownPath,
          thrownPathDelta: anyPathAllowed ? thrownPathDelta : null,
          paramAddedSan: freshParamAddedSan,
          paramTruth: freshParamTruth,
          splitSummaries,
          testedSyms: testedSymsForEntry,
          projPathKey: projPathKeyForEntry,
          calledFns: calleeCalledFns.size > 0 ? new Set(calleeCalledFns) : null,
          rootHeapUsedFns: calleeRootHeapUsedFns.size > 0 ? new Set(calleeRootHeapUsedFns) : null,
          alwaysThrows: !!calleeResult.alwaysThrows,
          mayThrow: !!calleeResult.mayThrow,
          heapClean: effHeapClean,
          hasCanonKeyOwners: !!(calleeResult && calleeResult.hasCanonKeyOwners),
          deadGcObjIds: calleeDeadGcObjIds,
          stackAllocChecks: (calleeStackAllocObjIds && calleeStackAllocObjIds.length > 0)
            ? (() => {
                const checks = [];
                for (let si = 0; si < calleeStackAllocObjIds.length; si++) {
                  const bid = calleeStackAllocObjIds[si];
                  checks.push(bid, stackAllocMask(state.callStack, bid));
                }
                return checks;
              })()
            : null,
          shrunkArrLength: !!calleeShrunkArrLength,
          exitDynIdx: cachedExitDynIdx,
          ctxSideEffects,
        };
        if (exactNoOpFlowReplay) {
          cacheEntry.exactFlowOnly = true;
          cacheEntry.exactFlowRollbackEpoch = ctx._recRollbackEpoch || 0;
          cacheEntry.exactFlowTaintArr = ctx.taintFlows;
          cacheEntry.exactFlowTaintEnabled = ctx.taintEnabled !== false;
          cacheEntry.exactFlowInputKey = getFlowInputKey();
        }
        const isPassCacheStore = !ancestorCutoffsClean && !!passCacheStoreRf;
        if (isPassCacheStore) {
          cacheEntry.passMeta = {
            hitList: passCacheHitList,
            ancFrameSigs: buildAncFrameSigsMap(ctx, state.callStack, calleeCalledFns, calleeRootHeapUsedFns),
            calledFns: cacheEntry.calledFns,
            siteCtxSuffix: siteFreeEntry ? null : siteContextSuffix(state, true),
            forInKey: activeForInKey,
            topInLoop: !!(state.callStack && state.callStack.length > 0 &&
              state.callStack[state.callStack.length - 1] &&
              state.callStack[state.callStack.length - 1].inLoop),
            ancPass1Cutoff: deferredOwnRecFixpoint,
          };
        }
        let storeTargetMap = calleeFn._summaryCache;
        if (isPassCacheStore) {
          let pcMap = passCacheStoreRf.passCache.get(calleeFn.id);
          if (!pcMap) {
            pcMap = new Map();
            passCacheStoreRf.passCache.set(calleeFn.id, pcMap);
          }
          storeTargetMap = pcMap;
        }
        const putMapSlot = (map, k, entry, appendList) => {
          if (!appendList) { map.set(k, entry); return; }
          const prev = map.get(k);
          if (Array.isArray(prev)) prev.push(entry);
          else if (prev) map.set(k, [prev, entry]);
          else map.set(k, [entry]);
        };
        if (ctx.profiler) {
          profilerRecordSummaryStore(ctx.profiler, calleeFn, { argsFp: cacheArgsFp, epochKey, pathKey, siteId: instr._id });
        }
        const hasStackAllocChecks = !!(cacheEntry.stackAllocChecks && cacheEntry.stackAllocChecks.length > 0);
        if (isPureStore && anyPathAllowed && pureAnyPathKey) {
          putMapSlot(storeTargetMap, pureAnyPathKey, cacheEntry, !!(testedSymsForEntry || isPassCacheStore || hasStackAllocChecks));
        } else {
          putMapSlot(storeTargetMap, storeKey, cacheEntry, !!(isPassCacheStore || hasStackAllocChecks));
        }
        const putFpBucket = (map, fpKey, entry, snap) => {
          let bucket = map.get(fpKey);
          if (!bucket) {
            bucket = { byFirst: null, byFirstField: null, empty: null };
            map.set(fpKey, bucket);
          }
          if (snap.length >= 2) {
            if (!bucket.byFirst) bucket.byFirst = new Map();
            const firstId = snap[0];
            let fpMap = bucket.byFirst.get(firstId);
            if (!fpMap) {
              fpMap = new Map();
              bucket.byFirst.set(firstId, fpMap);
            }
            const firstFp = D.cellCacheFingerprint(snap[1]);
            let list = fpMap.get(firstFp);
            if (!list) {
              list = [];
              fpMap.set(firstFp, list);
            }
            list.push(entry);
          } else if (entry.fieldReadSnap && entry.fieldReadSnap.length >= 3) {
            if (!bucket.byFirstField) bucket.byFirstField = new Map();
            const firstId = entry.fieldReadSnap[0];
            const firstCell = entry.fieldReadSnap[1];
            const firstFields = entry.fieldReadSnap[2];
            const slotKey = firstId + '\0' + firstFields.join('\x1f');
            let fSlot = bucket.byFirstField.get(slotKey);
            if (!fSlot) {
              fSlot = { firstId, fieldNames: firstFields, fpMap: new Map() };
              bucket.byFirstField.set(slotKey, fSlot);
            }
            const firstFp = D.cellFieldsCacheFingerprint(firstCell, firstFields);
            let list = fSlot.fpMap.get(firstFp);
            if (!list) {
              list = [];
              fSlot.fpMap.set(firstFp, list);
            }
            list.push(entry);
          } else {
            if (!bucket.empty) bucket.empty = [];
            bucket.empty.push(entry);
          }
        };
        if (canFpCache && readSnap) {
          const siteFree = siteFreeEntry;
          const fpStoreKey = anyPathAllowed
            ? (siteFree ? fpAnyPBaseKey : fpAnyPSiteKey)
            : (siteFree ? fpBaseKey : fpSiteKey);
          putFpBucket(storeTargetMap, fpStoreKey, cacheEntry, readSnap);
          // Store structural object-arg summary for read-only calls taking freshly
          // allocated plain Object/Array literals so subsequent calls at different
          // literal sites share the cached summary.
          if (!isPassCacheStore && siteFree && effThrownClean && !splitSummaries && !freshEnvSnapshot &&
              !thrownHasCallScopedRef) {
            const sc = getStructCanon();
            if (sc) {
              const otherReadSnap = [];
              for (let si = 0; si < readSnap.length; si += 2) {
                if (!sc.oidToCanon.has(readSnap[si])) {
                  otherReadSnap.push(readSnap[si], readSnap[si + 1]);
                }
              }
              let otherFieldReadSnap = null;
              if (fieldReadSnap && fieldReadSnap.length > 0) {
                for (let fi = 0; fi < fieldReadSnap.length; fi += 3) {
                  if (!sc.oidToCanon.has(fieldReadSnap[fi])) {
                    if (!otherFieldReadSnap) otherFieldReadSnap = [];
                    otherFieldReadSnap.push(fieldReadSnap[fi], fieldReadSnap[fi + 1], fieldReadSnap[fi + 2]);
                  }
                }
              }
              const stKey = anyPathAllowed ? sc.structAnyPKey : sc.structKey;
              let stList = calleeFn._summaryCache.get(stKey);
              if (!stList) {
                stList = [];
                calleeFn._summaryCache.set(stKey, stList);
              }
              stList.push(Object.assign({}, cacheEntry, {
                canonCells: sc.canonCells,
                otherReadSnap,
                otherFieldReadSnap,
              }));
              calleeFn._hasStructCache = true;
            }
          }
        }
        const tryStoreAlpha = (ac, allowPure, allowFp) => {
          if (!ac || cachedExitDynIdx) return;
          const symTable = (ctx && ctx._symbolTable) || null;
          const depCache = new Map();
          const symDepAlpha = (sn) => {
            if (ac.symSet.has(sn)) return true;
            const hit = depCache.get(sn);
            if (hit !== undefined) return hit;
            let cur = sn;
            const guard = new Set();
            let dep = false;
            while (symTable && symTable[cur] && symTable[cur].parent && !guard.has(cur)) {
              guard.add(cur);
              cur = symTable[cur].parent;
              if (ac.symSet.has(cur)) { dep = true; break; }
            }
            depCache.set(sn, dep);
            return dep;
          };
          const formLeaksAlpha = (f) => {
            if (!f || !f.sorts) return false;
            for (const sn in f.sorts) {
              if (symDepAlpha(sn)) return true;
            }
            if (f._indexOfZero && (formLeaksAlpha(f._indexOfZero.haystack) || formLeaksAlpha(f._indexOfZero.needle))) return true;
            if (f._lastIndexOfZero && (formLeaksAlpha(f._lastIndexOfZero.haystack) || formLeaksAlpha(f._lastIndexOfZero.needle))) return true;
            return false;
          };
          // Classify a Formula for alpha output substitution:
          //  0 = mentions no alpha-dependent symbol (no rename needed)
          //  1 = mentions alpha symbols, and every symbol in the formula is
          //      directly in `ac.symSet` (safe closed alpha substitution)
          // -1 = mentions derived/mixed symbols that cannot be closed-renamed
          const classifyFormAlpha = (f) => {
            if (!f || !f.sorts) return 0;
            let hasDirect = false;
            let hasForeign = false;
            for (const sn in f.sorts) {
              if (ac.symSet.has(sn)) hasDirect = true;
              else if (symDepAlpha(sn)) return -1;
              else hasForeign = true;
            }
            const sub = (pair) => {
              if (!pair) return 0;
              const rh = classifyFormAlpha(pair.haystack);
              if (rh === -1) return -1;
              const rn = classifyFormAlpha(pair.needle);
              if (rn === -1) return -1;
              return (rh === 1 || rn === 1) ? 1 : 0;
            };
            const s1 = sub(f._indexOfZero);
            if (s1 === -1) return -1;
            const s2 = sub(f._lastIndexOfZero);
            if (s2 === -1) return -1;
            if (hasDirect || s1 === 1 || s2 === 1) {
              return hasForeign ? -1 : 1;
            }
            return 0;
          };
          const seenVal = new Set();
          const valLeaksAlpha = (root) => {
            if (!root || root.kind === D.V.BOTTOM) return false;
            const st = [root];
            while (st.length > 0) {
              const v = st.pop();
              if (!v || v.kind === D.V.BOTTOM || seenVal.has(v)) continue;
              seenVal.add(v);
              if (v.formula && formLeaksAlpha(v.formula)) return true;
              if (v._keySourceSym && symDepAlpha(v._keySourceSym)) return true;
              if (v.refinedProps) {
                for (const rk in v.refinedProps) if (valLeaksAlpha(v.refinedProps[rk])) return true;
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
            return false;
          };
          const classifyValAlpha = (root) => {
            if (!root || root.kind === D.V.BOTTOM) return 0;
            let status = 0;
            const seen = new Set();
            const st = [root];
            while (st.length > 0) {
              const v = st.pop();
              if (!v || v.kind === D.V.BOTTOM || seen.has(v)) continue;
              seen.add(v);
              if (v._keySourceSym && symDepAlpha(v._keySourceSym)) return -1;
              if (v.refinedProps) {
                for (const rk in v.refinedProps) {
                  if (valLeaksAlpha(v.refinedProps[rk])) return -1;
                }
              }
              if (v.formula) {
                const fc = classifyFormAlpha(v.formula);
                if (fc === -1) return -1;
                if (fc === 1) status = 1;
              }
              if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                for (let i = 0; i < v.variants.length; i++) if (v.variants[i]) st.push(v.variants[i]);
              } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
                for (let i = 0; i < v.captures.length; i++) {
                  const cv = v.captures[i] && v.captures[i].value;
                  if (cv && valLeaksAlpha(cv)) return -1;
                }
              } else if (v.kind === D.V.OPAQUE) {
                if (v.resolutionValue && valLeaksAlpha(v.resolutionValue)) return -1;
                if (v.rejectionValue && valLeaksAlpha(v.rejectionValue)) return -1;
              }
            }
            return status;
          };
          const classifyPatchAlpha = (patch) => {
            if (!patch) return 0;
            let status = 0;
            for (const cell of patch.values()) {
              if (!cell) continue;
              for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                const m = cell[D.CELL_VALUE_MAPS[mi]];
                if (!m) continue;
                for (const fk in m) {
                  const cs = classifyValAlpha(m[fk]);
                  if (cs === -1) return -1;
                  if (cs === 1) status = 1;
                }
              }
            }
            return status;
          };
          const classifyFieldPatchAlpha = (fPatch) => {
            if (!fPatch) return 0;
            let status = 0;
            for (const delta of fPatch.values()) {
              if (!delta || !delta.entries) continue;
              for (let ei = 0; ei < delta.entries.length; ei++) {
                if (delta.entries[ei].hasVal) {
                  const cs = classifyValAlpha(delta.entries[ei].val);
                  if (cs === -1) return -1;
                  if (cs === 1) status = 1;
                }
              }
            }
            return status;
          };
          const patchLeaksAlpha = (patch) => {
            if (!patch) return false;
            for (const cell of patch.values()) {
              if (!cell) continue;
              for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                const m = cell[D.CELL_VALUE_MAPS[mi]];
                if (!m) continue;
                for (const fk in m) if (valLeaksAlpha(m[fk])) return true;
              }
            }
            return false;
          };
          const fieldPatchLeaksAlpha = (fPatch) => {
            if (!fPatch) return false;
            for (const delta of fPatch.values()) {
              if (!delta || !delta.entries) continue;
              for (let ei = 0; ei < delta.entries.length; ei++) {
                if (delta.entries[ei].hasVal && valLeaksAlpha(delta.entries[ei].val)) return true;
              }
            }
            return false;
          };
          let blocked = valLeaksAlpha(cacheEntry.thrownValue) ||
            patchLeaksAlpha(thrownPatch) ||
            fieldPatchLeaksAlpha(thrownFieldPatch) ||
            formLeaksAlpha(cacheEntry.exitPath) ||
            formLeaksAlpha(cacheEntry.thrownPath) ||
            formLeaksAlpha(cacheEntry.thrownPathDelta);
          if (!blocked && freshEnvSnapshot) {
            for (const sk in freshEnvSnapshot) {
              if (valLeaksAlpha(freshEnvSnapshot[sk])) { blocked = true; break; }
            }
          }
          if (blocked) return;
          const wpStatus = classifyPatchAlpha(writtenPatch);
          if (wpStatus === -1) return;
          const wfpStatus = classifyFieldPatchAlpha(writtenFieldPatch);
          if (wfpStatus === -1) return;
          let patchNeedRename = (wpStatus === 1 || wfpStatus === 1);
          const retStatus = classifyValAlpha(cacheEntry.returnValue);
          if (retStatus === -1) return;
          let splitNeedRename = false;
          if (splitSummaries) {
            for (let bi = 0; bi < splitSummaries.length; bi++) {
              const sb = splitSummaries[bi];
              const sbp = classifyPatchAlpha(sb.writtenPatch);
              if (sbp === -1) return;
              const sbfp = classifyFieldPatchAlpha(sb.writtenFieldPatch);
              if (sbfp === -1) return;
              if (sbp === 1 || sbfp === 1) patchNeedRename = true;
              if (!sb.hasCleanDelta && formLeaksAlpha(sb.absPath)) return;
              const sv = classifyValAlpha(sb.value);
              if (sv === -1) return;
              const sp0 = sb.param0 ? classifyValAlpha(sb.param0) : 0;
              if (sp0 === -1) return;
              const spd = sb.pathDelta ? classifyFormAlpha(sb.pathDelta) : 0;
              if (spd === -1) return;
              if (sv === 1 || sp0 === 1 || spd === 1) splitNeedRename = true;
              if (Array.isArray(sb.paramNarrowings)) {
                for (let pi = 0; pi < sb.paramNarrowings.length; pi++) {
                  const spn = classifyValAlpha(sb.paramNarrowings[pi].val);
                  if (spn === -1) return;
                  if (spn === 1) splitNeedRename = true;
                }
              }
            }
          }
          let alphaTestedSyms = testedSymsForEntry;
          let testedAlphaIndices = null;
          if (testedSymsForEntry && testedSymsForEntry.size > 0) {
            let anyAlphaTested = false;
            for (const sn of testedSymsForEntry) {
              if (ac.symToIdx.has(sn)) { anyAlphaTested = true; break; }
            }
            if (anyAlphaTested) {
              const nonAlpha = new Set();
              testedAlphaIndices = [];
              for (const sn of testedSymsForEntry) {
                const aIdx = ac.symToIdx.get(sn);
                if (aIdx !== undefined) testedAlphaIndices.push(aIdx);
                else nonAlpha.add(sn);
              }
              alphaTestedSyms = nonAlpha.size > 0 ? nonAlpha : null;
            }
          }
          let nextRet = cacheEntry.returnValue;
          let nextWP = cacheEntry.writtenPatch;
          let nextWFP = cacheEntry.writtenFieldPatch;
          let nextSplits = cacheEntry.splitSummaries;
          if (retStatus === 1 || splitNeedRename || patchNeedRename) {
            const fwdMap = new Map();
            for (let ai = 0; ai < ac.idxToSym.length; ai++) {
              fwdMap.set(ac.idxToSym[ai], '$ALPHA_' + ai + '$');
            }
            if (retStatus === 1) nextRet = renameValFormulas(cacheEntry.returnValue, fwdMap);
            if (patchNeedRename) {
              nextWP = renamePatchFormulas(cacheEntry.writtenPatch, fwdMap);
              nextWFP = renameFieldPatchFormulas(cacheEntry.writtenFieldPatch, fwdMap);
            }
            if ((splitNeedRename || patchNeedRename) && Array.isArray(cacheEntry.splitSummaries)) {
              nextSplits = cacheEntry.splitSummaries.map((sb) => {
                let nextPn = sb.paramNarrowings;
                if (splitNeedRename && Array.isArray(sb.paramNarrowings)) {
                  nextPn = sb.paramNarrowings.map(pn => ({ pi: pn.pi, val: renameValFormulas(pn.val, fwdMap) }));
                }
                return Object.assign({}, sb, {
                  value: splitNeedRename ? renameValFormulas(sb.value, fwdMap) : sb.value,
                  param0: (splitNeedRename && sb.param0) ? renameValFormulas(sb.param0, fwdMap) : sb.param0,
                  pathDelta: (splitNeedRename && sb.pathDelta) ? SMT.renameSymbols(sb.pathDelta, fwdMap) : sb.pathDelta,
                  paramNarrowings: nextPn,
                  writtenPatch: patchNeedRename ? renamePatchFormulas(sb.writtenPatch, fwdMap) : sb.writtenPatch,
                  writtenFieldPatch: patchNeedRename ? renameFieldPatchFormulas(sb.writtenFieldPatch, fwdMap) : sb.writtenFieldPatch,
                });
              });
            }
          }
          const needClone = alphaTestedSyms !== testedSymsForEntry || !!testedAlphaIndices ||
            retStatus === 1 || splitNeedRename || patchNeedRename;
          const alphaEntry = needClone
            ? Object.assign({}, cacheEntry, {
                returnValue: nextRet,
                writtenPatch: nextWP,
                writtenFieldPatch: nextWFP,
                splitSummaries: nextSplits,
                alphaRetRenamed: retStatus === 1,
                alphaSplitRenamed: splitNeedRename,
                alphaPatchRenamed: patchNeedRename,
                testedSyms: alphaTestedSyms,
                testedAlphaIndices,
              })
            : cacheEntry;
          if (allowPure && ac.pureKey) {
            const apk = (anyPathAllowed && ac.pureAnyPKey) ? ac.pureAnyPKey : ac.pureKey;
            putMapSlot(storeTargetMap, apk, alphaEntry, !!(alphaTestedSyms || isPassCacheStore));
          }
          if (allowFp && readSnap) {
            const afpKey = anyPathAllowed
              ? (siteFreeEntry ? ac.fpAnyPBaseKey : ac.fpAnyPSiteKey)
              : (siteFreeEntry ? ac.fpBaseKey : ac.fpSiteKey);
            putFpBucket(storeTargetMap, afpKey, alphaEntry, readSnap);
          }
          calleeFn._hasAlphaCache = true;
        };
        if (!exactNoOpFlowReplay && (isPureStore || (canFpCache && readSnap))) {
          tryStoreAlpha(getAlphaCanon(), isPureStore, !!(canFpCache && readSnap));
          // Dead / unread parameter masking: when reached blocks of this walk
          // never read one or more formal parameters (or extra trailing args)
          // and `arguments` / direct `eval` / rest params are absent, record
          // the exact used-parameter mask so subsequent calls differing only
          // in unread arguments hit this summary directly.
          if (canParamMask && calleeResult && !calleeResult.partial &&
              calleeResult.blockVariants && calleeFn._blockBodyUse) {
            const params = calleeFn.params;
            const nParams = params.length;
            const usedBits = new Uint8Array(nParams);
            const paramRegToIdx = new Map();
            for (let pi = 0; pi < nParams; pi++) {
              const pr = params[pi];
              if (typeof pr === 'string') paramRegToIdx.set(pr, pi);
              if ((freshParamTruth && freshParamTruth[pi] != null) ||
                  (freshParamAddedSan && freshParamAddedSan[pi])) {
                usedBits[pi] = 1;
              }
            }
            if (Array.isArray(splitSummaries)) {
              for (let si = 0; si < splitSummaries.length; si++) {
                const sb = splitSummaries[si];
                if (!sb) continue;
                if (sb.param0 && nParams > 0) usedBits[0] = 1;
                if (Array.isArray(sb.paramNarrowings)) {
                  for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
                    const pn = sb.paramNarrowings[ni];
                    if (pn && typeof pn.pi === 'number' && pn.pi >= 0 && pn.pi < nParams) {
                      usedBits[pn.pi] = 1;
                    }
                  }
                }
              }
            }
            if (freshEnvSnapshot && calleeFn._finalSlotRegs) {
              for (const sk in freshEnvSnapshot) {
                const pi = paramRegToIdx.get(calleeFn._finalSlotRegs[sk]);
                if (pi !== undefined) usedBits[pi] = 1;
              }
            }
            if (Array.isArray(calleeFn.returns)) {
              for (let ri = 0; ri < calleeFn.returns.length; ri++) {
                const pi = paramRegToIdx.get(calleeFn.returns[ri]);
                if (pi !== undefined) usedBits[pi] = 1;
              }
            }
            const bvMap = calleeResult.blockVariants;
            const takenEdges = calleeResult.takenEdges || null;
            const bodyUseMap = calleeFn._blockBodyUse;
            const blockPhisMap = calleeFn._blockPhis;
            for (const [bid, vars] of bvMap) {
              if (!vars || vars.length === 0) continue;
              const bu = bodyUseMap.get(bid);
              if (bu && bu.size > 0) {
                for (let pi = 0; pi < nParams; pi++) {
                  if (!usedBits[pi] && bu.has(params[pi])) usedBits[pi] = 1;
                }
              }
              const phis = blockPhisMap && blockPhisMap.get(bid);
              if (phis && phis.length > 0) {
                for (let fi = 0; fi < phis.length; fi++) {
                  const incList = phis[fi].incoming;
                  if (!incList) continue;
                  for (let ii = 0; ii < incList.length; ii++) {
                    const inc = incList[ii];
                    const edgeTaken = takenEdges ? takenEdges.has(inc.pred + '\0' + bid) : bvMap.has(inc.pred);
                    if (inc && typeof inc.value === 'string' && edgeTaken) {
                      const pi = paramRegToIdx.get(inc.value);
                      if (pi !== undefined) usedBits[pi] = 1;
                    }
                  }
                }
              }
            }
            let maskStr = '';
            let hasNewZero = false;
            for (let pi = 0; pi < nParams; pi++) {
              if (usedBits[pi]) maskStr += '1';
              else {
                maskStr += '0';
                if (!(staticUsedParams && pi < staticUsedParams.length && !staticUsedParams[pi])) {
                  hasNewZero = true;
                }
              }
            }
            if (hasNewZero || recFpParts.extraArgsPart.length > 0) {
              if (!calleeFn._usedParamMasks) calleeFn._usedParamMasks = new Set();
              calleeFn._usedParamMasks.add(maskStr);
              const mArgsFp = buildMaskedArgsFp(maskStr);
              const mEp = buildMaskedEpochKey(maskStr);
              let maskedPureOk = effHeapClean && !cachedExitDynIdx && !extraArgsTag && !returnsObjRef && !slotReadSnap && !splitHasHeapOrSiteRef &&
                !eff.readsGlobalHeap && !ctx._builtinProtoTouched &&
                (noThisSafe || !valueHasHeapHandle(thisValue));
              if (maskedPureOk) {
                for (let pi = 0; pi < nParams; pi++) {
                  if (usedBits[pi] && valueHasHeapHandle(D.getReg(calleeInit, params[pi]))) {
                    maskedPureOk = false;
                    break;
                  }
                }
              }
              if (maskedPureOk && closureCaptures) {
                for (let ci = 0; ci < closureCaptures.length; ci++) {
                  const c = closureCaptures[ci];
                  if (c && c.innerReg != null && valueHasHeapHandle(D.getReg(calleeInit, c.innerReg))) {
                    maskedPureOk = false;
                    break;
                  }
                }
              }
              if (maskedPureOk) {
                const mpKey = anyPathAllowed
                  ? ('mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp)
                  : ('mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp);
                putMapSlot(storeTargetMap, mpKey, cacheEntry, !!(testedSymsForEntry || isPassCacheStore || hasStackAllocChecks));
              } else if (canFpCache && readSnap) {
                const siteSfx = '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
                const mFpBase = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp;
                const mFpAnyP = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp;
                const mFpKey = anyPathAllowed
                  ? (siteFreeEntry ? mFpAnyP : (mFpAnyP + siteSfx))
                  : (siteFreeEntry ? mFpBase : (mFpBase + siteSfx));
                putFpBucket(storeTargetMap, mFpKey, cacheEntry, readSnap);
              }
              tryStoreAlpha(
                buildAlphaCanonFor(maskStr, maskedPureOk, mEp),
                maskedPureOk,
                !maskedPureOk && !!(canFpCache && readSnap)
              );
            }
          }
        }
        } else if (ctx.profiler) {
          profilerRecordSummaryStoreSkip(ctx.profiler, calleeFn, skipSplitStoreReason || 'skipSplitStore');
        }
      } else if (ctx.profiler) {
        const reason = !cacheAllowed ? 'ineligible'
          : (!ancestorCutoffsClean && !passCacheStoreRf) ? 'multiAncestorCutoff'
          : (dynIdxBypassCache || calleeHitEntryDynIdx) ? 'dynIdxBypass'
          : exitDynBlocksCache ? 'exitDynIdx'
          : !(calleeResult && calleeResult.exitState) ? 'noExitState'
          : flowsAfter !== flowsBefore ? 'flowsEmitted'
          : 'other';
        profilerRecordSummaryStoreSkip(ctx.profiler, calleeFn, reason);
      }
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
    if (cacheHit && callerWantsExitSplits && preCallState &&
        calleeResult && Array.isArray(calleeResult.splitSummaries) &&
        calleeResult.splitSummaries.length >= 2) {
      const replayedSplits = [];
      const canBindArgs = !!(instr && Array.isArray(instr.args) &&
        !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
        effectiveArgs && calleeFn.params && calleeFn.params.length > 0);
      const callerDefs = callerFn && callerFn._defs;
      const callerExtraIds = [];
      const seenCallerIds = new Set();
      const collectCallerIds = (v) => {
        if (!v) return;
        if (v.assumptionIds) {
          for (let i = 0; i < v.assumptionIds.length; i++) {
            const id = v.assumptionIds[i];
            if (!seenCallerIds.has(id)) { seenCallerIds.add(id); callerExtraIds.push(id); }
          }
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) collectCallerIds(v.variants[vi]);
        }
      };
      if (thisValue) collectCallerIds(thisValue);
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) collectCallerIds(effectiveArgs[ai]);
      }
      const attachCallerIds = (v) => {
        if (!v || callerExtraIds.length === 0) return v;
        if (!((v.labels && v.labels.size > 0) || (v.assumptionIds && v.assumptionIds.length > 0))) return v;
        const have = new Set(v.assumptionIds || []);
        const add = [];
        for (let i = 0; i < callerExtraIds.length; i++) {
          if (!have.has(callerExtraIds[i])) add.push(callerExtraIds[i]);
        }
        return add.length > 0 ? D.withAssumptionIds(v, (v.assumptionIds || []).concat(add)) : v;
      };
      for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
        const sb = calleeResult.splitSummaries[bi];
        let bPath;
        if (sb.hasCleanDelta) {
          if (parentBranchTestSyms && sb.pathDelta && sb.pathDelta.sorts) {
            for (const sn in sb.pathDelta.sorts) parentBranchTestSyms.add(sn);
          }
          bPath = sb.pathDelta
            ? (callerPath ? SMT.mkAnd(callerPath, sb.pathDelta) : sb.pathDelta)
            : callerPath;
        } else {
          ctx._sinkObsSeq = (ctx._sinkObsSeq || 0) + 1;
          bPath = sb.absPath;
        }
        if (bPath && bPath.value && bPath.value.kind === 'bool') {
          if (bPath.value.val === false) {
            if (callerPath !== null) {
              ctx._pathPrunedSeq = (ctx._pathPrunedSeq || 0) + 1;
              if (callerPath.incompatible || (sb.pathDelta && sb.pathDelta.incompatible)) {
                ctx._sinkObsSeq = (ctx._sinkObsSeq || 0) + 1;
              }
            }
            continue;
          }
          if (bPath.value.val === true) bPath = null;
        }
        if (bPath && bPath !== callerPath && ctx.solverCheckPathSat &&
            SMT.hasSym(bPath) && !bPath.incompatible && !SMT.tryWitnessSat(bPath)) {
          const verdict = await ctx.solverCheckPathSat(bPath);
          if (verdict === 'unsat') {
            if (callerPath !== null) {
              ctx._pathPrunedSeq = (ctx._pathPrunedSeq || 0) + 1;
              if (callerPath.incompatible || (sb.pathDelta && sb.pathDelta.incompatible)) {
                ctx._sinkObsSeq = (ctx._sinkObsSeq || 0) + 1;
              }
            }
            continue;
          }
        }
        let vs = preCallState;
        const hasThrownPatch = !!((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
          (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0));
        const hasDistinctThrownPath = !!(calleeThrownPath && calleeThrownPath !== callerPath);
        const isolateThrowSplit = !calleeFn.isAsync &&
          (calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM)) &&
          (hasThrownPatch || hasDistinctThrownPath);
        if ((sb.writtenPatch && sb.writtenPatch.size > 0) ||
            (sb.writtenFieldPatch && sb.writtenFieldPatch.size > 0) ||
            (sb.deletedKeys && sb.deletedKeys.length > 0)) {
          let nextVh = D.overlayWithoutReadLog(vs.heap);
          if (sb.writtenPatch && sb.writtenPatch.size > 0) {
            nextVh = D.overlayMergeMap(nextVh, sb.writtenPatch);
          }
          if (sb.writtenFieldPatch && sb.writtenFieldPatch.size > 0) {
            nextVh = applyFieldDeltaMapToHeap(nextVh, sb.writtenFieldPatch);
          }
          if (sb.deletedKeys && sb.deletedKeys.length > 0) {
            for (let di = 0; di < sb.deletedKeys.length; di++) {
              nextVh = D.overlaySet(nextVh, sb.deletedKeys[di], undefined);
            }
          }
          if (parentReadLog !== undefined) nextVh = D.overlayWithReadLog(nextVh, parentReadLog);
          vs = D.withHeap(vs, nextVh);
        }
        if (bPath !== vs.path) vs = D.withPath(vs, bPath);
        if (canBindArgs && sb.paramNarrowings && sb.paramNarrowings.length > 0) {
          for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
            const { pi, val } = sb.paramNarrowings[ni];
            if (pi >= instr.args.length) continue;
            const argReg = instr.args[pi];
            if (argReg == null) continue;
            const origArg = effectiveArgs[pi];
            if (!origArg || D.getReg(preCallState, argReg) !== origArg) continue;
            if (isValidParamNarrowing(val, origArg, preCallState.heap, ctx.typeDB)) {
              let nv = val;
              const origIds = [];
              const seenOid = new Set();
              const collectOrigIds = (v) => {
                if (!v) return;
                if (v.assumptionIds) {
                  for (let i = 0; i < v.assumptionIds.length; i++) {
                    const id = v.assumptionIds[i];
                    if (!seenOid.has(id)) { seenOid.add(id); origIds.push(id); }
                  }
                }
                if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                  for (let vi = 0; vi < v.variants.length; vi++) collectOrigIds(v.variants[vi]);
                }
              };
              collectOrigIds(origArg);
              if (origIds.length > 0) {
                const have = new Set(nv.assumptionIds || []);
                const add = origIds.filter(id => !have.has(id));
                if (add.length > 0) nv = D.withAssumptionIds(nv, (nv.assumptionIds || []).concat(add));
              }
              vs = D.setReg(vs, argReg, nv);
              if (callerDefs) {
                vs = refineClosureCellIfRead(vs, callerDefs, argReg, nv);
                if (nv.sanitizedFor && nv.sanitizedFor.size > 0) {
                  vs = refineImplicitProtoKeyReads(vs, callerDefs, argReg, nv.sanitizedFor);
                }
              }
            }
          }
        }
        if (!calleeFn.isAsync && !isolateThrowSplit) {
          if (thrownValue && thrownValue.kind !== D.V.BOTTOM) {
            vs = D.addPendingThrown(vs, thrownValue);
          } else if (calleeMayThrow) {
            vs = markMayThrow(vs);
          }
        }
        const bVal = attachCallerIds(sb.value || D.concrete(undefined, undefined, loc));
        markEscapedArgsValue(ctx, bVal, true);
        replayedSplits.push({ state: vs, value: bVal, param0: sb.param0 });
      }
      const needReplayThrowSplit = !calleeFn.isAsync &&
        (calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM)) &&
        ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
         (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) ||
         (calleeThrownPath && calleeThrownPath !== callerPath));
      if (needReplayThrowSplit) {
        let throwSplitState = preCallState;
        if ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
            (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0)) {
          let thH = D.overlayWithoutReadLog(throwSplitState.heap);
          if (calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
            thH = D.overlayMergeMap(thH, calleeResult.thrownPatch);
          }
          if (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) {
            thH = applyFieldDeltaMapToHeap(thH, calleeResult.thrownFieldPatch);
          }
          if (parentReadLog !== undefined) thH = D.overlayWithReadLog(thH, parentReadLog);
          throwSplitState = D.withHeap(throwSplitState, thH);
        }
        const effThrownPath = calleeThrownPath || callerPath || null;
        if (effThrownPath !== throwSplitState.path) throwSplitState = D.withPath(throwSplitState, effThrownPath);
        const effErr = (thrownValue && thrownValue.kind !== D.V.BOTTOM)
          ? thrownValue
          : D.opaque([], 'Error', loc);
        throwSplitState = D.setDefiniteThrow(D.addPendingThrown(throwSplitState, effErr, ctx.typeDB), true);
        replayedSplits.push({ state: throwSplitState, value: D.bottom(), param0: null });
      }
      const finalReplayed = coalesceSplitsForCaller(
        replayedSplits, callerFn, instr ? instr.dest : null, preCallState.heap, ctx.typeDB
      );
      if (finalReplayed.length >= 2) {
        return { state, value: returnValue, splitOutputs: finalReplayed };
      }
      if (finalReplayed.length === 1) {
        return { state: finalReplayed[0].state, value: finalReplayed[0].value };
      }
    }
    if (callerWantsExitSplits && preCallState &&
        calleeResult && Array.isArray(calleeResult.exitVariants) &&
        Array.isArray(calleeResult.exitVariantReturns) &&
        calleeResult.exitVariants.length === calleeResult.exitVariantReturns.length) {
      const splitOutputs = [];
      const splitBucketMap = new Map();
      const capturedKeys = calleeFn._finalSlotRegs ? getCapturedSlotKeySet(ctx) : null;
      const coldHasThrownHeap = !!(calleeResult.thrownHeap && calleeResult.thrownHeap !== preCallHeap &&
        !isEmptyOverlayOver(calleeResult.thrownHeap, preCallHeap));
      const coldIsolateThrow = !calleeFn.isAsync &&
        (calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM)) &&
        (coldHasThrownHeap || (calleeThrownPath && calleeThrownPath !== callerPath));
      const splitDiscKeyFor = (ev, vs, vv, evDyn, splitParam0) => {
        let retKey;
        if (!vv || vv.kind === D.V.BOTTOM) {
          retKey = 'B';
        } else if (vv.kind === D.V.CONCRETE) {
          retKey = 'C:' + typeof vv.value + ':' + String(vv.value);
        } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
          retKey = 'O:' + vv.values.map(x => typeof x + ':' + String(x)).sort().join(',');
        } else if (vv.kind === D.V.OBJECT && vv.objId && ev.heap) {
          const rc = D.overlayGet(ev.heap, vv.objId);
          if (rc && rc.kind === 'Array') {
            const lv = rc.fields && rc.fields.length;
            retKey = 'A:' + (lv && lv.kind === D.V.CONCRETE && lv.value === 0 ? '0' : 'nz');
          } else {
            retKey = 'R:' + vv.objId;
          }
        } else if (vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD) {
          retKey = 'F:' + D.valueFingerprint(vv, true);
        } else {
          retKey = 'V:' + String(D.truthiness(vv)) + ':' + (vv.typeName || vv.kind);
        }
        const retLbl = (vv && vv.labels && vv.labels.size > 0) ? Array.from(vv.labels).sort().join(',') : '';
        const retSan = (vv && vv.sanitizedFor && vv.sanitizedFor.size > 0) ? Array.from(vv.sanitizedFor).sort().join(',') : '';
        const retForm = (vv && vv.formula && vv.formula.expr) ? vv.formula.expr : '';
        let pKey = '';
        if (calleeFn.params && calleeFn.params.length > 0) {
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            if (pi === calleeFn.restParamIndex) continue;
            const pv = D.getReg(ev, calleeFn.params[pi]);
            const pLbl = (pv && pv.labels && pv.labels.size > 0) ? Array.from(pv.labels).sort().join(',') : '';
            const pSan = (pv && pv.sanitizedFor && pv.sanitizedFor.size > 0) ? Array.from(pv.sanitizedFor).sort().join(',') : '';
            if (pLbl || pSan) pKey += '|s' + pi + '=' + pLbl + '/' + pSan;
          }
        }
        if (splitChangedParamIndices && calleeFn.params && splitChangedParamIndices.length > 1) {
          for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
            const pi = splitChangedParamIndices[ci];
            const pv = D.getReg(ev, calleeFn.params[pi]);
            pKey += '|' + pi + '=' + (pv ? paramSplitFp(pv) : '');
          }
        } else if (hasParamCallabilitySplit && splitChangedParamIndices && calleeFn.params) {
          for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
            const pi = splitChangedParamIndices[ci];
            const pv = D.getReg(ev, calleeFn.params[pi]);
            const ct = paramCallabilityTag(pv, ctx.typeDB);
            if (ct) pKey += '|pt' + pi + '=' + ct;
          }
        }
        let oKey = '';
        if (splitDiscPropPairs && ev.heap) {
          for (let oi = 0; oi < splitDiscPropPairs.length; oi++) {
            const { oid, k } = splitDiscPropPairs[oi];
            const oc = D.overlayGet(ev.heap, oid);
            const hasK = !!(oc && oc.fields && Object.prototype.hasOwnProperty.call(oc.fields, k));
            const isMa = !!(oc && oc.maybeAbsentFields && oc.maybeAbsentFields.has(k));
            if (hasK && !isMa) {
              const fv = oc.fields[k];
              if (k === 'length' && oc.kind === 'Array') {
                oKey += '|' + oid + '.length=' + (fv && fv.kind === D.V.CONCRETE && fv.value === 0 ? '0' : 'nz');
              } else {
                oKey += '|' + oid + '.' + k + '=' + D.valueFingerprint(fv, true);
              }
            } else {
              oKey += '|' + oid + '.' + k + '=' + (hasK ? '?' : '-');
            }
          }
        }
        let dKey = '';
        if (evDyn && evDyn.length > 0) {
          const dp = new Array(evDyn.length);
          for (let di = 0; di < evDyn.length; di++) {
            dp[di] = evDyn[di].key + '=' + D.valueFingerprint(evDyn[di].entry.val, true);
          }
          dp.sort();
          dKey = dp.join(';');
        }
        const thKey = D.isDefiniteThrow(vs) ? 'DT' : (D.mayThrow(vs) ? 'MT' : 'NT');
        return retKey + '\x01' + retLbl + '\x01' + retSan + '\x01' + retForm +
          '\x01' + pKey + '\x01' + oKey + '\x01' + dKey + '\x01' + thKey;
      };
      for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
        const ev = calleeResult.exitVariants[vi];
        if (!ev) continue;
        let vs = preCallState;
        const rawVh = ev.heap ? D.overlayWithoutReadLog(ev.heap) : null;
        if (rawVh && !isEmptyOverlayOver(rawVh, preCallState.heap)) {
          const nextVh = parentReadLog !== undefined
            ? D.overlayWithReadLog(rawVh, parentReadLog)
            : rawVh;
          vs = D.withHeap(vs, nextVh);
        }
        if (calleeFn._finalSlotRegs) {
          let vEnvSnap = null;
          for (const sk in calleeFn._finalSlotRegs) {
            if (capturedKeys && !capturedKeys.has(sk)) continue;
            const sv = D.getReg(ev, calleeFn._finalSlotRegs[sk]);
            if (sv && sv.kind !== D.V.BOTTOM) {
              if (!vEnvSnap) vEnvSnap = Object.create(null);
              vEnvSnap[sk] = sv;
            }
          }
          if (vEnvSnap) {
            const existingEnv = D.overlayGet(vs.heap, calleeEnvCellId);
            const envFields = existingEnv && existingEnv.fields
              ? Object.assign(Object.create(null), existingEnv.fields)
              : Object.create(null);
            for (const sk in vEnvSnap) {
              const sv = vEnvSnap[sk];
              envFields[sk] = envFields[sk] ? D.join(envFields[sk], sv) : sv;
            }
            vs = writeHeapCell(vs, calleeEnvCellId, Object.freeze({
              kind: 'Env',
              fields: Object.freeze(envFields),
              typeName: null,
              origin: loc,
            }));
          }
        }
        if (ev.path !== vs.path) {
          vs = D.withPath(vs, ev.path);
        }
        if (calleeFn.params && calleeFn.params.length > 0 && effectiveArgs &&
            instr && Array.isArray(instr.args) &&
            !(instr.spreadIndices && instr.spreadIndices.length > 0)) {
          const callerDefs = callerFn && callerFn._defs;
          for (let pi = 0; pi < calleeFn.params.length && pi < instr.args.length; pi++) {
            if (pi === calleeFn.restParamIndex) continue;
            const argReg = instr.args[pi];
            if (argReg == null) continue;
            const origArg = effectiveArgs[pi];
            if (!origArg || D.getReg(preCallState, argReg) !== origArg) continue;
            const evParam = D.getReg(ev, calleeFn.params[pi]);
            if (isValidParamNarrowing(evParam, origArg, ev.heap, ctx.typeDB)) {
              let nv = evParam;
              if (origArg.assumptionIds && origArg.assumptionIds.length > 0) {
                const have = new Set(nv.assumptionIds || []);
                const add = origArg.assumptionIds.filter(id => !have.has(id));
                if (add.length > 0) nv = D.withAssumptionIds(nv, (nv.assumptionIds || []).concat(add));
              }
              vs = D.setReg(vs, argReg, nv);
              if (callerDefs) {
                vs = refineClosureCellIfRead(vs, callerDefs, argReg, nv);
                if (nv.sanitizedFor && nv.sanitizedFor.size > 0) {
                  vs = refineImplicitProtoKeyReads(vs, callerDefs, argReg, nv.sanitizedFor);
                }
              }
            }
          }
        }
        // Rebind callee `dynIdx` AFTER narrowing caller argument registers so
        // `D.setReg` does not invalidate the newly-rebound `(obj, key)` entries
        // proved by the callee exit variant.
        let evDyn = null;
        if (ev && ev.dynIdx) {
          evDyn = rebindDynIdx(ev.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn);
          if (evDyn && evDyn.length > 0) {
            for (let di = 0; di < evDyn.length; di++) {
              vs = D.setDynIdx(vs, evDyn[di].key, evDyn[di].entry);
            }
          }
        }
        if (!calleeFn.isAsync && !coldIsolateThrow) {
          if (thrownValue && thrownValue.kind !== D.V.BOTTOM) {
            vs = D.addPendingThrown(vs, thrownValue);
          } else if (calleeMayThrow) {
            vs = markMayThrow(vs);
          }
        }
        const vv = calleeResult.exitVariantReturns[vi] || D.concrete(undefined, undefined, loc);
        markEscapedArgsValue(ctx, vv, true);
        let splitParam0 = null;
        if (!calleeFn.isAsync && !calleeFn.isGenerator &&
            calleeFn.params && calleeFn.params.length > 0 && calleeFn.restParamIndex !== 0 &&
            effectiveArgs && effectiveArgs[0]) {
          const p0 = D.getReg(ev, calleeFn.params[0]);
          const orig0 = effectiveArgs[0];
          const isClosureCellRef = !!(p0 && p0.kind === D.V.OBJECT && p0.objId && ev.heap &&
            D.overlayGet(ev.heap, p0.objId) && D.overlayGet(ev.heap, p0.objId).kind === 'ClosureCell');
          if (p0 && p0.kind !== D.V.BOTTOM && !isClosureCellRef &&
              (p0 === orig0 || isValidParamNarrowing(p0, orig0, ev.heap, ctx.typeDB))) {
            splitParam0 = p0;
          }
        }
        const bKey = splitDiscKeyFor(ev, vs, vv, evDyn, splitParam0);
        const existingIdx = splitBucketMap.get(bKey);
        if (existingIdx !== undefined) {
          const prev = splitOutputs[existingIdx];
          prev.state = D.joinStates(prev.state, vs, ctx.typeDB);
          prev.value = D.join(prev.value, vv, ctx.typeDB);
          if (prev.param0 && splitParam0 && prev.param0 !== splitParam0) {
            prev.param0 = D.join(prev.param0, splitParam0, ctx.typeDB);
          } else if (!splitParam0) {
            prev.param0 = null;
          }
        } else {
          splitBucketMap.set(bKey, splitOutputs.length);
          splitOutputs.push({ state: vs, value: vv, param0: splitParam0 });
        }
      }
      if (splitOutputs.length >= 2) {
        if (coldIsolateThrow) {
          let throwSplitState = preCallState;
          if (coldHasThrownHeap) {
            const nextThHeap = parentReadLog !== undefined
              ? D.overlayWithReadLog(calleeResult.thrownHeap, parentReadLog)
              : calleeResult.thrownHeap;
            throwSplitState = D.withHeap(throwSplitState, nextThHeap);
          }
          const effThrownPath = calleeThrownPath || callerPath || null;
          if (effThrownPath !== throwSplitState.path) throwSplitState = D.withPath(throwSplitState, effThrownPath);
          const effErr = (thrownValue && thrownValue.kind !== D.V.BOTTOM)
            ? thrownValue
            : D.opaque([], 'Error', loc);
          throwSplitState = D.setDefiniteThrow(D.addPendingThrown(throwSplitState, effErr, ctx.typeDB), true);
          splitOutputs.push({ state: throwSplitState, value: D.bottom(), param0: null });
        }
        const finalSplits = coalesceSplitsForCaller(
          splitOutputs, callerFn, instr ? instr.dest : null, preCallState.heap, ctx.typeDB
        );
        if (finalSplits.length >= 2) {
          return { state, value: returnValue, splitOutputs: finalSplits };
        }
        if (finalSplits.length === 1) {
          return { state: finalSplits[0].state, value: finalSplits[0].value };
        }
      }
    }
    if ((hasStrongerExitPath || hasParamSanPostCond || hasParamTruthPostCond || hasThrownHeapWeakening) && preCallState && normalPostState) {
      const applyParamAddedSan = (st) => {
        let out = st;
        if (hasParamSanPostCond) {
          for (let pi = 0; pi < paramAddedSan.length && pi < instr.args.length; pi++) {
            const added = paramAddedSan[pi];
            if (!added) continue;
            const argReg = instr.args[pi];
            if (argReg == null || D.getReg(preCallState, argReg) !== effectiveArgs[pi]) continue;
            const curVal = D.getReg(out, argReg);
            if (!curVal || curVal.kind === D.V.BOTTOM) continue;
            const merged = curVal.sanitizedFor && curVal.sanitizedFor.size > 0
              ? D.freezeSet([...curVal.sanitizedFor, ...added])
              : added;
            const sanVal = D.withSanitizedFor(curVal, merged);
            out = D.setReg(out, argReg, sanVal);
            if (callerFn && callerFn._defs) {
              out = refineClosureCellIfRead(out, callerFn._defs, argReg, sanVal);
              out = refineImplicitProtoKeyReads(out, callerFn._defs, argReg, merged);
            }
          }
        }
        if (hasParamTruthPostCond && paramTruthArgMap) {
          const callerDefs = callerFn && callerFn._defs;
          const callerBlocks = callerFn && callerFn.cfg && callerFn.cfg.blocks;
          if (callerDefs) {
            for (const [pi, entry] of paramTruthArgMap) {
              const t = paramTruth[pi];
              if (t !== true && t !== false) continue;
              if (entry.reg != null) {
                if (D.getReg(preCallState, entry.reg) !== effectiveArgs[pi]) continue;
                out = refineForBranch(
                  out, entry.reg, callerDefs, t, ctx.typeDB,
                  out._fromBlock || null, callerBlocks || null, ctx.currentBlockId || null, ctx
                );
              } else if (entry.spreadObjId != null) {
                const preCell = D.overlayGet(preCallState.heap, entry.spreadObjId);
                const curCell = D.overlayGet(out.heap, entry.spreadObjId);
                if (preCell && curCell && curCell === preCell) {
                  const patched = D.cellWithMeta(curCell, 'rt:' + entry.spreadIndex, D.concrete(t, 'boolean', loc));
                  out = D.withHeap(out, D.overlaySet(out.heap, entry.spreadObjId, patched));
                }
              }
            }
          }
        }
        if (reboundExitDyn && reboundExitDyn.length > 0 && out !== st) {
          for (let di = 0; di < reboundExitDyn.length; di++) {
            out = D.setDynIdx(out, reboundExitDyn[di].key, reboundExitDyn[di].entry);
          }
        }
        return out;
      };
      const hasThrow = !!(calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM));
      if (!hasThrow) {
        if (hasStrongerExitPath) state = D.withPath(state, calleeExitPath);
        state = applyParamAddedSan(state);
      } else {
        let normalSplitState = hasStrongerExitPath
          ? D.withPath(normalPostState, calleeExitPath)
          : normalPostState;
        normalSplitState = applyParamAddedSan(normalSplitState);
        let throwSplitState = preCallState;
        if (isFpHit && ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
            (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0))) {
          let thH = throwSplitState.heap;
          if (calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
            thH = D.overlayMergeMap(thH, calleeResult.thrownPatch);
          }
          if (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) {
            thH = applyFieldDeltaMapToHeap(thH, calleeResult.thrownFieldPatch);
          }
          throwSplitState = D.withHeap(throwSplitState, thH);
        } else if (calleeResult.thrownHeap && calleeResult.thrownHeap !== preCallHeap &&
            !isEmptyOverlayOver(calleeResult.thrownHeap, preCallHeap)) {
          const nextThHeap = parentReadLog !== undefined
            ? D.overlayWithReadLog(calleeResult.thrownHeap, parentReadLog)
            : calleeResult.thrownHeap;
          throwSplitState = D.withHeap(throwSplitState, nextThHeap);
        }
        const effThrownPath = calleeThrownPath || callerPath || null;
        if (effThrownPath !== throwSplitState.path) {
          throwSplitState = D.withPath(throwSplitState, effThrownPath);
        }
        const effErr = (thrownValue && thrownValue.kind !== D.V.BOTTOM)
          ? thrownValue
          : D.opaque([], 'Error', loc);
        throwSplitState = D.setDefiniteThrow(D.addPendingThrown(throwSplitState, effErr, ctx.typeDB), true);
        return {
          state,
          value: returnValue,
          splitOutputs: [
            { state: normalSplitState, value: returnValue },
            { state: throwSplitState, value: D.bottom() },
          ],
        };
      }
    }
    return { state, value: returnValue };
  }

  // Invoke a dynamic callee Value (used by Function.prototype.call/apply,
  // Array higher-order methods, Promise.then chaining, and Disjunct
  // callee fan-out). Returns `{ state, value }`.
  function objectToStringTagSingle(state, val, db) {
    if (!val) return 'Undefined';
    if (val.typeName === 'Promise' || val._promiseBox || val.resolutionValue !== undefined || val.rejectionValue !== undefined) {
      return 'Promise';
    }
    const target = val;
    if (target.kind === D.V.CONCRETE && target.value === undefined) return 'Undefined';
    if (target.kind === D.V.CONCRETE && target.value === null) return 'Null';
    if (target.kind === D.V.CONCRETE) {
      if (target.value instanceof RegExp ||
          (typeof target.value === 'object' && target.value && typeof target.value.pattern === 'string')) {
        return 'RegExp';
      }
      const tv = typeof target.value;
      if (tv === 'string') return 'String';
      if (tv === 'number') return 'Number';
      if (tv === 'boolean') return 'Boolean';
      if (tv === 'bigint') return 'BigInt';
      return null;
    }
    if (target.kind === D.V.ONE_OF) {
      if (target.typeName === 'string') return 'String';
      if (target.typeName === 'number') return 'Number';
      if (target.typeName === 'boolean') return 'Boolean';
      return null;
    }
    if (target.kind === D.V.INTERVAL) return 'Number';
    if (target.kind === D.V.STR_PATTERN) return 'String';
    if (target.kind === D.V.CLOSURE || target.kind === D.V.BOUND_METHOD || target.boundCall) return 'Function';
    if (target.kind === D.V.KEY_LIST) return 'Array';
    if (target.kind === D.V.OBJECT && target.objId) {
      if (target.objId === 'builtin:Function.prototype') return 'Function';
      if (target.objId === 'builtin:Array.prototype') return 'Array';
      if (target.objId === 'builtin:Number.prototype') return 'Number';
      if (target.objId === 'builtin:String.prototype') return 'String';
      if (target.objId === 'builtin:Boolean.prototype') return 'Boolean';
      const c = D.overlayGet(state.heap, target.objId);
      if (!c) return 'Object';
      if (c.kind === 'Proxy') {
        const chain = resolveProxyChain(state, target, null);
        if (chain.targets.length === 1 && !chain.revoked) {
          const pt = chain.targets[0];
          if (pt && (pt.kind === D.V.CLOSURE || pt.kind === D.V.BOUND_METHOD || pt.boundCall)) return 'Function';
          if (pt && pt.kind === D.V.OBJECT && pt.objId) {
            const pc = D.overlayGet(state.heap, pt.objId);
            if (pc && (pc.kind === 'Array' || pt.typeName === 'Array')) return 'Array';
            if (pc && pc.kind === 'Class') return 'Function';
          }
        }
        return 'Object';
      }
      if (c.kind === 'Array' || target.typeName === 'Array') return 'Array';
      if (c.kind === 'RegExp' || target.typeName === 'RegExp') return 'RegExp';
      if (c.kind === 'Class') return 'Function';
      if (c.kind === 'TypedArray') return c.typeName || target.typeName || 'Uint8Array';
      if (c.kind === 'ArrayBuffer') return c.typeName === 'SharedArrayBuffer' ? 'SharedArrayBuffer' : 'ArrayBuffer';
      if (c.kind === 'DataView') return 'DataView';
      if (c.kind === 'Arguments') return 'Arguments';
      if (c.kind === 'Map' || c.kind === 'Set' || c.kind === 'Date' || c.kind === 'Error' ||
          c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean' ||
          c.kind === 'WeakMap' || c.kind === 'WeakSet' || c.kind === 'WeakRef' ||
          c.kind === 'Generator' || c.kind === 'Iterator' || c.kind === 'URL' || c.kind === 'URLSearchParams' ||
          c.kind === 'Headers' || c.kind === 'FormData' || c.kind === 'Request' ||
          c.kind === 'Response' || c.kind === 'AbortController' || c.kind === 'AbortSignal' ||
          c.kind === 'MessagePort' || c.kind === 'BroadcastChannel' || c.kind === 'TrustedTypePolicy') {
        return c.kind;
      }
      if (c.kind === 'Blob') return c.typeName === 'File' ? 'File' : 'Blob';
      if (c.kind === 'Event') return c.typeName || 'Event';
      return 'Object';
    }
    if (target.kind === D.V.OPAQUE && target.typeName && !(target.typeNames && target.typeNames.size > 1)) {
      if (target.typeName === 'String') return 'String';
      if (target.typeName === 'Boolean') return 'Boolean';
      if (target.typeName === 'Number') return 'Number';
      if (target.typeName === 'BigInt') return 'BigInt';
      if (target.typeName === 'Symbol') return 'Symbol';
      if (target.jsonDecoded || target.jsonOrProto || target.typeName === 'Object') return null;
      if (target.typeName === 'Function') return 'Function';
      if (target.typeName === 'Document') return 'HTMLDocument';
      if (db && dbType(db, target.typeName)) {
        const td = dbType(db, target.typeName);
        if (td && (td.call || td.construct)) return 'Function';
        if (td && td.builtinName) return td.builtinName;
        return target.typeName;
      }
    }
    return null;
  }

  function objectToStringTag(state, val, db) {
    if (val && val.kind === D.V.DISJUNCT && Array.isArray(val.variants) && val.variants.length > 0) {
      let common = null;
      for (let i = 0; i < val.variants.length; i++) {
        const t = objectToStringTagSingle(state, val.variants[i], db);
        if (!t) return null;
        if (common === null) common = t;
        else if (common !== t) return null;
      }
      return common;
    }
    return objectToStringTagSingle(state, val, db);
  }

  async function dispatchBuiltinBoundMethod(ctx, state, instr, effCallee, effThis, effArgs, loc) {
    if (!effCallee || effCallee.kind !== D.V.BOUND_METHOD) return null;
    if (effCallee.namespaceName && effCallee.methodName) {
      const nsRecv = D.opaque([], effCallee.ownerType, loc);
      const nsInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: effCallee.methodName,
        args: (instr && Array.isArray(instr.args)) ? instr.args : [],
        spreadAt: (instr && instr.spreadAt) || null,
        spreadIndices: (instr && instr.spreadIndices) || null,
      };
      const res = await applyBuiltinMethodCall(ctx, state, nsInstr, nsRecv, effArgs, loc, effCallee);
      if (res) return res;
      return null;
    }
    if (effCallee.ownerType === 'Function' && effCallee.methodName === 'toString') {
      const target = unwrapPromiseValue(effThis);
      const bn = TDB.builtinNameOf(ctx.typeDB, target);
      if (bn) {
        return { state, value: D.concrete('function ' + bn + '() { [native code] }', 'string', loc) };
      }
      if (target && target.kind === D.V.BOUND_METHOD && target.methodName) {
        return { state, value: D.concrete('function ' + target.methodName + '() { [native code] }', 'string', loc) };
      }
      return { state, value: D.opaque([], 'String', loc) };
    }
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'toString') {
      const protoHasToStringTag = (pid) => {
        const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
        if (!pc) return false;
        if (pc.symbols && Object.prototype.hasOwnProperty.call(pc.symbols, 'toStringTag')) {
          const tv = pc.symbols.toStringTag;
          const mayBeStr = D.disjunctVariants(tv).some(sv => {
            if (!sv || sv.kind === D.V.BOTTOM) return false;
            if (sv.kind === D.V.CONCRETE) return typeof sv.value === 'string';
            if (sv.kind === D.V.ONE_OF) return Array.isArray(sv.values) && sv.values.some(x => typeof x === 'string');
            if (sv.kind === D.V.INTERVAL || sv.kind === D.V.OBJECT || sv.kind === D.V.CLOSURE || sv.kind === D.V.BOUND_METHOD) return false;
            if (sv.kind === D.V.OPAQUE && sv.typeName && sv.typeName !== 'String') return false;
            return true;
          });
          if (mayBeStr) return true;
        }
        if (pc.symbolGetters && (Object.prototype.hasOwnProperty.call(pc.symbolGetters, 'toStringTag') ||
            Object.prototype.hasOwnProperty.call(pc.symbolGetters, 'any'))) return true;
        if (D.cellMeta(pc, 'anySymbol')) return true;
        if (cellHasCustomProtoForMeta(state, pc, true)) return true;
        return false;
      };
      const vars = D.disjunctVariants(effThis);
      const origHeap = state.heap;
      const rawGroups = (vars.length >= 2 &&
        instr && typeof instr.thisArg === 'string' &&
        D.getReg(state, instr.thisArg) === effThis)
        ? new Map()
        : null;
      const addToBucket = (vr, vTag) => {
        if (!rawGroups) return;
        const bk = (vTag && vTag.kind === D.V.CONCRETE && typeof vTag.value === 'string')
          ? ('c:' + vTag.value)
          : 'other';
        let g = rawGroups.get(bk);
        if (!g) { g = { argVars: [], tagVal: null }; rawGroups.set(bk, g); }
        g.argVars.push(vr);
        g.tagVal = g.tagVal ? D.join(g.tagVal, vTag, ctx.typeDB) : vTag;
      };
      let acc = null;
      let allKnown = vars.length > 0;
      for (let i = 0; i < vars.length; i++) {
        const vr = vars[i];
        let customTagVal = null;
        if (vr && vr.kind === D.V.OBJECT && vr.objId) {
          const vc = D.overlayGet(state.heap, vr.objId);
          if (vc && vc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, vr, 'get');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            const symKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: 'toStringTag' }));
            for (let ti = 0; ti < chain.traps.length; ti++) {
              const tr = chain.traps[ti];
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, symKey, vr], loc);
              state = r.state;
              if (r.value && r.value.kind !== D.V.BOTTOM) {
                customTagVal = customTagVal ? D.join(customTagVal, r.value, ctx.typeDB) : r.value;
              }
            }
            for (let ti = 0; ti < chain.targets.length; ti++) {
              const tv = propLookupForVariant(ctx, state, chain.targets[ti], { propName: 'toStringTag', propKind: 'symbol' }, loc);
              if (tv && tv.kind !== D.V.BOTTOM) {
                customTagVal = customTagVal ? D.join(customTagVal, tv, ctx.typeDB) : tv;
              }
            }
          } else {
            customTagVal = propLookupForVariant(ctx, state, vr, { propName: 'toStringTag', propKind: 'symbol' }, loc);
          }
        }
        if (customTagVal && customTagVal.kind === D.V.CONCRETE && typeof customTagVal.value === 'string') {
          let v = D.concrete('[object ' + customTagVal.value + ']', 'string', loc, customTagVal.labels);
          if (customTagVal.assumptionIds && customTagVal.assumptionIds.length > 0) {
            v = D.withAssumptionIds(v, customTagVal.assumptionIds);
          }
          acc = acc ? D.join(acc, v) : v;
          addToBucket(vr, v);
          continue;
        }
        if (customTagVal && (customTagVal.typeName === 'String' || customTagVal.kind === D.V.STR_PATTERN ||
            (customTagVal.kind === D.V.ONE_OF && customTagVal.typeName === 'string'))) {
          const v = D.opaque(customTagVal.assumptionIds || [], 'String', loc, customTagVal.labels);
          acc = acc ? D.join(acc, v) : v;
          addToBucket(vr, v);
          continue;
        }
        const tag = objectToStringTag(state, vr, ctx.typeDB);
        if (tag) {
          const v = D.concrete('[object ' + tag + ']', 'string', loc);
          acc = acc ? D.join(acc, v) : v;
          addToBucket(vr, v);
          continue;
        }
        if (vr && vr.kind === D.V.ONE_OF && Array.isArray(vr.values) && vr.values.length > 0) {
          const objTagMut = protoHasToStringTag('builtin:Object.prototype');
          const tagSet = new Set();
          let ok = true;
          for (let vi = 0; vi < vr.values.length; vi++) {
            const elem = vr.values[vi];
            if (elem === undefined) { tagSet.add('[object Undefined]'); continue; }
            if (elem === null) { tagSet.add('[object Null]'); continue; }
            const te = typeof elem;
            if (te === 'boolean' && !objTagMut && !protoHasToStringTag('builtin:Boolean.prototype')) {
              tagSet.add('[object Boolean]');
            } else if (te === 'number' && !objTagMut && !protoHasToStringTag('builtin:Number.prototype')) {
              tagSet.add('[object Number]');
            } else if (te === 'string' && !objTagMut && !protoHasToStringTag('builtin:String.prototype')) {
              tagSet.add('[object String]');
            } else if (te === 'bigint' && !objTagMut && !protoHasToStringTag('builtin:BigInt.prototype')) {
              tagSet.add('[object BigInt]');
            } else if ((elem instanceof RegExp || (te === 'object' && elem && typeof elem.pattern === 'string')) &&
                       !objTagMut && !protoHasToStringTag('builtin:RegExp.prototype')) {
              tagSet.add('[object RegExp]');
            } else {
              ok = false;
              break;
            }
          }
          if (ok && tagSet.size > 0) {
            const tags = Array.from(tagSet);
            const v = tags.length === 1 ? D.concrete(tags[0], 'string', loc) : D.oneOf(tags, 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            continue;
          }
        }
        if (vr && vr.kind === D.V.OPAQUE && vr.typeNames && vr.typeNames.size > 0) {
          const objTagMut = protoHasToStringTag('builtin:Object.prototype');
          const objTagClean = !objTagMut && !protoHasToStringTag('builtin:Array.prototype');
          const isJsonOrProto = !!(vr.jsonDecoded || vr.jsonOrProto) && !(ctx && ctx._opaqueToStringTagMutated);
          const tagSet = new Set();
          let ok = true;
          for (const tn of vr.typeNames) {
            if (tn === 'Array' && objTagClean && isJsonOrProto) {
              tagSet.add('[object Array]');
            } else if (tn === 'Object' && objTagClean && isJsonOrProto) {
              tagSet.add('[object Object]');
              if (!vr.notArray) tagSet.add('[object Array]');
            } else if (tn === 'Function' && objTagClean && !protoHasToStringTag('builtin:Function.prototype') &&
                       !(ctx && ctx._opaqueToStringTagMutated)) {
              tagSet.add('[object Function]');
            } else if (tn === 'String' && !objTagMut && !protoHasToStringTag('builtin:String.prototype')) {
              tagSet.add('[object String]');
            } else if (tn === 'Number' && !objTagMut && !protoHasToStringTag('builtin:Number.prototype')) {
              tagSet.add('[object Number]');
            } else if (tn === 'Boolean' && !objTagMut && !protoHasToStringTag('builtin:Boolean.prototype')) {
              tagSet.add('[object Boolean]');
            } else if (tn === 'BigInt' && !objTagMut && !protoHasToStringTag('builtin:BigInt.prototype')) {
              tagSet.add('[object BigInt]');
            } else if (tn === 'Symbol' && !objTagMut && !protoHasToStringTag('builtin:Symbol.prototype')) {
              tagSet.add('[object Symbol]');
            } else if (tn === 'Null') {
              tagSet.add('[object Null]');
            } else if (tn === 'Undefined') {
              tagSet.add('[object Undefined]');
            } else {
              ok = false;
              break;
            }
          }
          if (ok && tagSet.size > 0) {
            const tags = Array.from(tagSet);
            const v = tags.length === 1 ? D.concrete(tags[0], 'string', loc) : D.oneOf(tags, 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            continue;
          }
        }
        if (vr && vr.kind === D.V.OPAQUE && (vr.jsonDecoded || vr.jsonOrProto) && !(ctx && ctx._opaqueToStringTagMutated)) {
          const objTagClean = !protoHasToStringTag('builtin:Object.prototype') &&
            !protoHasToStringTag('builtin:Array.prototype');
          if (vr.typeName === 'Array' && objTagClean) {
            const v = D.concrete('[object Array]', 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            continue;
          }
          if (vr.typeName === 'Object' && objTagClean) {
            const v = vr.notArray
              ? D.concrete('[object Object]', 'string', loc)
              : D.oneOf(['[object Object]', '[object Array]'], 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            continue;
          }
          if (vr.jsonOrProto && vr.typeName === 'Function' && objTagClean && !protoHasToStringTag('builtin:Function.prototype')) {
            const v = D.concrete('[object Function]', 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            continue;
          }
          if (!vr.typeName && objTagClean &&
              !protoHasToStringTag('builtin:String.prototype') &&
              !protoHasToStringTag('builtin:Number.prototype') &&
              !protoHasToStringTag('builtin:Boolean.prototype') &&
              (!vr.jsonOrProto || !protoHasToStringTag('builtin:Function.prototype'))) {
            const baseTags = vr.objectOrNull
              ? ['[object Object]', '[object Array]', '[object Null]']
              : (vr.jsonDecoded
                ? ['[object Object]', '[object Array]', '[object String]', '[object Number]', '[object Boolean]', '[object Null]']
                : ['[object Object]', '[object Array]', '[object Function]', '[object String]', '[object Number]', '[object Boolean]', '[object Null]', '[object Undefined]']);
            let tags = vr.notArray ? baseTags.filter(t => t !== '[object Array]') : baseTags;
            if (vr.notNull) tags = tags.filter(t => t !== '[object Null]');
            const v = tags.length === 1
              ? D.concrete(tags[0], 'string', loc)
              : D.oneOf(tags, 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            addToBucket(vr, v);
            continue;
          }
        }
        allKnown = false;
        if (!rawGroups) break;
        addToBucket(vr, D.opaque([], 'String', loc));
      }
      const joinedVal = (allKnown && acc) ? acc : D.opaque([], 'String', loc);
      if (rawGroups && rawGroups.size >= 2 && state.heap === origHeap && !D.isDefiniteThrow(state)) {
        const thisReg = instr.thisArg;
        const ordered = [];
        const pushKey = (k) => {
          if (rawGroups.has(k)) {
            ordered.push({ key: k, g: rawGroups.get(k) });
            rawGroups.delete(k);
          }
        };
        pushKey('c:[object Object]');
        pushKey('c:[object Array]');
        pushKey('c:[object Function]');
        for (const [k, g] of rawGroups) {
          if (ordered.length < 3) {
            ordered.push({ key: k, g });
          } else {
            let tail = ordered.length === 4 ? ordered[3] : null;
            if (!tail) {
              tail = { key: 'other', g: { argVars: [], tagVal: null } };
              ordered.push(tail);
            }
            for (let ai = 0; ai < g.argVars.length; ai++) tail.g.argVars.push(g.argVars[ai]);
            tail.g.tagVal = tail.g.tagVal ? D.join(tail.g.tagVal, g.tagVal, ctx.typeDB) : g.tagVal;
          }
        }
        if (ordered.length >= 2) {
          const baseState = D.freezeState(state);
          const curFn = (ctx && ctx.module && ctx._currentFnId)
            ? getFunctionById(ctx.module, ctx._currentFnId)
            : null;
          const callerDefs = curFn && curFn._defs;
          const splitOutputs = [];
          for (let oi = 0; oi < ordered.length; oi++) {
            const og = ordered[oi].g;
            const gThis = og.argVars.length === 1 ? og.argVars[0] : D.joinMany(og.argVars, ctx.typeDB);
            let gSt = D.refineReg(baseState, thisReg, gThis);
            if (callerDefs) gSt = refineClosureCellIfRead(gSt, callerDefs, thisReg, gThis);
            splitOutputs.push({ state: gSt, value: og.tagVal });
          }
          const finalToStrSplits = coalesceSplitsForCaller(
            splitOutputs, curFn, instr ? instr.dest : null, baseState.heap, ctx.typeDB
          );
          if (finalToStrSplits.length >= 2) {
            return { state: baseState, value: joinedVal, splitOutputs: finalToStrSplits };
          }
          if (finalToStrSplits.length === 1) {
            return { state: finalToStrSplits[0].state, value: finalToStrSplits[0].value };
          }
        }
      }
      return { state, value: joinedVal };
    }
    // `Object.prototype.valueOf` returns its receiver unchanged.
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'valueOf' && effThis) {
      const recv = unwrapPromiseValue(effThis);
      if (recv && recv.kind !== D.V.BOTTOM &&
          !(recv.kind === D.V.CONCRETE && (recv.value === null || recv.value === undefined))) {
        return { state, value: recv };
      }
    }
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'hasOwnProperty') {
      const recv = unwrapPromiseValue(effThis);
      const rc = (recv && recv.kind === D.V.OBJECT && recv.objId) ? D.overlayGet(state.heap, recv.objId) : null;
      if (!(rc && rc.kind === 'Proxy')) {
        const res = evalObjectHasKey(state, effThis, effArgs[0], false, loc, ctx.typeDB, ctx);
        if (res) return { state, value: res };
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }
    // Any other detached prototype method (`Array.prototype.slice.call(x)`,
    // `String.prototype.trim.call(s)`, `Number.prototype.toFixed.call(n, 2)`,
    // `Function.prototype.bind.call(fn, thisArg)`):
    // run the receiver-typed built-in model with the explicit `this`.
    if (effThis && effCallee.methodName &&
        (effCallee.ownerType !== 'Function' ||
         effCallee.methodName === 'call' ||
         effCallee.methodName === 'apply' ||
         effCallee.methodName === 'bind')) {
      let dispatchThis = effThis;
      if (dispatchThis.kind === D.V.OPAQUE && dispatchThis.jsonDecoded &&
          (!dispatchThis.typeName || dispatchThis.typeName === 'Object') &&
          (effCallee.ownerType === 'String' || effCallee.ownerType === 'Array' ||
           effCallee.ownerType === 'Number' || effCallee.ownerType === 'Boolean')) {
        dispatchThis = Object.freeze(Object.assign({}, dispatchThis, { typeName: effCallee.ownerType }));
      }
      const callThisReg = (instr && instr.thisArg != null && D.getReg(state, instr.thisArg) === effThis)
        ? instr.thisArg
        : ((instr && instr.methodName === 'call' &&
            Array.isArray(instr.args) && instr.args.length >= 1 &&
            !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
            !(instr.spreadAt && instr.spreadAt.length > 0) &&
            instr.args[0] != null && D.getReg(state, instr.args[0]) === effThis)
          ? instr.args[0]
          : null);
      const detachedInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: effCallee.methodName,
        thisArg: callThisReg,
        args: [],
        spreadAt: null,
      };
      // An Array method borrowed for an array-LIKE object
      // (`[].slice.call({0: x, length: 1})`) reads `length` and the
      // index properties: run the Array model on that view.
      if (effCallee.ownerType === 'Array') {
        const view = arrayLikeView(ctx, state, detachedInstr, dispatchThis, loc);
        if (view) {
          const vRes = await applyBuiltinMethodCall(ctx, view.state, detachedInstr, view.value, effArgs, loc, effCallee);
          if (vRes) return vRes;
        }
      }
      const bmRes = await applyBuiltinMethodCall(ctx, state, detachedInstr, dispatchThis, effArgs, loc, effCallee);
      if (bmRes) return bmRes;
    }
    return null;
  }

  // arrayLikeView — the Array an Array.prototype method sees when its
  // receiver is a plain object with a `length` and index properties.
  // Returns `{ state, value }` (a fresh Array holding the indexed
  // elements; exact when `length` is a known integer, otherwise a
  // widened one), or null when the receiver is not such an object —
  // real arrays, `arguments` and typed collections keep their own models.
  function arrayLikeView(ctx, state, instr, recv, loc) {
    const v = unwrapPromiseValue(recv);
    // A host list (`NodeList`, `HTMLCollection`, `FileList`): unknown
    // length, elements of the type the TypeDB says it iterates.
    if (v && v.kind === D.V.OPAQUE && v.typeName && v.typeName !== 'Array') {
      const elemType = iteratedElementTypeForValue(ctx, v);
      if (!elemType) return null;
      const elem = D.opaque(v.assumptionIds || [], elemType, loc, v.labels);
      const hostRes = allocArrayFromValues(ctx, state, instr, 'alv', [elem], null, loc);
      return { state: hostRes.state, value: hostRes.ref };
    }
    if (!v || v.kind !== D.V.OBJECT || !v.objId) return null;
    const cell = D.overlayGet(state.heap, v.objId);
    if (!cell || !cell.fields ||
        (cell.kind !== 'Object' && cell.kind !== 'object' &&
         cell.kind !== 'Arguments' && cell.kind !== 'TypedArray')) {
      return null;
    }
    if (isArrayCell(v, cell) || cell.fields.length === undefined) return null;
    let bufAny = null;
    if (cell.kind === 'TypedArray' && cell.fields.buffer &&
        cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
      const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
      if (bc && bc.kind === 'ArrayBuffer') bufAny = D.cellMeta(bc, 'any') || null;
    }
    const lenV = cell.fields.length;
    const exact = (lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
      Number.isInteger(lenV.value) && lenV.value >= 0) ? lenV.value : null;
    const items = [];
    if (exact !== null) {
      for (let i = 0; i < exact; i++) {
        const fv = cell.fields[String(i)];
        if (fv !== undefined) {
          items.push(fv);
        } else if (cell.kind === 'TypedArray') {
          items.push(bufAny || D.cellMeta(cell, 'any') || D.concrete(0, 'number', loc));
        } else {
          items.push(D.concrete(undefined, undefined, loc));
        }
      }
    } else {
      let joined = bufAny;
      for (const k in cell.fields) {
        if (!/^\d+$/.test(k)) continue;
        joined = joined ? D.join(joined, cell.fields[k]) : cell.fields[k];
      }
      const dyn = D.cellMeta(cell, 'any') || D.cellMeta(cell, 'opaqueSource') || null;
      if (dyn) joined = joined ? D.join(joined, dyn) : dyn;
      if (joined) items.push(joined);
    }
    const res = allocArrayFromValues(ctx, state, instr, 'alv', items, exact, loc);
    return { state: res.state, value: res.ref };
  }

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
