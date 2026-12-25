// transfer/interproc/recursion-helpers.js — pure Tarski recursion fixpoint,
// SCC delegation, exit-split coalescing, static used-param analysis, key-owner
// remapping, and parameter valId helpers extracted from transfer/interproc.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const { effectSummaryOf } = require('../effects.js');
const { getFunctionById, stackHasObjId, callStackAllowsDeepPeerSlots, stateRegsMentionObjId } = require('../primitives.js');
const { buildDefs, computeBlockLiveIn } = require('../../worklist/liveness.js');
const { cwKeyCouldMatchProp } = require('../props/helpers.js');

function stackAllocMask(cs, bid, heap) {
  if (!cs || cs.length === 0) return 0;
  if (!stackHasObjId(cs, bid, heap)) return 0;
  const maxSlots = callStackAllowsDeepPeerSlots(cs) ? 3 : 1;
  for (let slot = 1; slot <= maxSlots; slot++) {
    if (!stackHasObjId(cs, bid + '~' + slot, heap)) return slot;
  }
  return maxSlots + 1;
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

function findOutermostRecFixpointFrame(callStack, funcId, argFnIds, argFnKey, capFnIds) {
  if (!callStack || callStack.length === 0) return null;
  const wantKey = argFnKey != null ? argFnKey : '';
  const wantCapSize = capFnIds ? capFnIds.size : 0;
  let supersetMatch = null;
  for (let i = 0; i < callStack.length; i++) {
    const f = callStack[i];
    if (!f || f.funcId !== funcId || !f.recFixpoint) continue;
    const fKey = f.argFnKey != null ? f.argFnKey : '';
    if (fKey === wantKey) return f;
    if (!supersetMatch) {
      const fCapSize = f.capFnIds ? f.capFnIds.size : 0;
      const capCovers = wantCapSize === 0
        ? (fCapSize === 0)
        : (fCapSize >= wantCapSize && Array.from(capFnIds).every(id => f.capFnIds.has(id)));
      if (!capCovers) continue;
      const wantArgSize = argFnIds ? argFnIds.size : 0;
      const fArgSize = f.argFnIds ? f.argFnIds.size : 0;
      const argCovers = wantArgSize === 0
        ? (fArgSize === 0)
        : (fArgSize >= wantArgSize && Array.from(argFnIds).every(id => f.argFnIds.has(id)));
      if (argCovers && (wantArgSize > 0 || wantCapSize > 0)) supersetMatch = f;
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
    const ancHead = resolveEffectiveHeadRf(anc.recFixpoint);
    if (!ancHead || (!ancHead.cutoffHit && ancHead.pass <= 1 &&
        !(ancHead.sccMembers && ancHead.sccMembers.size > 0))) {
      continue;
    }
    const ancKey = anc.argFnKey != null ? anc.argFnKey : '';
    for (let j = rootIdx + 1; j < callStack.length; j++) {
      const mid = callStack[j];
      if (!mid || mid.funcId !== anc.funcId) continue;
      const midKey = mid.argFnKey != null ? mid.argFnKey : '';
      if (midKey === ancKey) {
        return ancHead;
      }
    }
  }
  return null;
}

function getRootHeapId(ctx, h) {
  if (!h || !ctx || !ctx.alloc) return 0;
  let id = ctx.alloc.rootHeapIds.get(h);
  if (id === undefined) {
    id = (ctx.alloc.rootHeapIdSeq = (ctx.alloc.rootHeapIdSeq || 0) + 1);
    ctx.alloc.rootHeapIds.set(h, id);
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
    (sf.finiteTableKey || '') + '|' +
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
    (sf.thisProgressKey || '') + '|' +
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
    if (v._proxyRevokeTarget && !seen.has(v._proxyRevokeTarget)) {
      seen.add(v._proxyRevokeTarget);
      work.push(v._proxyRevokeTarget);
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

const _paramTableIndexCache = new WeakMap();

// Pure IR inspection: identify parameters `pi` used as dynamic keys in
// `GetIndex(tableExpr, param_pi)` where `tableExpr` is an acyclic pure read
// DAG over captures, other parameters, `this`, constants, globals, `GetProp`,
// and `GetIndex` (e.g. `e[i]`, `a[d]`, `e[i][1][r]`). Cached per IR function
// in a WeakMap (zero mutation of IR objects).
function getParamTableIndexSpecs(fn) {
  if (!fn || !Array.isArray(fn.params) || fn.params.length === 0 || !fn.cfg || !fn.cfg.blocks) {
    return null;
  }
  const cached = _paramTableIndexCache.get(fn);
  if (cached !== undefined) return cached;
  const paramRegToIdx = new Map();
  const knownSourceRegs = new Set();
  for (let pi = 0; pi < fn.params.length; pi++) {
    const r = fn.params[pi];
    if (r != null) {
      paramRegToIdx.set(r, pi);
      knownSourceRegs.add(r);
    }
  }
  if (fn.thisReg != null) knownSourceRegs.add(fn.thisReg);
  if (Array.isArray(fn.captures)) {
    for (let ci = 0; ci < fn.captures.length; ci++) {
      const cap = fn.captures[ci];
      if (cap && cap.innerReg != null) knownSourceRegs.add(cap.innerReg);
    }
  }
  const defOf = new Map();
  const multiDef = new Set();
  for (const block of fn.cfg.blocks.values()) {
    const insns = block && block.instructions;
    if (!insns) continue;
    for (let ii = 0; ii < insns.length; ii++) {
      const ins = insns[ii];
      if (!ins || ins.dest == null) continue;
      if (defOf.has(ins.dest)) {
        multiDef.add(ins.dest);
        defOf.delete(ins.dest);
      } else if (!multiDef.has(ins.dest)) {
        if (ins.op === OP.CONST ||
            (ins.op === OP.GET_GLOBAL && typeof ins.name === 'string') ||
            (ins.op === OP.GET_PROP && !ins.propKind && typeof ins.propName === 'string') ||
            ins.op === OP.GET_INDEX) {
          defOf.set(ins.dest, ins);
        }
      }
    }
  }
  const isPureTableExpr = (rootReg, forbidParamIdx) => {
    if (rootReg == null) return false;
    const stack = [rootReg];
    const visited = new Set();
    while (stack.length > 0) {
      const r = stack.pop();
      if (visited.has(r)) continue;
      visited.add(r);
      if (knownSourceRegs.has(r)) {
        if (paramRegToIdx.get(r) === forbidParamIdx) return false;
        continue;
      }
      const d = defOf.get(r);
      if (!d) return false;
      if (d.op === OP.CONST || d.op === OP.GET_GLOBAL) continue;
      if (d.op === OP.GET_PROP) {
        stack.push(d.object);
      } else if (d.op === OP.GET_INDEX) {
        stack.push(d.object);
        stack.push(d.key);
      } else {
        return false;
      }
    }
    return true;
  };
  let byParam = null;
  for (const block of fn.cfg.blocks.values()) {
    const insns = block && block.instructions;
    if (!insns) continue;
    for (let ii = 0; ii < insns.length; ii++) {
      const ins = insns[ii];
      if (!ins || ins.op !== OP.GET_INDEX) continue;
      let pi = paramRegToIdx.get(ins.key);
      if (pi === undefined) {
        const kd = defOf.get(ins.key);
        if (kd && kd.op === OP.GET_PROP && kd.propName === 'v') {
          pi = paramRegToIdx.get(kd.object);
        }
      }
      if (pi === undefined) continue;
      if (!isPureTableExpr(ins.object, pi)) continue;
      if (!byParam) byParam = new Array(fn.params.length).fill(null);
      let list = byParam[pi];
      if (!list) { list = []; byParam[pi] = list; }
      if (list.indexOf(ins.object) < 0) list.push(ins.object);
    }
  }
  const result = byParam ? { byParam, defOf, knownSourceRegs } : null;
  _paramTableIndexCache.set(fn, result);
  return result;
}

// Finite-table scalar dispatch (exact scalar dual of `preExistingTreeStep`):
// when parameter `ai` receives a concrete key `ca` that is an own property of
// a frozen, finite, non-widened table in the outermost activation's `rootHeap`
// reached via a pure read DAG `tableExpr` in `GetIndex(tableExpr, param_ai)`,
// skipping premature scalar widening keeps dispatch exact (e.g. Browserify/
// Webpack module loaders, static AST/state tables) while strictly preserving
// termination by the Pigeonhole Principle over the fixed finite key set of
// frozen objects in `rootHeap`.
function isFiniteTableDispatchKey(calleeFn, calleeInit, state, ai, ca, parentRootHeapUsedFns, allowRootCall) {
  if (!ca || ca.kind !== D.V.CONCRETE) return false;
  if (typeof ca.value !== 'number' && typeof ca.value !== 'string') return false;
  const info = getParamTableIndexSpecs(calleeFn);
  const tableRegs = info && info.byParam[ai];
  if (!tableRegs || tableRegs.length === 0) return false;
  let rootFrame = null;
  if (state && state.callStack && state.callStack.length > 0) {
    for (let si = 0; si < state.callStack.length; si++) {
      const sf = state.callStack[si];
      if (sf && sf.funcId === calleeFn.id && sf.rootHeap) {
        rootFrame = sf;
        break;
      }
    }
  }
  const rootHeap = (rootFrame && rootFrame.rootHeap)
    ? rootFrame.rootHeap
    : (allowRootCall && state ? state.heap : null);
  if (!rootHeap) return false;
  const keyStr = String(ca.value);
  const { defOf, knownSourceRegs } = info;
  let reachable = null;
  const getReachable = () => {
    if (!rootFrame) return null;
    if (!reachable) reachable = getRootFrameReachable(rootFrame);
    return reachable;
  };
  const isFiniteFrozenTableCell = (rc) => !!(rc &&
    (rc.kind === 'Object' || rc.kind === 'object' || rc.kind === 'Array') &&
    !D.cellMeta(rc, 'widened') && !D.cellMeta(rc, 'computedWrite') &&
    !D.cellMeta(rc, 'any') && !D.cellMeta(rc, 'opaqueSource'));

  const readOwnInRoot = (objVal, propKey, allowClosureBox) => {
    if (!objVal || objVal.kind !== D.V.OBJECT || !objVal.objId) return null;
    let rc = D.overlayGetRaw(rootHeap, objVal.objId);
    if (!rc) return null;
    if (rc.kind === 'ClosureCell') {
      if (allowClosureBox && propKey === 'v') return (rc.fields && rc.fields.v) || null;
      const inner = rc.fields && rc.fields.v;
      if (!inner || inner.kind !== D.V.OBJECT || !inner.objId) return null;
      rc = D.overlayGetRaw(rootHeap, inner.objId);
    }
    if (!isFiniteFrozenTableCell(rc)) return null;
    if (rc.kind === 'Array' && propKey === 'length') return null;
    return (rc.fields && Object.prototype.hasOwnProperty.call(rc.fields, propKey))
      ? rc.fields[propKey] : null;
  };

  // Strictly iterative post-order evaluation of pure read DAG `rootReg` in `rootHeap`.
  const evalPureReg = (rootReg) => {
    const memo = new Map();
    let usedGlobal = false;
    const stack = [[rootReg, false]];
    while (stack.length > 0) {
      const top = stack.pop();
      const r = top[0];
      const ready = top[1];
      if (memo.has(r)) continue;
      if (knownSourceRegs.has(r)) {
        memo.set(r, D.getReg(calleeInit, r) || null);
        continue;
      }
      const d = defOf.get(r);
      if (!d) { memo.set(r, null); continue; }
      if (d.op === OP.CONST) {
        memo.set(r, D.concrete(d.value, typeof d.value));
        continue;
      }
      if (d.op === OP.GET_GLOBAL) {
        usedGlobal = true;
        const winCell = D.overlayGetRaw(rootHeap, 'dom:global:window');
        const gv = (winCell && winCell.fields && Object.prototype.hasOwnProperty.call(winCell.fields, d.name))
          ? winCell.fields[d.name] : null;
        memo.set(r, gv);
        continue;
      }
      if (d.op === OP.GET_PROP) {
        if (!ready) {
          stack.push([r, true]);
          if (!memo.has(d.object)) stack.push([d.object, false]);
          continue;
        }
        memo.set(r, readOwnInRoot(memo.get(d.object), d.propName, true));
        continue;
      }
      if (d.op === OP.GET_INDEX) {
        if (!ready) {
          stack.push([r, true]);
          if (!memo.has(d.object)) stack.push([d.object, false]);
          if (!memo.has(d.key)) stack.push([d.key, false]);
          continue;
        }
        const kv = memo.get(d.key);
        if (!kv || kv.kind !== D.V.CONCRETE || (typeof kv.value !== 'number' && typeof kv.value !== 'string')) {
          memo.set(r, null);
          continue;
        }
        memo.set(r, readOwnInRoot(memo.get(d.object), String(kv.value), false));
        continue;
      }
      memo.set(r, null);
    }
    return { val: memo.get(rootReg) || null, usedGlobal };
  };

  for (let ti = 0; ti < tableRegs.length; ti++) {
    const res = evalPureReg(tableRegs[ti]);
    let tv = res.val;
    if (!tv || tv.kind !== D.V.OBJECT || !tv.objId) continue;
    let rc = D.overlayGetRaw(rootHeap, tv.objId);
    if (rc && rc.kind === 'ClosureCell') {
      tv = rc.fields && rc.fields.v;
      if (!tv || tv.kind !== D.V.OBJECT || !tv.objId) continue;
      rc = D.overlayGetRaw(rootHeap, tv.objId);
    }
    if (!isFiniteFrozenTableCell(rc)) continue;
    if (rootFrame && !res.usedGlobal && !getReachable().has(tv.objId)) continue;
    if (rc.kind === 'Array' && keyStr === 'length') continue;
    if (rc.fields && Object.prototype.hasOwnProperty.call(rc.fields, keyStr)) {
      if (rootFrame && parentRootHeapUsedFns) parentRootHeapUsedFns.add(calleeFn.id);
      return true;
    }
  }
  return false;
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

function truncateCollectionToSize(col, targetSize) {
  if (!col || targetSize == null || col.size <= targetSize) return;
  const toDelete = [];
  let idx = 0;
  for (const k of col.keys()) {
    if (idx++ >= targetSize) toDelete.push(k);
  }
  for (let i = 0; i < toDelete.length; i++) col.delete(toDelete[i]);
}

function snapshotCtxForRecPass(ctx) {
  const protoLens = (ctx.tamper.protoWrites && ctx.tamper.protoWrites.size > 0) ? new Map() : null;
  if (protoLens) {
    for (const [k, arr] of ctx.tamper.protoWrites) protoLens.set(k, arr ? arr.length : 0);
  }
  return {
    taintFlowsLen: ctx.taintFlows ? ctx.taintFlows.length : 0,
    emittedFlowSize: ctx.dedup.emittedFlowsByKey.size,
    flowEmitCount: ctx.epochs.flowEmit || 0,
    flowChangedCount: ctx.epochs.flowChanged || 0,
    taintEscapesLen: ctx.taintEscapes ? ctx.taintEscapes.length : 0,
    taintEscapeSize: ctx.dedup.taintEscapesByKey.size,
    innerHtmlLen: ctx.innerHtmlAssignments ? ctx.innerHtmlAssignments.length : 0,
    walkedHtmlLen: ctx.walkedHtmlSites ? ctx.walkedHtmlSites.length : 0,
    callsLen: ctx.calls ? ctx.calls.length : 0,
    callKeysSize: ctx.dedup.callsByKey.size,
    domMutLen: ctx.domMutations ? ctx.domMutations.length : 0,
    domMutKeysSize: ctx.dedup.domMutationsByKey.size,
    regCbsLen: ctx.events.registeredCallbacks.length,
    regCbKeysSize: ctx.events.registeredCallbackKeys.size,
    regCbBySiteSize: ctx.events.registeredCallbackBySite.size,
    regCbByBaseSiteSize: ctx.events.registeredCallbackByBaseSite.size,
    protoLens,
    builtinProtoTouched: !!ctx.tamper.builtinProtoTouched,
    opaqueMetaMutated: !!ctx.opaque.metaMutated,
    opaqueIntegrityMutated: !!ctx.opaque.integrityMutated,
    opaqueNonEnumMutated: !!ctx.opaque.nonEnumMutated,
    opaqueToStringTagMutated: !!ctx.opaque.toStringTagMutated,
    opaqueArrayNonIdxMutated: !!ctx.opaque.arrayNonIdxMutated,
    opaqueArraySparseMutated: !!ctx.opaque.arraySparseMutated,
    opaqueJsonPropDeleted: !!ctx.opaque.jsonPropDeleted,
    opaqueJsonPropDeletedEpoch: ctx.opaque.jsonPropDeletedEpoch || 0,
    opaqueJsonPropMutated: !!ctx.opaque.jsonPropMutated,
    opaqueJsonTreeMutated: !!ctx.opaque.jsonTreeMutated,
    opaqueJsonOrProtoMutated: !!ctx.opaque.jsonOrProtoMutated,
    jsonEscapedSize: ctx.opaque.jsonEscapedObjIds ? ctx.opaque.jsonEscapedObjIds.size : 0,
    jsonOrProtoEscapedSize: ctx.opaque.jsonOrProtoEscapedObjIds ? ctx.opaque.jsonOrProtoEscapedObjIds.size : 0,
    opaqueCallMetaSize: (ctx.profiler && ctx.profiler.opaqueCallMeta) ? ctx.profiler.opaqueCallMeta.size : 0,
    precisionEventSize: (ctx.profiler && ctx.profiler.precisionEvents) ? ctx.profiler.precisionEvents.size : 0,
  };
}

function rollbackCtxForRecPass(ctx, snap) {
  if (!snap) return;
  if (ctx.taintFlows && ctx.taintFlows.length > snap.taintFlowsLen) ctx.taintFlows.length = snap.taintFlowsLen;
  truncateCollectionToSize(ctx.dedup.emittedFlowsByKey, snap.emittedFlowSize);
  ctx.epochs.flowEmit = snap.flowEmitCount;
  ctx.epochs.flowChanged = snap.flowChangedCount;
  ctx.epochs.recRollback = (ctx.epochs.recRollback || 0) + 1;
  if (ctx.taintEscapes && ctx.taintEscapes.length > snap.taintEscapesLen) ctx.taintEscapes.length = snap.taintEscapesLen;
  truncateCollectionToSize(ctx.dedup.taintEscapesByKey, snap.taintEscapeSize);
  if (ctx.innerHtmlAssignments && ctx.innerHtmlAssignments.length > snap.innerHtmlLen) ctx.innerHtmlAssignments.length = snap.innerHtmlLen;
  if (ctx.walkedHtmlSites && ctx.walkedHtmlSites.length > snap.walkedHtmlLen) ctx.walkedHtmlSites.length = snap.walkedHtmlLen;
  if (ctx.calls && ctx.calls.length > snap.callsLen) ctx.calls.length = snap.callsLen;
  truncateCollectionToSize(ctx.dedup.callsByKey, snap.callKeysSize);
  if (ctx.domMutations && ctx.domMutations.length > snap.domMutLen) ctx.domMutations.length = snap.domMutLen;
  truncateCollectionToSize(ctx.dedup.domMutationsByKey, snap.domMutKeysSize);
  if (ctx.events.registeredCallbacks.length > snap.regCbsLen) ctx.events.registeredCallbacks.length = snap.regCbsLen;
  truncateCollectionToSize(ctx.events.registeredCallbackKeys, snap.regCbKeysSize);
  truncateCollectionToSize(ctx.events.registeredCallbackBySite, snap.regCbBySiteSize);
  truncateCollectionToSize(ctx.events.registeredCallbackByBaseSite, snap.regCbByBaseSiteSize);
  if (ctx.tamper.protoWrites) {
    if (!snap.protoLens) {
      ctx.tamper.protoWrites.clear();
    } else {
      for (const [k, arr] of Array.from(ctx.tamper.protoWrites.entries())) {
        if (!snap.protoLens.has(k)) {
          ctx.tamper.protoWrites.delete(k);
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
  if (ctx.tamper.protoReadCache) ctx.tamper.protoReadCache.clear();
  if (!snap.builtinProtoTouched) ctx.tamper.builtinProtoTouched = false;
  if (!snap.opaqueMetaMutated) ctx.opaque.metaMutated = false;
  if (!snap.opaqueIntegrityMutated) ctx.opaque.integrityMutated = false;
  if (!snap.opaqueNonEnumMutated) ctx.opaque.nonEnumMutated = false;
  if (!snap.opaqueToStringTagMutated) ctx.opaque.toStringTagMutated = false;
  if (!snap.opaqueArrayNonIdxMutated) ctx.opaque.arrayNonIdxMutated = false;
  if (!snap.opaqueArraySparseMutated) ctx.opaque.arraySparseMutated = false;
  if (!snap.opaqueJsonPropDeleted) ctx.opaque.jsonPropDeleted = false;
  ctx.opaque.jsonPropDeletedEpoch = snap.opaqueJsonPropDeletedEpoch || 0;
  if (!snap.opaqueJsonPropMutated) ctx.opaque.jsonPropMutated = false;
  if (!snap.opaqueJsonTreeMutated) ctx.opaque.jsonTreeMutated = false;
  if (!snap.opaqueJsonOrProtoMutated) ctx.opaque.jsonOrProtoMutated = false;
  truncateCollectionToSize(ctx.opaque.jsonEscapedObjIds, snap.jsonEscapedSize);
  if (ctx.opaque.jsonEscapedLastCell) ctx.opaque.jsonEscapedLastCell.clear();
  truncateCollectionToSize(ctx.opaque.jsonOrProtoEscapedObjIds, snap.jsonOrProtoEscapedSize);
  if (ctx.opaque.jsonOrProtoEscapedLastCell) ctx.opaque.jsonOrProtoEscapedLastCell.clear();
  if (ctx.profiler && ctx.profiler.opaqueCallMeta) {
    truncateCollectionToSize(ctx.profiler.opaqueCallMeta, snap.opaqueCallMetaSize);
  }
  if (ctx.profiler && ctx.profiler.precisionEvents) {
    truncateCollectionToSize(ctx.profiler.precisionEvents, snap.precisionEventSize);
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
// from `ctx.gens.refinementEpoch`) stay live forever and already-expired ones
// (`epoch < entryMutCount`) stay dead forever because `ctx.epochs.mutCount` is
// strictly monotonic, so neither depends on `requiredMutCount === entryMutCount`.
function valueHasLiveEpochRefinedProps(ctx, root, entryMutCount) {
  if (!ctx || !ctx.gens || !ctx.gens.hasRefinements || !root || typeof root !== 'object') return false;
  if (!valueHasRefinedProps(root)) return false;
  const epMap = ctx.gens.refinementEpoch;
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

function normRecCellKind(kind) {
  return kind === 'object' ? 'Object' : kind;
}

function recValueMapSubsumes(newMap, oldMap, typeDB) {
  if (newMap === oldMap || !newMap) return true;
  if (!oldMap) {
    for (const k in newMap) {
      if (newMap[k] && newMap[k].kind !== D.V.BOTTOM) return false;
    }
    return true;
  }
  for (const k in newMap) {
    const nv = newMap[k];
    if (!nv || nv.kind === D.V.BOTTOM) continue;
    const ov = oldMap[k];
    if (!ov || !D.leq(nv, ov, typeDB, null, true)) return false;
  }
  return true;
}

function recCellSubsumes(newCell, oldCell, typeDB, diag) {
  if (newCell === oldCell) return true;
  if (!newCell) return true;
  if (!oldCell) { if (diag) diag.reason = 'missingOldCell'; return false; }
  const newKind = normRecCellKind(newCell.kind);
  const oldKind = normRecCellKind(oldCell.kind);
  if (newKind !== oldKind) { if (diag) diag.reason = 'kind:' + newCell.kind + '!==' + oldCell.kind; return false; }
  const gOk = recValueMapSubsumes(newCell.getters, oldCell.getters, typeDB);
  const sOk = recValueMapSubsumes(newCell.setters, oldCell.setters, typeDB);
  if (!gOk || !sOk) {
    if (diag) diag.reason = 'metaDiff(g=' + (!gOk) + ',s=' + (!sOk) + ')';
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
  const oldPo = oldCell.meta && oldCell.meta.protoOpaque;
  const oldUnboundedProto = !!(oldCell.protoUnknown && !oldPo);
  if (newPo && newPo.kind !== D.V.BOTTOM) {
    if (!oldUnboundedProto && (!oldPo || !D.leq(newPo, oldPo, typeDB, null, true))) {
      if (diag) diag.reason = 'meta:protoOpaque';
      return false;
    }
  }
  const oldCwKey = oldCell.meta && oldCell.meta.computedWriteKey;
  if (newCell.fields) {
    for (const k in newCell.fields) {
      const nv = newCell.fields[k];
      if (!nv || nv.kind === D.V.BOTTOM) continue;
      const ov = oldCell.fields ? oldCell.fields[k] : undefined;
      if (ov) {
        if (!D.leq(nv, ov, typeDB, null, true)) { if (diag) diag.reason = 'field:' + k; return false; }
      } else {
        const isArrIdx = (oldKind === 'Array' || oldKind === 'TypedArray' || oldKind === 'Arguments') &&
          /^(?:0|[1-9]\d*)$/.test(k) && Number(k) < 4294967295;
        const anyVal = oldCell.meta && (isArrIdx || oldCell.meta.widened) ? oldCell.meta.any : null;
        const cw = oldCell.meta && oldCell.meta.computedWrite;
        const cwCoversKey = !!(cw && (!oldCwKey || cwKeyCouldMatchProp(oldCwKey, k)) &&
          D.leq(nv, cw, typeDB, null, true));
        const covered = (anyVal && D.leq(nv, anyVal, typeDB, null, true)) || cwCoversKey;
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
      if (mk === 'computedWrite' && oldCwKey && oldCwKey.kind !== D.V.BOTTOM) {
        const newCwKey = newCell.meta.computedWriteKey;
        if (!newCwKey || newCwKey.kind === D.V.BOTTOM || !D.leq(newCwKey, oldCwKey, typeDB, null, true)) {
          if (diag) diag.reason = 'meta:computedWriteKey';
          return false;
        }
      }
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
        const coveredByKey = !!(psv && D.leq(sv, psv, typeDB, null, true));
        const coveredByAny = !!(prevSm.anySymbol && prevSm.anySymbol.kind !== D.V.BOTTOM &&
          D.leq(sv, prevSm.anySymbol, typeDB, null, true));
        if (!coveredByKey && !coveredByAny) {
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

function widenRecSummary(prev, obs, typeDB, widenState) {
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
  if (obs.argSymMutated) {
    for (const [pi, sm] of obs.argSymMutated) {
      const prevSm = prev.argSymMutated && prev.argSymMutated.get(pi);
      let addedNewSymKey = false;
      if (prevSm && sm.syms) {
        for (const [sk, sv] of sm.syms) {
          if (!sv || sv.kind === D.V.BOTTOM) continue;
          if (prevSm.syms && prevSm.syms.has(sk)) continue;
          if (prevSm.anySymbol && prevSm.anySymbol.kind !== D.V.BOTTOM &&
              D.leq(sv, prevSm.anySymbol, typeDB, null, true)) continue;
          addedNewSymKey = true;
          break;
        }
      }
      mergeSm(pi, sm);
      if (addedNewSymKey && widenState && widenState.symKeyGrownParams) {
        if (widenState.symKeyGrownParams.has(pi)) {
          const dst = argSymMutated.get(pi);
          if (dst && dst.syms.size > 0) {
            for (const [, sv] of dst.syms) {
              dst.anySymbol = combineVal(dst.anySymbol, sv);
            }
            dst.syms.clear();
          }
        } else {
          widenState.symKeyGrownParams.add(pi);
        }
      }
    }
  }
  const seenArgKinds = new Map();
  for (const [pi, sk] of prev.seenArgKinds) seenArgKinds.set(pi, new Set(sk));
  for (const [pi, sk] of obs.seenArgKinds) {
    let dst = seenArgKinds.get(pi);
    if (!dst) { dst = new Set(); seenArgKinds.set(pi, dst); }
    for (const k of sk) dst.add(k);
  }
  let unsafeMeta = !!(prev.unsafeMeta || obs.unsafeMeta);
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
      const pcKind = normRecCellKind(pc.kind);
      const cKind = normRecCellKind(c.kind);
      if (pcKind !== cKind) {
        unsafeMeta = true;
        continue;
      }
      const isArrLike = pcKind === 'Array' || pcKind === 'TypedArray' || pcKind === 'Arguments';
      const pcCwKey = pc.meta && pc.meta.computedWriteKey;
      let addedNewFieldKey = false;
      if (c.fields) {
        for (const fk in c.fields) {
          if (isArrLike && fk === 'length') continue;
          const nv = c.fields[fk];
          if (!nv || nv.kind === D.V.BOTTOM) continue;
          if (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, fk)) continue;
          const isIdx = isArrLike && /^(?:0|[1-9]\d*)$/.test(fk) && Number(fk) < 4294967295;
          const anyVal = pc.meta && (isIdx || pc.meta.widened) ? pc.meta.any : null;
          const cwVal = pc.meta && pc.meta.computedWrite;
          const coveredByAny = !!(anyVal && D.leq(nv, anyVal, typeDB, null, true));
          const coveredByCw = !!(cwVal && (!pcCwKey || cwKeyCouldMatchProp(pcCwKey, fk)) &&
            D.leq(nv, cwVal, typeDB, null, true));
          if (!coveredByAny && !coveredByCw) {
            addedNewFieldKey = true;
            break;
          }
        }
      }
      let nextCell = D.joinObject(pc, c, null, null, { typeDB }, D.widen);
      const eitherUnboundedProto = !!(
        (pc.protoUnknown && !(pc.meta && pc.meta.protoOpaque)) ||
        (c.protoUnknown && !(c.meta && c.meta.protoOpaque))
      );
      if (eitherUnboundedProto && nextCell.meta && Object.prototype.hasOwnProperty.call(nextCell.meta, 'protoOpaque')) {
        const nm = Object.assign(Object.create(null), nextCell.meta);
        delete nm.protoOpaque;
        const copy = Object.assign({}, nextCell);
        if (Object.keys(nm).length > 0) copy.meta = Object.freeze(nm);
        else delete copy.meta;
        nextCell = Object.freeze(copy);
      }
      if (addedNewFieldKey && widenState && widenState.keyGrownOids) {
        if (widenState.keyGrownOids.has(oid)) {
          let foldedAny = (nextCell.meta && nextCell.meta.any) || null;
          let foldedCw = (nextCell.meta && nextCell.meta.computedWrite) || null;
          const nextFields = Object.create(null);
          if (pc.fields) {
            for (const fk in pc.fields) {
              nextFields[fk] = (nextCell.fields && Object.prototype.hasOwnProperty.call(nextCell.fields, fk))
                ? nextCell.fields[fk]
                : pc.fields[fk];
            }
          }
          if (nextCell.fields) {
            for (const fk in nextCell.fields) {
              if (isArrLike && fk === 'length') continue;
              const fv = nextCell.fields[fk];
              if (!fv || fv.kind === D.V.BOTTOM) continue;
              const isIdx = isArrLike && /^(?:0|[1-9]\d*)$/.test(fk) && Number(fk) < 4294967295;
              if (isIdx) {
                foldedAny = combineVal(foldedAny, fv);
              } else {
                foldedCw = combineVal(foldedCw, fv);
              }
            }
          }
          const nextMeta = Object.assign(Object.create(null), nextCell.meta || null);
          if (isArrLike && foldedAny) {
            nextMeta.any = foldedAny;
            nextMeta.widened = D.concrete(true, 'boolean', nextCell.origin || null);
            nextFields.length = D.interval(0, Infinity, nextCell.origin || null, undefined, true);
          }
          if (foldedCw) {
            nextMeta.computedWrite = foldedCw;
            delete nextMeta.computedWriteKey;
            delete nextMeta.cwSpecialTracked;
            delete nextMeta.cwProto;
            delete nextMeta.cwCtor;
            delete nextMeta.cwPrototype;
          }
          const copy = Object.assign({}, nextCell, {
            fields: Object.freeze(nextFields),
            meta: Object.freeze(nextMeta),
          });
          if (foldedCw) delete copy.cwCopiedFrom;
          if (isArrLike && foldedAny) delete copy.denseBounded;
          nextCell = Object.freeze(copy);
        } else {
          widenState.keyGrownOids.add(oid);
        }
      }
      cells.set(oid, nextCell);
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
    unsafeMeta,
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
    if (ctx && ctx.step.currentFnId) activeFnIds.add(ctx.step.currentFnId);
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

// Pure referentially-transparent memoization for frozen values/cells known to
// carry zero `ownKeyOf` / `forInOf` / `inBoundsOf` tags. Because cells and
// Disjuncts are `Object.freeze()`d and never mutated in place, absence of all
// three tags is an immutable property independent of `tokenMap`/`stripPrefix`.
const _noKeyOwnerDisjuncts = new WeakSet();
const _noKeyOwnerCells = new WeakSet();

function singleValHasKeyOwners(v) {
  return !!(v && v.kind !== D.V.BOTTOM &&
    ((v.ownKeyOf && v.ownKeyOf.size > 0) ||
     (v.forInOf && v.forInOf.size > 0) ||
     (v.inBoundsOf && v.inBoundsOf.size > 0)));
}

function remapValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    if (_noKeyOwnerDisjuncts.has(v)) return v;
    let changed = false;
    let sawOwner = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const vi = v.variants[i];
      if (!singleValHasKeyOwners(vi)) continue;
      sawOwner = true;
      const nv = remapSingleValKeyOwners(vi, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== vi) {
        if (!changed) {
          changed = true;
          next = v.variants.slice();
        }
        next[i] = nv;
      }
    }
    if (!sawOwner && Object.isFrozen(v)) _noKeyOwnerDisjuncts.add(v);
    return changed ? D.disjunct(next, v.loc) : v;
  }
  return remapSingleValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
}

function valHasAnyKeyOwner(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    if (_noKeyOwnerDisjuncts.has(v)) return false;
    for (let i = 0; i < v.variants.length; i++) {
      if (singleValHasKeyOwners(v.variants[i])) return true;
    }
    if (Object.isFrozen(v)) _noKeyOwnerDisjuncts.add(v);
    return false;
  }
  return singleValHasKeyOwners(v);
}

function remapCellKeyOwners(cell, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!cell || _noKeyOwnerCells.has(cell)) return cell;
  let newFields = null;
  let sawOwner = false;
  if (cell.fields) {
    for (const k in cell.fields) {
      const fv = cell.fields[k];
      if (!valHasAnyKeyOwner(fv)) continue;
      sawOwner = true;
      const nv = remapValKeyOwners(fv, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== fv) {
        if (!newFields) newFields = Object.assign(Object.create(null), cell.fields);
        newFields[k] = nv;
      }
    }
  }
  let newMeta = null;
  if (cell.meta) {
    for (const mk in cell.meta) {
      if (!Object.prototype.hasOwnProperty.call(cell.meta, mk)) continue;
      const mv = cell.meta[mk];
      if (!valHasAnyKeyOwner(mv)) continue;
      sawOwner = true;
      const nv = remapValKeyOwners(mv, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== mv) {
        if (!newMeta) newMeta = Object.assign(Object.create(null), cell.meta);
        newMeta[mk] = nv;
      }
    }
  }
  if (!sawOwner && Object.isFrozen(cell)) _noKeyOwnerCells.add(cell);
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
    for (const mk in cell.meta) {
      if (Object.prototype.hasOwnProperty.call(cell.meta, mk)) addFromVal(cell.meta[mk]);
    }
  }
  if (cell.symbols) {
    for (const sk in cell.symbols) addFromVal(cell.symbols[sk]);
  }
  if (cell.entries) {
    for (const ek in cell.entries) addFromVal(cell.entries[ek]);
  }
  if (cell.getters) {
    for (const gk in cell.getters) addFromVal(cell.getters[gk]);
  }
  if (cell.setters) {
    for (const sk in cell.setters) addFromVal(cell.setters[sk]);
  }
  if (cell.symbolGetters) {
    for (const gk in cell.symbolGetters) addFromVal(cell.symbolGetters[gk]);
  }
  if (cell.symbolSetters) {
    for (const sk in cell.symbolSetters) addFromVal(cell.symbolSetters[sk]);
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
  const remapMapObj = (obj) => {
    if (!obj) return null;
    let out = null;
    for (const k in obj) {
      if (!Object.prototype.hasOwnProperty.call(obj, k)) continue;
      const v = obj[k];
      const nv = remapValIdInVal(v, vidMap, stripPrefix);
      if (nv !== v) {
        if (!out) out = Object.assign(Object.create(null), obj);
        out[k] = nv;
      }
    }
    return out;
  };
  const newFields = remapMapObj(cell.fields);
  const newMeta = remapMapObj(cell.meta);
  const newSymbols = remapMapObj(cell.symbols);
  const newEntries = remapMapObj(cell.entries);
  const newGetters = remapMapObj(cell.getters);
  const newSetters = remapMapObj(cell.setters);
  const newSymGetters = remapMapObj(cell.symbolGetters);
  const newSymSetters = remapMapObj(cell.symbolSetters);
  if (!newFields && !newMeta && !newSymbols && !newEntries &&
      !newGetters && !newSetters && !newSymGetters && !newSymSetters) {
    return cell;
  }
  const copy = Object.assign({}, cell);
  if (newFields) copy.fields = Object.freeze(newFields);
  if (newMeta) copy.meta = Object.freeze(newMeta);
  if (newSymbols) copy.symbols = Object.freeze(newSymbols);
  if (newEntries) copy.entries = Object.freeze(newEntries);
  if (newGetters) copy.getters = Object.freeze(newGetters);
  if (newSetters) copy.setters = Object.freeze(newSetters);
  if (newSymGetters) copy.symbolGetters = Object.freeze(newSymGetters);
  if (newSymSetters) copy.symbolSetters = Object.freeze(newSymSetters);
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

// Replays a summary's `writtenPatch` / `thrownPatch` map onto `heap`,
// applying a weak-update join for write-only fresh allocations (`freshWriteKeys`)
// whenever the cell already exists in `heap` and is still reachable from
// escaped objects, caller registers, or the call stack.
function applyWrittenPatchMap(heap, patchMap, freshWriteKeys, state, ctx, calleeFnId) {
  if (!patchMap || patchMap.size === 0) return heap;
  if (!freshWriteKeys || freshWriteKeys.size === 0) return D.overlayMergeMap(heap, patchMap);
  const inRec = !!(calleeFnId && state && Array.isArray(state.callStack) &&
    state.callStack.some(fr => fr && fr.funcId === calleeFnId));
  let h = heap;
  for (const [k, nv] of patchMap) {
    if (freshWriteKeys.has(k)) {
      const cur = D.overlayGetRaw(h, k);
      if (cur) {
        const isDeadUnescaped = !inRec &&
          !(ctx && ctx.alloc && ctx.alloc.escapedObjIds && ctx.alloc.escapedObjIds.has(k)) &&
          !(state && stateRegsMentionObjId(state, k)) &&
          !(state && stackHasObjId(state.callStack, k, D.overlayWithoutReadLog(h)));
        if (!isDeadUnescaped) {
          const rhs = (nv && !nv.isSummary)
            ? Object.freeze(Object.assign({}, nv, { isSummary: true }))
            : nv;
          h = D.overlaySet(h, k, D.joinObject(cur, rhs, null, null, null, D.join));
          continue;
        }
      }
    }
    h = D.overlaySet(h, k, nv);
  }
  return h;
}

module.exports = Object.freeze({
  stackAllocMask,
  applyWrittenPatchMap,
  coalesceSplitsForCaller,
  findOutermostRecFixpointFrame,
  resolveEffectiveHeadRf,
  getOrCreateSccObs,
  findEnclosingSccHead,
  delegateSccMember,
  findMutualRecHeadForCutoff,
  recFrameSig,
  computeStaticUsedParams,
  getRootFrameReachable,
  isFiniteTableDispatchKey,
  snapshotAncestorRecCutoffs,
  buildAncFrameSigsMap,
  snapshotCtxForRecPass,
  rollbackCtxForRecPass,
  valueHasLiveEpochRefinedProps,
  valueFlowMetaSig,
  cellsFlowMetaEqual,
  createRecPassObs,
  cloneRecPassObs,
  mergeRecPassObs,
  recordRecPassObservation,
  recSummarySubsumes,
  widenRecSummary,
  materializeRecSummaryVal,
  canParamBeMutatedAtCall,
  isValidParamNarrowing,
  paramSplitFp,
  paramCallabilityTag,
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
});
