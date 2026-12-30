// transfer/interproc/recursion-helpers.js — pure Tarski recursion fixpoint
// frame signatures, SCC delegation, rollback snapshots, exit-split coalescing,
// and summary patch replay helpers.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const GEN = require('../../generations.js');
const { stackHasObjId, callStackAllowsDeepPeerSlots, stateRegsMentionObjId } = require('../primitives.js');
const { createRecPassObs, mergeRecPassObs } = require('./rec-obs-widen.js');
const { getRootFrameReachable: getParamRootFrameReachable } = require('./param-analysis.js');

function stackAllocMask(cs, bid, heap) {
  if (!cs || cs.length === 0) return 0;
  const inLoopSite = typeof bid === 'string' && bid.charCodeAt(0) === 1;
  const rawId = inLoopSite ? bid.slice(1) : bid;
  const allowDeep = callStackAllowsDeepPeerSlots(cs, inLoopSite);
  if (inLoopSite && !allowDeep) return 0;
  const effHeap = allowDeep ? heap : null;
  if (!stackHasObjId(cs, rawId, effHeap)) return 0;
  const maxSlots = allowDeep ? 3 : 1;
  for (let slot = 1; slot <= maxSlots; slot++) {
    if (!stackHasObjId(cs, rawId + '~' + slot, effHeap)) return slot;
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
    const useCounts = new Map();
    const bumpUse = (r) => {
      if (typeof r === 'string') useCounts.set(r, (useCounts.get(r) || 0) + 1);
    };
    const ensureEntry = (r) => {
      let e = cache.get(r);
      if (!e) { e = { lits: new Set(), hasTruthTest: false, hasLooseEq: false, litTargets: null }; cache.set(r, e); }
      return e;
    };
    const markDisq = (r) => {
      if (typeof r === 'string') {
        disq.add(r);
        bumpUse(r);
      }
    };
    const eqTests = [];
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
                const lit = constVals.get(ins.right);
                e.lits.add(lit);
                if (op === '==' || op === '!=') e.hasLooseEq = true;
                bumpUse(ins.left);
                bumpUse(ins.right);
                eqTests.push({ reg: ins.left, lit, eqDest: ins.dest, block, op });
                continue;
              }
              if (lConst && !rConst && typeof ins.right === 'string') {
                const e = ensureEntry(ins.right);
                const lit = constVals.get(ins.left);
                e.lits.add(lit);
                if (op === '==' || op === '!=') e.hasLooseEq = true;
                bumpUse(ins.left);
                bumpUse(ins.right);
                eqTests.push({ reg: ins.right, lit, eqDest: ins.dest, block, op });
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
              bumpUse(ins.operand);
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
          bumpUse(term.cond);
        } else if ((term.op === OP.RETURN || term.op === OP.THROW) && typeof term.value === 'string') {
          markDisq(term.value);
        }
      }
    }
    for (const r of disq) cache.delete(r);
    if (eqTests.length >= 2) {
      const resolveFallthrough = (startId) => {
        let cur = startId;
        const seen = new Set();
        while (cur != null && !seen.has(cur)) {
          seen.add(cur);
          const b = fn.cfg.blocks.get(cur);
          if (!b || (b.instructions && b.instructions.length > 0)) break;
          if (!b.terminator || b.terminator.op !== OP.JUMP || b.terminator.target == null) break;
          cur = b.terminator.target;
        }
        return cur;
      };
      const isPureEqDispatchBlock = (blk, reg) => {
        if (!blk || !blk.terminator || blk.terminator.op !== OP.BRANCH) return false;
        const ins = blk.instructions || [];
        for (let ii = 0; ii < ins.length; ii++) {
          const ci = ins[ii];
          if (!ci) continue;
          if (ci.op === OP.CONST) continue;
          if (ci.op === OP.BIN_OP && ci.operator === '===' && (ci.left === reg || ci.right === reg)) continue;
          return false;
        }
        return true;
      };
      const byReg = new Map();
      for (let ti = 0; ti < eqTests.length; ti++) {
        const t = eqTests[ti];
        const e = cache.get(t.reg);
        if (!e || e.hasLooseEq) continue;
        let arr = byReg.get(t.reg);
        if (!arr) { arr = []; byReg.set(t.reg, arr); }
        arr.push(t);
      }
      for (const [reg, tests] of byReg) {
        if (tests.length < 2) continue;
        const e = cache.get(reg);
        const litToTest = new Map();
        let dupLit = null;
        for (let ti = 0; ti < tests.length; ti++) {
          const t = tests[ti];
          if (t.op !== '===' || !t.eqDest || useCounts.get(t.eqDest) !== 1 ||
              !t.block || !t.block.terminator || t.block.terminator.op !== OP.BRANCH ||
              t.block.terminator.cond !== t.eqDest) {
            if (!dupLit) dupLit = new Set();
            dupLit.add(t.lit);
            continue;
          }
          if (litToTest.has(t.lit)) {
            if (!dupLit) dupLit = new Set();
            dupLit.add(t.lit);
            continue;
          }
          const effTarget = resolveFallthrough(t.block.terminator.trueTarget);
          const targetBlk = effTarget != null ? fn.cfg.blocks.get(effTarget) : null;
          if (!targetBlk || (targetBlk.instructions && targetBlk.instructions.length > 0 && targetBlk.instructions[0].op === OP.PHI)) {
            continue;
          }
          litToTest.set(t.lit, { effTarget, block: t.block });
        }
        if (dupLit) {
          for (const dl of dupLit) litToTest.delete(dl);
        }
        const byTarget = new Map();
        for (const [lit, info] of litToTest) {
          let grp = byTarget.get(info.effTarget);
          if (!grp) { grp = []; byTarget.set(info.effTarget, grp); }
          grp.push({ lit, block: info.block });
        }
        for (const [effTarget, grp] of byTarget) {
          if (grp.length < 2) continue;
          // Verify all grouped tests lie on a pure strict-equality dispatch chain
          // (no side-effecting case expressions between them).
          const grpBlocks = new Set(grp.map(g => g.block.id));
          let chainOk = false;
          for (let gi = 0; gi < grp.length; gi++) {
            let cur = grp[gi].block;
            let matched = 0;
            const visited = new Set();
            let pureChain = true;
            while (cur && !visited.has(cur.id)) {
              visited.add(cur.id);
              if (grpBlocks.has(cur.id)) {
                matched++;
                if (matched === grp.length) break;
              }
              if (matched > 0 && cur !== grp[gi].block && !isPureEqDispatchBlock(cur, reg)) {
                pureChain = false;
                break;
              }
              const ft = cur.terminator && cur.terminator.op === OP.BRANCH ? cur.terminator.falseTarget : null;
              cur = ft != null ? fn.cfg.blocks.get(ft) : null;
            }
            if (pureChain && matched === grp.length) {
              chainOk = true;
              break;
            }
          }
          if (!chainOk) continue;
          if (!e.litTargets) e.litTargets = new Map();
          for (let gi = 0; gi < grp.length; gi++) {
            e.litTargets.set(grp[gi].lit, effTarget);
          }
        }
      }
    }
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
  const sharedTargetOf = (primVal) => {
    if (!spec.litTargets) return null;
    const t = spec.litTargets.get(primVal);
    return t !== undefined ? t : null;
  };
  const out = [];
  const otherBuckets = new Map();
  let mergedAny = false;
  for (let i = 0; i < splits.length; i++) {
    const sp = splits[i];
    const vs = sp && sp.state;
    const vv = sp && sp.value;
    let bucketKind = null;
    let truthTag = '*';
    const sameHeap = !!vs && (
      vs.heap === preCallHeap ||
      (vs.heap != null && preCallHeap != null && D.overlayEqual(vs.heap, preCallHeap))
    );
    if (vs && vv && vv.kind !== D.V.BOTTOM &&
        !D.isDefiniteThrow(vs) && sameHeap &&
        !(vv.formula && vv.formula.symName) &&
        !(vv._via && vv._via.length > 0)) {
      if (vv.kind === D.V.CONCRETE &&
          (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) {
        if (!matchesTestedLit(vv.value)) {
          bucketKind = 'O';
          if (spec.hasTruthTest) truthTag = Boolean(vv.value) ? 'T' : 'F';
        } else {
          const st = sharedTargetOf(vv.value);
          if (st !== null) {
            bucketKind = 'T:' + st;
            if (spec.hasTruthTest) truthTag = Boolean(vv.value) ? 'T' : 'F';
          }
        }
      } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
        let allUnmatched = true;
        let commonTarget = undefined;
        let sharedTruth = null;
        let truthOk = true;
        for (let vi = 0; vi < vv.values.length; vi++) {
          const x = vv.values[vi];
          if (x !== null && (typeof x === 'object' || typeof x === 'function')) {
            allUnmatched = false;
            commonTarget = null;
            break;
          }
          if (matchesTestedLit(x)) {
            allUnmatched = false;
            const st = sharedTargetOf(x);
            if (st === null) {
              commonTarget = null;
            } else if (commonTarget === undefined) {
              commonTarget = st;
            } else if (commonTarget !== st) {
              commonTarget = null;
            }
          } else {
            commonTarget = null;
          }
          if (spec.hasTruthTest) {
            const bt = Boolean(x);
            if (sharedTruth === null) sharedTruth = bt;
            else if (sharedTruth !== bt) { truthOk = false; break; }
          }
        }
        if (truthOk) {
          if (allUnmatched) {
            bucketKind = 'O';
            if (spec.hasTruthTest) truthTag = sharedTruth ? 'T' : 'F';
          } else if (commonTarget != null) {
            bucketKind = 'T:' + commonTarget;
            if (spec.hasTruthTest) truthTag = sharedTruth ? 'T' : 'F';
          }
        }
      }
    }
    if (!bucketKind) {
      out.push(sp);
      continue;
    }
    const bKey = bucketKind + '\x01' + truthTag + '\x01' + (D.mayThrow(vs) ? 'MT' : 'NT');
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

function findOutermostRecFixpointFrame(callStack, funcId, argFnIds, argFnKey, capFnIds, argBoolKey, allowBoolFallback) {
  if (!callStack || callStack.length === 0) return null;
  const wantKey = argFnKey != null ? argFnKey : '';
  const wantBool = argBoolKey != null ? argBoolKey : '';
  const wantCapSize = capFnIds ? capFnIds.size : 0;
  let sameBoolSuperset = null;
  let crossBoolExact = null;
  let crossBoolSuperset = null;
  for (let i = 0; i < callStack.length; i++) {
    const f = callStack[i];
    if (!f || f.funcId !== funcId || !f.recFixpoint) continue;
    const fKey = f.argFnKey != null ? f.argFnKey : '';
    const sameBool = (f.argBoolKey || '') === wantBool;
    if (fKey === wantKey) {
      if (sameBool) return f;
      if (!crossBoolExact) crossBoolExact = f;
      continue;
    }
    if ((sameBool && !sameBoolSuperset) || (!sameBool && allowBoolFallback !== false && !crossBoolSuperset)) {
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
      if (argCovers && (wantArgSize > 0 || wantCapSize > 0)) {
        if (sameBool) sameBoolSuperset = f;
        else crossBoolSuperset = f;
      }
    }
  }
  if (sameBoolSuperset) return sameBoolSuperset;
  if (allowBoolFallback === false) return null;
  return crossBoolExact || crossBoolSuperset;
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
    const ancBool = anc.argBoolKey || '';
    for (let j = rootIdx + 1; j < callStack.length; j++) {
      const mid = callStack[j];
      if (!mid || mid.funcId !== anc.funcId) continue;
      const midKey = mid.argFnKey != null ? mid.argFnKey : '';
      if (midKey === ancKey && (mid.argBoolKey || '') === ancBool) {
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

function slotCoverValSig(v, ctx) {
  if (!v || v.kind === D.V.BOTTOM) return '';
  const vs = D.disjunctVariants(v);
  if (vs.length === 0) return '';
  const parts = [];
  const asm = ctx && ctx.assumptions;
  const recIds = ctx && ctx.alloc && ctx.alloc.recCutoffAssumptionIds;
  for (let i = 0; i < vs.length; i++) {
    const u = vs[i];
    if (!u || u.kind === D.V.BOTTOM) continue;
    const lblPart = (u.labels && u.labels.size > 0) ? ':L[' + Array.from(u.labels).sort().join(',') + ']' : '';
    let asmPart = '';
    if (u.assumptionIds && u.assumptionIds.length > 0) {
      if (asm) {
        let kept = null;
        for (let ai = 0; ai < u.assumptionIds.length; ai++) {
          const id = u.assumptionIds[ai];
          if (recIds && recIds.has(id)) continue;
          const rec = asm.recordOf(id);
          if (rec && (rec.severity !== 'soundness' || rec.reason === 'unimplemented')) continue;
          if (!kept) kept = [];
          kept.push(id);
        }
        if (kept) asmPart = ':A[' + kept.join(',') + ']';
      } else {
        asmPart = ':A[' + u.assumptionIds.join(',') + ']';
      }
    }
    const metaSuf = lblPart + asmPart;
    if (u.kind === D.V.TOP) {
      parts.push('T' + metaSuf);
    } else if (u.kind === D.V.CONCRETE) {
      parts.push('C:' + D.canonKey(u.value) + metaSuf);
    } else if (u.kind === D.V.OBJECT && u.objId) {
      parts.push('R:' + u.objId + metaSuf);
    } else if (u.kind === D.V.OPAQUE) {
      let s = 'O:' + (u.typeName || '?');
      if (u.typeNames && u.typeNames.size > 0) s += ':TN[' + Array.from(u.typeNames).sort().join(',') + ']';
      if (u.symbolName) s += ':SYM[' + u.symbolName + ']';
      if (u.sanitizedFor && u.sanitizedFor.size > 0) s += ':S[' + Array.from(u.sanitizedFor).sort().join(',') + ']';
      if (u.strPattern) s += ':SP[' + JSON.stringify(u.strPattern.prefix || '') + ':' + JSON.stringify(u.strPattern.suffix || '') + ']';
      parts.push(s + metaSuf);
    } else if (u.kind === D.V.INTERVAL) {
      parts.push('I:' + u.lo + ':' + u.hi + (u.isInt === false ? ':f' : '') + metaSuf);
    } else if (u.kind === D.V.ONE_OF && Array.isArray(u.values)) {
      parts.push('1:' + u.values.map(D.canonKey).sort().join(',') + metaSuf);
    } else if (u.kind === D.V.STR_PATTERN) {
      const p = u.pattern || {};
      let s = 'SP:' + JSON.stringify(p.prefix || '') + ':' + JSON.stringify(p.suffix || '');
      if (u.sanitizedFor && u.sanitizedFor.size > 0) s += ':S[' + Array.from(u.sanitizedFor).sort().join(',') + ']';
      parts.push(s + metaSuf);
    }
  }
  if (parts.length <= 1) return parts[0] || '';
  parts.sort();
  return parts.join('\x1e');
}

function recFrameSlotCoverageSig(sf, ctx) {
  const parts = [];
  if (sf.usesThis && sf.thisVal) parts.push('t=' + slotCoverValSig(sf.thisVal, ctx));
  if (Array.isArray(sf.argVals) && sf.argVals.length > 0) {
    for (let i = 0; i < sf.argVals.length; i++) {
      const s = slotCoverValSig(sf.argVals[i], ctx);
      if (s) parts.push(i + '=' + s);
    }
  }
  return parts.join(';');
}

function recFrameBaseSig(sf, ctx) {
  const cached = _recFrameBaseSigCache.get(sf);
  if (cached !== undefined) return cached;
  const sig =
    (sf.isRecursive ? '1' : '0') + '|' +
    (sf.hasOpaqueArg ? '1' : '0') + '|' +
    (sf.callSiteId != null ? String(sf.callSiteId) : '') + '|' +
    (sf.finiteTableKey || '') + '|' +
    (sf.concreteArgsKey || '') + '|' +
    recFrameSlotCoverageSig(sf, ctx) + '|' +
    (sf.argFnKey || '') + '|' +
    (sf.argBoolKey || '') + '|' +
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

const _nonFirstRhSigCache = new WeakMap();

function hasNonPrimVariantForSig(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(v);
  for (let i = 0; i < vs.length; i++) {
    const x = vs[i];
    if (!x) continue;
    if (x.kind === D.V.OBJECT || x.kind === D.V.CLOSURE || x.kind === D.V.BOUND_METHOD ||
        x.kind === D.V.OPAQUE || x.kind === D.V.TOP) return true;
  }
  return false;
}

function directArgCellStructSig(sf) {
  const heap = sf && sf.rootHeap ? D.overlayWithoutReadLog(sf.rootHeap) : null;
  if (!heap) return '';
  const seen = new Set();
  const parts = [];
  const visitVal = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return;
    const vs = D.disjunctVariants(v);
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind !== D.V.OBJECT || !vv.objId || seen.has(vv.objId)) continue;
      seen.add(vv.objId);
      const ac = D.overlayGetRaw(heap, vv.objId);
      if (!ac) { parts.push(vv.objId + ':0'); continue; }
      const m = ac.meta || null;
      const flags = (m && m.opaqueSource ? 1 : 0) |
        (m && m.computedWrite ? 2 : 0) |
        (m && m.any ? 4 : 0);
      if (flags !== 0) {
        parts.push(vv.objId + ':d' + flags);
        continue;
      }
      let fSig = '';
      if (ac.fields) {
        const fks = Object.keys(ac.fields).sort();
        const isArr = ac.kind === 'Array' || ac.kind === 'TypedArray' || ac.kind === 'Arguments';
        const fp = [];
        for (let fi = 0; fi < fks.length; fi++) {
          const fk = fks[fi];
          if (isArr && fk === 'length') continue;
          fp.push(fk + (hasNonPrimVariantForSig(ac.fields[fk]) ? ':1' : ':0'));
        }
        fSig = fp.join(',');
      }
      parts.push(vv.objId + ':s[' + fSig + ']');
    }
  };
  if (sf.usesThis && sf.thisVal) visitVal(sf.thisVal);
  if (Array.isArray(sf.argVals)) {
    for (let ai = 0; ai < sf.argVals.length; ai++) visitVal(sf.argVals[ai]);
  }
  if (parts.length > 1) parts.sort();
  return parts.join(';');
}

const _firstRhStructSigCache = new WeakMap();

function isDynSummaryPoolCellForSig(cell) {
  if (!cell || (cell.kind !== 'Object' && cell.kind !== 'object')) return false;
  if (!(D.cellMeta(cell, 'computedWrite') || D.cellMeta(cell, 'any'))) return false;
  if (D.cellMeta(cell, 'opaqueSource') && !cell.isSummary) return false;
  if (cell.fields) { for (const _k in cell.fields) return false; }
  if (cell.getters) { for (const _k in cell.getters) return false; }
  return true;
}

function nonFirstRootHeapSig(sf) {
  if (!sf || !sf.rootHeap) return '';
  const cached = _nonFirstRhSigCache.get(sf);
  if (cached !== undefined) return cached;
  const fTags = D.extractFrameFieldTags(sf, sf.rootHeap);
  const sig = sortedSetSig(fTags) + '\x1d' + directArgCellStructSig(sf);
  _nonFirstRhSigCache.set(sf, sig);
  return sig;
}

function firstRootHeapStructSig(sf) {
  if (!sf || !sf.rootHeap) return '';
  const cached = _firstRhStructSigCache.get(sf);
  if (cached !== undefined) return cached;
  const heap = D.overlayWithoutReadLog(sf.rootHeap);
  const reachA = D.getRootFrameReachable(sf);
  const reachB = getParamRootFrameReachable(sf);
  const parts = [];
  const seen = new Set();
  const addSet = (s) => {
    if (!s || s.size === 0) return;
    for (const oid of s) {
      if (seen.has(oid)) continue;
      seen.add(oid);
      const rc = D.overlayGetRaw(heap, oid);
      const inA = !!(reachA && reachA.has(oid));
      const inB = !!(reachB && reachB.has(oid));
      const m = (inA ? 1 : 0) | (inB ? 2 : 0);
      if (!rc) parts.push(oid + ':0:' + m);
      else if (isDynSummaryPoolCellForSig(rc)) parts.push(oid + ':P:' + m);
      else parts.push(oid + ':' + m);
    }
  };
  addSet(reachA);
  addSet(reachB);
  if (parts.length > 1) parts.sort();
  const sig = nonFirstRootHeapSig(sf) + '\x1c' + parts.join('\x1f');
  _firstRhStructSigCache.set(sf, sig);
  return sig;
}

function recFrameSig(ctx, sf, includeRootHeap, includeRecFp, nonFirstRootHeap, includeRootHeapFull) {
  let sig = recFrameBaseSig(sf, ctx);
  if (includeRecFp) {
    sig += '|w=' + (sf.widenedRec ? '1' : '0') + '|rf=' + (sf.recFp || sf.argsFp || '') + '|rp=' + (sf.recParamsFp || '');
  }
  if (includeRootHeap && sf.rootHeap) {
    sig += includeRootHeapFull
      ? ('|rh=' + getRootHeapId(ctx, sf.rootHeap))
      : ('|srh=' + firstRootHeapStructSig(sf));
  } else if (nonFirstRootHeap && sf.rootHeap) {
    sig += '|nrh=' + nonFirstRootHeapSig(sf);
  }
  return sig;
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
      argBoolKey: f.argBoolKey || '',
      count: rf.cutoffCount,
      obsCount: rf.obsCount || 0,
      hit: rf.cutoffHit,
      usedRet: rf.cutoffUsedRet,
      usedArgObj: rf.cutoffUsedArgObj,
    });
  }
  return list;
}

function buildAncFrameSigsMap(ctx, callStack, calledFns, rootHeapUsedFns, recFpUsedFns, firstAncOnlyFns) {
  const map = new Map();
  if (!callStack || callStack.length === 0 || !calledFns || calledFns.size === 0) return map;
  const seenRhFns = new Set();
  for (let i = 0; i < callStack.length; i++) {
    const f = callStack[i];
    if (!f || !calledFns.has(f.funcId)) continue;
    let arr = map.get(f.funcId);
    if (firstAncOnlyFns && firstAncOnlyFns.has(f.funcId) && arr && arr.length > 0) continue;
    const incRh = !!(rootHeapUsedFns && rootHeapUsedFns.has(f.funcId));
    const incRhFull = !!(incRh && rootHeapUsedFns.has('full:' + f.funcId));
    const incRf = !!(recFpUsedFns && recFpUsedFns.has(f.funcId));
    const isFirstRh = !seenRhFns.has(f.funcId) && !!f.rootHeap;
    if (isFirstRh) seenRhFns.add(f.funcId);
    if (!arr) { arr = []; map.set(f.funcId, arr); }
    arr.push(recFrameSig(ctx, f, incRh && isFirstRh, incRf, incRh && !isFirstRh, incRhFull));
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
  const anchorLens = (ctx.dedup.pendingDetachedAnchorFlows && ctx.dedup.pendingDetachedAnchorFlows.size > 0) ? new Map() : null;
  if (anchorLens) {
    for (const [k, arr] of ctx.dedup.pendingDetachedAnchorFlows) anchorLens.set(k, arr ? arr.length : 0);
  }
  return {
    taintFlowsLen: ctx.taintFlows ? ctx.taintFlows.length : 0,
    emittedFlowSize: ctx.dedup.emittedFlowsByKey.size,
    activatedAnchorSize: ctx.dedup.activatedAnchorCells ? ctx.dedup.activatedAnchorCells.size : 0,
    anchorLens,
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
    opaqueJsonPropCallableWritten: !!ctx.opaque.jsonPropCallableWritten,
    opaqueJsonPropCallableKeys: ctx.opaque.jsonPropCallableKeys || null,
    opaqueJsonPropCallableKeysEpoch: ctx.opaque.jsonPropCallableKeysEpoch || 0,
    opaqueJsonTreeMutated: !!ctx.opaque.jsonTreeMutated,
    opaqueJsonOrProtoMutated: !!ctx.opaque.jsonOrProtoMutated,
    opaqueJsonOrProtoExoticWritten: !!ctx.opaque.jsonOrProtoExoticWritten,
    jsonEscapedSize: ctx.opaque.jsonEscapedObjIds ? ctx.opaque.jsonEscapedObjIds.size : 0,
    jsonOrProtoEscapedSize: ctx.opaque.jsonOrProtoEscapedObjIds ? ctx.opaque.jsonOrProtoEscapedObjIds.size : 0,
    opaqueCallMetaSize: (ctx.profiler && ctx.profiler.opaqueCallMeta) ? ctx.profiler.opaqueCallMeta.size : 0,
    precisionEventSize: (ctx.profiler && ctx.profiler.precisionEvents) ? ctx.profiler.precisionEvents.size : 0,
  };
}

function rollbackCtxForRecPass(ctx, snap, preserveSideOutputs, recScope) {
  if (!snap) return;
  ctx.epochs.recRollback = (ctx.epochs.recRollback || 0) + 1;
  if (!preserveSideOutputs) {
    let sideOutputsTruncated = false;
    if (ctx.taintFlows && ctx.taintFlows.length > snap.taintFlowsLen) { ctx.taintFlows.length = snap.taintFlowsLen; sideOutputsTruncated = true; }
    if (ctx.dedup.emittedFlowsByKey && ctx.dedup.emittedFlowsByKey.size > snap.emittedFlowSize) {
      truncateCollectionToSize(ctx.dedup.emittedFlowsByKey, snap.emittedFlowSize);
      sideOutputsTruncated = true;
    }
    if (ctx.dedup.activatedAnchorCells && ctx.dedup.activatedAnchorCells.size > snap.activatedAnchorSize) {
      truncateCollectionToSize(ctx.dedup.activatedAnchorCells, snap.activatedAnchorSize);
      sideOutputsTruncated = true;
    }
    if (ctx.dedup.pendingDetachedAnchorFlows) {
      if (!snap.anchorLens) {
        if (ctx.dedup.pendingDetachedAnchorFlows.size > 0) {
          ctx.dedup.pendingDetachedAnchorFlows.clear();
          sideOutputsTruncated = true;
        }
      } else {
        for (const [k, arr] of Array.from(ctx.dedup.pendingDetachedAnchorFlows.entries())) {
          const prevLen = snap.anchorLens.get(k);
          if (prevLen === undefined) { ctx.dedup.pendingDetachedAnchorFlows.delete(k); sideOutputsTruncated = true; }
          else if (arr && arr.length > prevLen) { arr.length = prevLen; sideOutputsTruncated = true; }
        }
      }
    }
    ctx.epochs.flowEmit = snap.flowEmitCount;
    ctx.epochs.flowChanged = snap.flowChangedCount;
    if (ctx.taintEscapes && ctx.taintEscapes.length > snap.taintEscapesLen) { ctx.taintEscapes.length = snap.taintEscapesLen; sideOutputsTruncated = true; }
    if (ctx.dedup.taintEscapesByKey && ctx.dedup.taintEscapesByKey.size > snap.taintEscapeSize) {
      truncateCollectionToSize(ctx.dedup.taintEscapesByKey, snap.taintEscapeSize);
      sideOutputsTruncated = true;
    }
    if (ctx.innerHtmlAssignments && ctx.innerHtmlAssignments.length > snap.innerHtmlLen) { ctx.innerHtmlAssignments.length = snap.innerHtmlLen; sideOutputsTruncated = true; }
    if (ctx.walkedHtmlSites && ctx.walkedHtmlSites.length > snap.walkedHtmlLen) { ctx.walkedHtmlSites.length = snap.walkedHtmlLen; sideOutputsTruncated = true; }
    if (ctx.calls && ctx.calls.length > snap.callsLen) { ctx.calls.length = snap.callsLen; sideOutputsTruncated = true; }
    if (ctx.dedup.callsByKey && ctx.dedup.callsByKey.size > snap.callKeysSize) {
      truncateCollectionToSize(ctx.dedup.callsByKey, snap.callKeysSize);
      sideOutputsTruncated = true;
    }
    if (ctx.domMutations && ctx.domMutations.length > snap.domMutLen) { ctx.domMutations.length = snap.domMutLen; sideOutputsTruncated = true; }
    if (ctx.dedup.domMutationsByKey && ctx.dedup.domMutationsByKey.size > snap.domMutKeysSize) {
      truncateCollectionToSize(ctx.dedup.domMutationsByKey, snap.domMutKeysSize);
      sideOutputsTruncated = true;
    }
    if (ctx.events.registeredCallbacks.length > snap.regCbsLen) { ctx.events.registeredCallbacks.length = snap.regCbsLen; sideOutputsTruncated = true; }
    if (ctx.events.registeredCallbackKeys.size > snap.regCbKeysSize) {
      truncateCollectionToSize(ctx.events.registeredCallbackKeys, snap.regCbKeysSize);
      sideOutputsTruncated = true;
    }
    if (ctx.events.registeredCallbackBySite.size > snap.regCbBySiteSize) {
      truncateCollectionToSize(ctx.events.registeredCallbackBySite, snap.regCbBySiteSize);
      sideOutputsTruncated = true;
    }
    if (ctx.events.registeredCallbackByBaseSite.size > snap.regCbByBaseSiteSize) {
      truncateCollectionToSize(ctx.events.registeredCallbackByBaseSite, snap.regCbByBaseSiteSize);
      sideOutputsTruncated = true;
    }
    if (sideOutputsTruncated && recScope && Array.isArray(recScope.entries) && recScope.entries.length > 0) {
      for (let ri = 0; ri < recScope.entries.length; ri++) {
        recScope.entries[ri]._sideOutputsRolledBack = true;
      }
      recScope.entries.length = 0;
    }
  }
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
  if (!snap.opaqueJsonPropCallableWritten) ctx.opaque.jsonPropCallableWritten = false;
  ctx.opaque.jsonPropCallableKeys = snap.opaqueJsonPropCallableKeys || null;
  ctx.opaque.jsonPropCallableKeysEpoch = snap.opaqueJsonPropCallableKeysEpoch || 0;
  if (!snap.opaqueJsonTreeMutated) ctx.opaque.jsonTreeMutated = false;
  if (!snap.opaqueJsonOrProtoMutated) ctx.opaque.jsonOrProtoMutated = false;
  if (!snap.opaqueJsonOrProtoExoticWritten) ctx.opaque.jsonOrProtoExoticWritten = false;
  truncateCollectionToSize(ctx.opaque.jsonEscapedObjIds, snap.jsonEscapedSize);
  if (ctx.opaque.jsonEscapedLastCell) ctx.opaque.jsonEscapedLastCell.clear();
  ctx.opaque.jsonEscapedVer++;
  truncateCollectionToSize(ctx.opaque.jsonOrProtoEscapedObjIds, snap.jsonOrProtoEscapedSize);
  if (ctx.opaque.jsonOrProtoEscapedLastCell) ctx.opaque.jsonOrProtoEscapedLastCell.clear();
  ctx.opaque.jsonOrProtoEscapedVer++;
  if (!preserveSideOutputs) {
    if (ctx.profiler && ctx.profiler.opaqueCallMeta) {
      truncateCollectionToSize(ctx.profiler.opaqueCallMeta, snap.opaqueCallMetaSize);
    }
    if (ctx.profiler && ctx.profiler.precisionEvents) {
      truncateCollectionToSize(ctx.profiler.precisionEvents, snap.precisionEventSize);
    }
  }
}

// Bottom-up iterative max non-permanent refinement epoch over an immutable Value
// graph (DISJUNCT variants + CLOSURE captures), memoized per run on
// `ctx.gens.maxRefinementEpoch` for composite (DISJUNCT/CLOSURE) nodes only.
// Leaf values return in O(1) without touching any WeakMap. Returns -1 when no
// epoch-bound `refinedProps` is reachable (permanent refinements are absent
// from `ctx.gens.refinementEpoch` and stay live across every epoch).
function valueMaxRefinementEpoch(ctx, root) {
  if (!root || typeof root !== 'object') return -1;
  const epMap = ctx.gens.refinementEpoch;
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) {
    if (!root.refinedProps) return -1;
    const e = epMap.get(root.refinedProps);
    return e !== undefined ? e : -1;
  }
  const cache = ctx.gens.maxRefinementEpoch;
  if (cache) {
    const hit = cache.get(root);
    if (hit !== undefined) return hit;
  }
  // Iterative post-order DFS over composite nodes (`DISJUNCT` / `CLOSURE`).
  const nodeSt = [root];
  const phaseSt = [0];
  const maxSt = [-1];
  const cycSt = [0];
  const visiting = new Set();
  const localMemo = cache ? null : new Map();
  let sp = 1;
  let lastVal = -1;
  while (sp > 0) {
    sp--;
    const v = nodeSt[sp];
    const phase = phaseSt[sp];
    if (phase === 1) {
      const m = maxSt[sp];
      const sawCycle = cycSt[sp];
      visiting.delete(v);
      if (!sawCycle) {
        if (cache) cache.set(v, m);
        else localMemo.set(v, m);
      }
      lastVal = m;
      if (sp > 0) {
        if (m > maxSt[sp - 1]) maxSt[sp - 1] = m;
        if (sawCycle) cycSt[sp - 1] = 1;
      }
      continue;
    }
    const cached = cache ? cache.get(v) : localMemo.get(v);
    if (cached !== undefined) {
      lastVal = cached;
      if (sp > 0 && cached > maxSt[sp - 1]) maxSt[sp - 1] = cached;
      continue;
    }
    if (visiting.has(v)) {
      if (sp > 0) cycSt[sp - 1] = 1;
      continue;
    }
    visiting.add(v);
    let ownMax = -1;
    if (v.refinedProps) {
      const e = epMap.get(v.refinedProps);
      if (e !== undefined && e > ownMax) ownMax = e;
    }
    const curSlot = sp;
    nodeSt[sp] = v;
    phaseSt[sp] = 1;
    maxSt[sp] = ownMax;
    cycSt[sp] = 0;
    sp++;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      const vs = v.variants;
      for (let i = 0; i < vs.length; i++) {
        const c = vs[i];
        if (!c || typeof c !== 'object') continue;
        if (c.kind !== D.V.DISJUNCT && c.kind !== D.V.CLOSURE) {
          if (c.refinedProps) {
            const ce = epMap.get(c.refinedProps);
            if (ce !== undefined && ce > maxSt[curSlot]) maxSt[curSlot] = ce;
          }
          continue;
        }
        const cc = cache ? cache.get(c) : localMemo.get(c);
        if (cc !== undefined) {
          if (cc > maxSt[curSlot]) maxSt[curSlot] = cc;
          continue;
        }
        if (visiting.has(c)) { cycSt[curSlot] = 1; continue; }
        nodeSt[sp] = c;
        phaseSt[sp] = 0;
        maxSt[sp] = -1;
        cycSt[sp] = 0;
        sp++;
      }
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      const caps = v.captures;
      for (let i = 0; i < caps.length; i++) {
        const cv = caps[i] && caps[i].value;
        if (!cv || typeof cv !== 'object') continue;
        if (cv.kind !== D.V.DISJUNCT && cv.kind !== D.V.CLOSURE) {
          if (cv.refinedProps) {
            const ce = epMap.get(cv.refinedProps);
            if (ce !== undefined && ce > maxSt[curSlot]) maxSt[curSlot] = ce;
          }
          continue;
        }
        const cc = cache ? cache.get(cv) : localMemo.get(cv);
        if (cc !== undefined) {
          if (cc > maxSt[curSlot]) maxSt[curSlot] = cc;
          continue;
        }
        if (visiting.has(cv)) { cycSt[curSlot] = 1; continue; }
        nodeSt[sp] = cv;
        phaseSt[sp] = 0;
        maxSt[sp] = -1;
        cycSt[sp] = 0;
        sp++;
      }
    }
  }
  return lastVal;
}

// Returns true iff `root` carries an epoch-bound `refinedProps` map that was
// live at call entry (`entryMutCount`). Permanent refinements (absent from
// `ctx.gens.refinementEpoch`) stay live forever; when scoped mutations have
// occurred (`ctx.gens.scopedMutBumps > 0`), a map stamped at `ep < wantEp`
// can still be live across disjoint domain/alias-group bumps.
function valueHasLiveEpochRefinedProps(ctx, root, entryMutCount) {
  if (!ctx || !ctx.gens || !ctx.gens.hasRefinements || !root || typeof root !== 'object') return false;
  const curMc = ctx.epochs.mutCount || 0;
  const wantEp = entryMutCount != null ? entryMutCount : curMc;
  const g = ctx.gens;
  if (curMc === wantEp && g.liveMaps && g.liveMaps.size === 0) return false;
  const hasScoped = (g.scopedMutBumps || 0) > 0;
  const mapLiveAtWant = (rp) => !!rp && GEN.refinementLiveAt(ctx, rp, wantEp);
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) {
    return mapLiveAtWant(root.refinedProps);
  }
  const maxEp = valueMaxRefinementEpoch(ctx, root);
  if (maxEp < 0) return false;
  if (!hasScoped) {
    if (maxEp < wantEp) return false;
    if (maxEp === wantEp) return true;
  } else {
    if (maxEp === wantEp) return true;
    if (curMc === wantEp) {
      if (g.liveRefCacheEpoch !== curMc) {
        g.liveRefCacheEpoch = curMc;
        g.liveRefCache = new WeakMap();
      }
      const hit = g.liveRefCache.get(root);
      if (hit !== undefined) return hit;
    }
  }
  const cache = g.maxRefinementEpoch;
  const st = [root];
  const seen = new Set();
  let found = false;
  while (st.length > 0) {
    const v = st.pop();
    if (!v || seen.has(v)) continue;
    seen.add(v);
    if (mapLiveAtWant(v.refinedProps)) { found = true; break; }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      const vs = v.variants;
      for (let i = 0; i < vs.length; i++) {
        const c = vs[i];
        if (!c || typeof c !== 'object') continue;
        if (c.kind !== D.V.DISJUNCT && c.kind !== D.V.CLOSURE) {
          if (mapLiveAtWant(c.refinedProps)) { found = true; break; }
          continue;
        }
        const ce = cache ? cache.get(c) : undefined;
        if (ce !== undefined) {
          if (ce < 0) continue;
          if (!hasScoped && ce < wantEp) continue;
          if (ce === wantEp) { found = true; break; }
        }
        st.push(c);
      }
      if (found) break;
    } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
      const caps = v.captures;
      for (let i = 0; i < caps.length; i++) {
        const cv = caps[i] && caps[i].value;
        if (!cv || typeof cv !== 'object') continue;
        if (cv.kind !== D.V.DISJUNCT && cv.kind !== D.V.CLOSURE) {
          if (mapLiveAtWant(cv.refinedProps)) { found = true; break; }
          continue;
        }
        const ce = cache ? cache.get(cv) : undefined;
        if (ce !== undefined) {
          if (ce < 0) continue;
          if (!hasScoped && ce < wantEp) continue;
          if (ce === wantEp) { found = true; break; }
        }
        st.push(cv);
      }
      if (found) break;
    }
  }
  if (hasScoped && curMc === wantEp && g.liveRefCache) {
    g.liveRefCache.set(root, found);
  }
  return found;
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

function cellsFlowMetaEqual(ca, cb, auxMetaMask) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  const effMask = auxMetaMask === undefined ? D.AUX_META_ALL : auxMetaMask;
  const skipDh = !(effMask & D.AUX_META_DOM_SUBTREE);
  const skipNw = !(effMask & D.AUX_META_HAS_NON_WRITABLE);
  const skipAny = !(effMask & D.AUX_META_ARRAY_ANY);
  const skipLs = !(effMask & D.AUX_META_LENGTH_SHRUNK);
  for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
    const mName = D.CELL_VALUE_MAPS[mi];
    const ma = ca[mName];
    const mb = cb[mName];
    if (ma === mb) continue;
    const isMeta = mName === 'meta' && (skipDh || skipNw || skipAny || skipLs);
    const isDhKey = (k) => k === 'domSubtreeHtml' || k === 'domChildCleared' || k === 'domSubtreeChildren' ||
      k === 'domExactChildren' || k === 'domExactTag';
    if (!ma || !mb) {
      if (!isMeta) return false;
      const m = ma || mb;
      for (const k in m) {
        if (!Object.prototype.hasOwnProperty.call(m, k)) continue;
        if ((skipDh && isDhKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk')) continue;
        return false;
      }
      continue;
    }
    for (const k in ma) {
      if (!Object.prototype.hasOwnProperty.call(ma, k)) continue;
      if (isMeta && ((skipDh && isDhKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk'))) continue;
      if (!Object.prototype.hasOwnProperty.call(mb, k)) return false;
      if (ma[k] === mb[k]) continue;
      if (valueFlowMetaSig(ma[k]) !== valueFlowMetaSig(mb[k])) return false;
    }
    if (isMeta) {
      for (const k in mb) {
        if (!Object.prototype.hasOwnProperty.call(mb, k) || Object.prototype.hasOwnProperty.call(ma, k)) continue;
        if ((skipDh && isDhKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk')) continue;
        return false;
      }
    }
  }
  return true;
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
  if (origAtom.kind === D.V.OPAQUE && (origAtom.formula || origAtom.valId || origAtom.jsonDepth) &&
      (evAtom.kind === D.V.CONCRETE || evAtom.kind === D.V.ONE_OF ||
       evAtom.kind === D.V.INTERVAL || evAtom.kind === D.V.STR_PATTERN)) {
    if (origAtom.labels && origAtom.labels.size > 0) {
      if (!evAtom.labels) return false;
      for (const l of origAtom.labels) {
        if (!evAtom.labels.has(l)) return false;
      }
    }
    const strippedOrig = Object.assign({}, origAtom);
    delete strippedOrig.formula;
    delete strippedOrig.valId;
    delete strippedOrig.jsonDepth;
    if (D.leq(evAtom, strippedOrig, db, null, true)) return true;
  }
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

// Replays a summary's `writtenPatch` / `thrownPatch` map onto `heap`,
// applying a weak-update join for write-only fresh allocations (`freshWriteKeys`)
// whenever the cell already exists in `heap` and is still reachable from
// escaped objects, caller registers, or the call stack.
function applyWrittenPatchMap(heap, patchMap, freshWriteKeys, state, ctx, calleeFnId, deadGcObjIds) {
  if (!patchMap || patchMap.size === 0) return heap;
  if (heap && heap._readLog !== undefined) {
    for (const k of patchMap.keys()) D.noteFieldWritePoison(heap, k, null);
  }
  if (!freshWriteKeys || freshWriteKeys.size === 0) return D.overlayMergeMap(heap, patchMap);
  const inRec = !!(calleeFnId && state && Array.isArray(state.callStack) &&
    state.callStack.some(fr => fr && fr.funcId === calleeFnId));
  let h = heap;
  for (const [k, nv] of patchMap) {
    if (freshWriteKeys.has(k)) {
      const cur = D.overlayGetRaw(h, k);
      if (cur) {
        const provenDead = !inRec && !!(deadGcObjIds && deadGcObjIds.indexOf(k) !== -1);
        const isDeadUnescaped = provenDead || (!inRec &&
          !(ctx && ctx.alloc && ctx.alloc.escapedObjIds && ctx.alloc.escapedObjIds.has(k)) &&
          !(state && stateRegsMentionObjId(state, k)) &&
          !(state && stackHasObjId(state.callStack, k, D.overlayWithoutReadLog(h))));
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
  snapshotAncestorRecCutoffs,
  buildAncFrameSigsMap,
  snapshotCtxForRecPass,
  rollbackCtxForRecPass,
  valueHasLiveEpochRefinedProps,
  valueFlowMetaSig,
  cellsFlowMetaEqual,
  isValidParamNarrowing,
  paramSplitFp,
  paramCallabilityTag,
});
