// worklist/exit-summary.js — function exit summarization: exit-variant
// collection, boolean return predicate splitting, uncaught throw merging,
// and named-variable value-set recording (`ctx.walk.fnMayBe`).
//
// Strictly acyclic: depends only on ir.js, domain.js, smt.js, and worklist/refine.js.

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const SMT = require('../smt.js');
const {
  refineForBranch,
  refineClosureCellIfRead,
  refinementContradicts,
} = require('./refine.js');

// Return true iff `def` / `rv` is guaranteed to produce a boolean value
// whose branch refinement can expose predicate post-conditions (`e === '__proto__'`,
// `e !== 'constructor'`, `typeof x === 'string'`, `set.has(x)`, `!cond`, or a
// short-circuit boolean PHI).
function isBoolVal(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.CONCRETE) return typeof v.value === 'boolean';
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
      v.values.every(x => typeof x === 'boolean')) {
    return true;
  }
  if (v.typeName === 'Boolean' || v.typeName === 'boolean') return true;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
    for (let i = 0; i < v.variants.length; i++) {
      if (!isBoolVal(v.variants[i])) return false;
    }
    return true;
  }
  return false;
}

function isRefinableBoolReturn(rv, def, s, defs) {
  if (!rv || rv.kind === D.V.BOTTOM || rv.kind === D.V.CONCRETE) return false;
  if (isBoolVal(rv)) return true;
  if (!def) return false;
  if (def.op === OP.UN_OP && def.operator === '!') return true;
  if (def.op === OP.BIN_OP) {
    const op = def.operator;
    return op === '===' || op === '!==' || op === '==' || op === '!=' ||
      op === '<' || op === '<=' || op === '>' || op === '>=' ||
      op === 'in' || op === 'instanceof';
  }
  if (def.op === OP.CALL && (def.methodName === 'has' || def.methodName === 'includes' ||
      def.methodName === 'isArray' || def.methodName === 'test' ||
      def.methodName === 'hasOwn' || def.methodName === 'hasOwnProperty')) {
    return true;
  }
  if (def.op === OP.CALL && def.methodName === 'call' && def.thisArg != null &&
      def.args && def.args.length >= 2) {
    const fnVal = s ? D.getReg(s, def.thisArg) : null;
    if (fnVal && fnVal.kind === D.V.BOUND_METHOD &&
        fnVal.ownerType === 'Object' && fnVal.methodName === 'hasOwnProperty') {
      return true;
    }
    const fnDef = defs ? defs.get(def.thisArg) : null;
    if (fnDef && fnDef.op === OP.GET_PROP && fnDef.propName === 'hasOwnProperty') {
      return true;
    }
  }
  if (def.op === OP.PHI && Array.isArray(def.incoming) && def.incoming.length === 2 &&
      D.truthiness(rv) === null) {
    for (let i = 0; i < def.incoming.length; i++) {
      const inc = def.incoming[i];
      if (!inc || inc.value == null) continue;
      const incDef = defs ? defs.get(inc.value) : null;
      const incVal = s ? D.getReg(s, inc.value) : null;
      if (isBoolVal(incVal) ||
          (incDef && incDef.op !== OP.PHI && isRefinableBoolReturn(incVal || D.opaque([], 'Boolean', null), incDef, s, defs))) {
        return true;
      }
    }
  }
  return false;
}

// Collect per-variant exit states, return value, uncaught throws, and
// named variable value sets (`ctx.walk.fnMayBe`) once the CFG worklist reaches fixpoint.
function collectFunctionExitSummary(
  module, fn, cfg, initialState, variantOutStates, variantOutFrom, uncaughtThrowStates, thrownStates, ctx, typeDB, defs
) {
  const isTopFn = !!(module && fn === module.top);
  // Exit state: collect every variant that reached a RETURN
  // terminator. Evaluate each RETURN site's value in its own
  // variant state BEFORE joining exitState so guard-clause
  // early returns (`if (safe) return s; return undefined;`)
  // never have their refined register polluted by other paths.
  const exitVariants = [];
  const exitVariantReturns = [];
  const eachOutState = (list, cb) => {
    if (!list) return;
    for (let i = 0; i < list.length; i++) {
      const entry = list[i];
      if (!entry) continue;
      if (Array.isArray(entry)) {
        for (let j = 0; j < entry.length; j++) if (entry[j]) cb(entry[j], i);
      } else {
        cb(entry, i);
      }
    }
  };
  const isFormulaFalse = (f) => !!(f && f.value && f.value.kind === 'bool' && f.value.val === false);
  const isFormulaTrue = (f) => !!(f && f.value && f.value.kind === 'bool' && f.value.val === true);
  const paramsChanged = (baseS, nextS) => {
    if (!fn.params || fn.params.length === 0) return false;
    for (let pi = 0; pi < fn.params.length; pi++) {
      const pr = fn.params[pi];
      if (D.getReg(nextS, pr) !== D.getReg(baseS, pr)) return true;
    }
    return false;
  };
  let returnValue = null;
  const applyExitSlotCopies = (s, copies) => {
    if (!copies) return s;
    let out = s;
    for (let ci = 0; ci < copies.length; ci++) {
      const pair = copies[ci];
      const sv = D.getReg(out, pair[1]);
      if (sv && sv.kind !== D.V.BOTTOM) out = D.setReg(out, pair[0], sv);
    }
    return out;
  };
  const pushExit = (s, rv, copies, retReg) => {
    let outS = applyExitSlotCopies(s, copies);
    if (!isTopFn && !fn.isAsync && !fn.isGenerator && retReg != null && outS && outS.dynIdx) {
      outS = D.propagateDynIdxSameVal(outS, retReg, D.DYN_IDX_RET_REG);
    }
    exitVariants.push(outS);
    exitVariantReturns.push(rv);
    if (rv && rv.kind !== D.V.BOTTOM) {
      returnValue = returnValue ? D.join(returnValue, rv, typeDB) : rv;
    }
  };
  const canSplitBoolReturn = !isTopFn && !fn.isAsync && !fn.isGenerator && !!defs;
  for (const [blockId, block] of cfg.blocks) {
    const t = block.terminator;
    if (t && t.op === OP.RETURN) {
      const fromList = variantOutFrom ? variantOutFrom.get(blockId) : null;
      eachOutState(variantOutStates.get(blockId), (s, idx) => {
        const rv = t.value != null
          ? D.getReg(s, t.value)
          : D.concrete(undefined, undefined, null);
        if (canSplitBoolReturn && t.value != null && isRefinableBoolReturn(rv, defs.get(t.value), s, defs)) {
          const varPath = s.path || null;
          const condForm = (rv.formula && !rv.formula.witnessOnly) ? rv.formula : null;
          let tEdge = varPath;
          let fEdge = varPath;
          if (condForm) {
            tEdge = varPath ? SMT.mkAnd(varPath, condForm) : SMT.toBoolFormula(condForm);
            fEdge = varPath ? SMT.mkAnd(varPath, SMT.mkNot(condForm)) : SMT.mkNot(condForm);
          }
          if (isFormulaTrue(tEdge)) tEdge = null;
          if (isFormulaTrue(fEdge)) fEdge = null;
          const rawFrom = (fromList && fromList[idx]) || s._fromBlock || null;
          const effFrom = (rawFrom && rawFrom !== '__backedge__') ? rawFrom : null;
          const ts = refineForBranch(s, t.value, defs, true, typeDB, effFrom, cfg.blocks, blockId, ctx);
          const fs = refineForBranch(s, t.value, defs, false, typeDB, effFrom, cfg.blocks, blockId, ctx);
          if (ts.path && ts.path !== varPath) {
            tEdge = condForm ? SMT.mkAnd(ts.path, condForm) : ts.path;
            if (isFormulaTrue(tEdge)) tEdge = null;
          }
          if (fs.path && fs.path !== varPath) {
            fEdge = condForm ? SMT.mkAnd(fs.path, SMT.mkNot(condForm)) : fs.path;
            if (isFormulaTrue(fEdge)) fEdge = null;
          }
          const tFDead = isFormulaFalse(tEdge);
          const fFDead = isFormulaFalse(fEdge);
          const tRDead = refinementContradicts(s, ts);
          const fRDead = refinementContradicts(s, fs);
          const tDead = tFDead || tRDead;
          const fDead = fFDead || fRDead;
          const splitPrunedByCaller = varPath !== null && (
            (tFDead && !tRDead && !(condForm && isFormulaFalse(condForm))) ||
            (fFDead && !fRDead && !(condForm && isFormulaTrue(condForm)))
          );
          if (splitPrunedByCaller) {
            ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
            if (varPath.incompatible || (condForm && condForm.incompatible)) {
              ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
            }
          }
          if (ctx.frame.branchTestSyms && (condForm || ts.path !== varPath || fs.path !== varPath)) {
            const bts = ctx.frame.branchTestSyms;
            if (condForm && condForm.sorts) {
              for (const sn in condForm.sorts) bts.add(sn);
            }
            const addDelta = (p) => {
              if (!p || p === varPath) return;
              const dRes = SMT.extractPathDelta(varPath, p);
              const src = (dRes.ok && dRes.delta) ? dRes.delta : p;
              if (src && src.sorts) for (const sn in src.sorts) bts.add(sn);
            };
            addDelta(ts.path);
            addDelta(fs.path);
          }
          const refined = (tDead !== fDead) ||
            tEdge !== varPath || fEdge !== varPath ||
            ts.dynIdx !== s.dynIdx || fs.dynIdx !== s.dynIdx ||
            paramsChanged(s, ts) || paramsChanged(s, fs);
          if (refined && (!tDead || !fDead)) {
            const loc = (rv.provenance && rv.provenance[0]) || null;
            const strictBool = isBoolVal(rv);
            if (!tDead) {
              let tv;
              if (strictBool) {
                tv = D.concrete(true, 'boolean', loc, rv.labels);
                if (rv.assumptionIds && rv.assumptionIds.length > 0) tv = D.withAssumptionIds(tv, rv.assumptionIds);
              } else {
                const nt = D.getReg(ts, t.value);
                tv = (nt && nt.kind !== D.V.BOTTOM) ? nt : D.concrete(true, 'boolean', loc, rv.labels);
              }
              pushExit(D.withPath(ts, tEdge), tv, t.exitSlotCopies, t.value);
            }
            if (!fDead) {
              let fv;
              if (strictBool) {
                fv = D.concrete(false, 'boolean', loc, rv.labels);
                if (rv.assumptionIds && rv.assumptionIds.length > 0) fv = D.withAssumptionIds(fv, rv.assumptionIds);
              } else {
                const nf = D.getReg(fs, t.value);
                fv = (nf && nf.kind !== D.V.BOTTOM) ? nf : D.concrete(false, 'boolean', loc, rv.labels);
              }
              pushExit(D.withPath(fs, fEdge), fv, t.exitSlotCopies, t.value);
            }
            return;
          }
        }
        // ECMA-262 §13.5.3: `typeof x` returns one of at most 8 finite type-tag
        // strings. When a helper returns `typeof expr` with a multi-tag `OneOf`
        // and narrowing `expr` by each tag refines a parameter or `dynIdx` entry,
        // emit discriminated exit splits so callers branching on `getType() === "object"`
        // observe the narrowed type on each branch.
        if (canSplitBoolReturn && t.value != null &&
            rv && rv.kind === D.V.ONE_OF && rv.typeName === 'string' &&
            Array.isArray(rv.values) && rv.values.length >= 2) {
          const tDef = defs.get(t.value);
          if (tDef && tDef.op === OP.UN_OP && tDef.operator === 'typeof' && tDef.operand != null) {
            const innerReg = tDef.operand;
            const innerVal = D.getReg(s, innerReg);
            if (innerVal && innerVal.kind !== D.V.BOTTOM) {
              const loc = (rv.provenance && rv.provenance[0]) || null;
              const tagSplits = [];
              let anyRefined = false;
              for (let ti = 0; ti < rv.values.length; ti++) {
                const tag = rv.values[ti];
                if (typeof tag !== 'string') continue;
                const narrowed = D.refineByType(innerVal, tag, typeDB);
                if (!narrowed || narrowed.kind === D.V.BOTTOM) continue;
                let stTag = s;
                if (narrowed !== innerVal) {
                  stTag = D.setReg(stTag, innerReg, narrowed);
                  stTag = refineClosureCellIfRead(stTag, defs, innerReg, narrowed);
                }
                if (stTag.dynIdx !== s.dynIdx || paramsChanged(s, stTag)) anyRefined = true;
                let tv = D.concrete(tag, 'string', loc, rv.labels);
                if (rv.assumptionIds && rv.assumptionIds.length > 0) tv = D.withAssumptionIds(tv, rv.assumptionIds);
                tagSplits.push({ st: stTag, val: tv });
              }
              if (anyRefined && tagSplits.length >= 1) {
                for (let si = 0; si < tagSplits.length; si++) {
                  pushExit(tagSplits[si].st, tagSplits[si].val, t.exitSlotCopies, t.value);
                }
                return;
              }
            }
          }
        }
        pushExit(s, rv, t.exitSlotCopies, t.value);
      });
    }
  }
  const getExitLiveRegs = () => {
    if (isTopFn) return null;
    if (fn._exitLiveRegs !== undefined) return fn._exitLiveRegs;
    const s = new Set();
    if (fn._finalSlotRegs) {
      for (const sk in fn._finalSlotRegs) {
        if (fn._finalSlotRegs[sk] != null) s.add(fn._finalSlotRegs[sk]);
      }
    }
    if (fn.returns) {
      for (let ri = 0; ri < fn.returns.length; ri++) {
        if (fn.returns[ri] != null) s.add(fn.returns[ri]);
      }
    }
    if (fn.params) {
      for (let pi = 0; pi < fn.params.length; pi++) {
        if (typeof fn.params[pi] === 'string') s.add(fn.params[pi]);
      }
    }
    if (fn._paramAliasRegs) {
      for (const r of fn._paramAliasRegs) s.add(r);
    }
    if (fn.name && fn._finalScope) {
      for (const vn in fn._finalScope) {
        if (fn._finalScope[vn] != null) s.add(fn._finalScope[vn]);
      }
    }
    fn._exitLiveRegs = s;
    return s;
  };
  // When every exit variant returns a concrete boolean (`true` / `false`),
  // collapse all `true` variants into one and all `false` variants into one so
  // chained predicates (`a || b || c`) always produce at most 2 exit variants.
  // Preserve strict parameter callability separation (`'obj'` vs `'fn'`) on
  // small predicates (`<= 2` params, e.g. `typeof x == 'object' || typeof x == 'function'`)
  // so callable functions and non-callable objects never cross-contaminate.
  if (exitVariants.length > 2) {
    let allBoolConc = true;
    for (let i = 0; i < exitVariantReturns.length; i++) {
      const r = exitVariantReturns[i];
      if (!(r && r.kind === D.V.CONCRETE && typeof r.value === 'boolean')) {
        allBoolConc = false;
        break;
      }
    }
    if (allBoolConc) {
      const collapseLiveRegs = getExitLiveRegs();
      let splitParamIdx = -1;
      if (fn && Array.isArray(fn.params) && fn.params.length >= 1 && fn.params.length <= 2) {
        for (let pi = 0; pi < fn.params.length; pi++) {
          if (pi === fn.restParamIndex) continue;
          const pr = fn.params[pi];
          let tObj = false, tFn = false, fObj = false, fFn = false;
          for (let i = 0; i < exitVariants.length; i++) {
            const ct = D.valueCallabilityTag(D.getReg(exitVariants[i], pr), typeDB);
            if (!ct) continue;
            if (exitVariantReturns[i].value === true) {
              if (ct === 'obj') tObj = true;
              else if (ct === 'fn') tFn = true;
            } else {
              if (ct === 'obj') fObj = true;
              else if (ct === 'fn') fFn = true;
            }
          }
          if ((tObj && tFn) || (fObj && fFn)) {
            splitParamIdx = pi;
            break;
          }
        }
      }
      if (splitParamIdx >= 0) {
        const pr = fn.params[splitParamIdx];
        const bucketMap = new Map();
        const buckets = [];
        for (let i = 0; i < exitVariants.length; i++) {
          const bVal = exitVariantReturns[i].value === true ? 'T' : 'F';
          const ct = D.valueCallabilityTag(D.getReg(exitVariants[i], pr), typeDB);
          const bk = bVal + ':' + ct;
          let entry = bucketMap.get(bk);
          if (!entry) {
            entry = { st: exitVariants[i], ret: exitVariantReturns[i] };
            bucketMap.set(bk, entry);
            buckets.push(entry);
          } else {
            entry.st = D.joinStates(entry.st, exitVariants[i], typeDB, collapseLiveRegs);
            entry.ret = D.join(entry.ret, exitVariantReturns[i], typeDB);
          }
        }
        exitVariants.length = 0;
        exitVariantReturns.length = 0;
        for (let bi = 0; bi < buckets.length; bi++) {
          exitVariants.push(buckets[bi].st);
          exitVariantReturns.push(buckets[bi].ret);
        }
      } else {
        let tState = null;
        let tRet = null;
        let fState = null;
        let fRet = null;
        for (let i = 0; i < exitVariants.length; i++) {
          if (exitVariantReturns[i].value === true) {
            tState = tState ? D.joinStates(tState, exitVariants[i], typeDB, collapseLiveRegs) : exitVariants[i];
            tRet = tRet ? D.join(tRet, exitVariantReturns[i], typeDB) : exitVariantReturns[i];
          } else {
            fState = fState ? D.joinStates(fState, exitVariants[i], typeDB, collapseLiveRegs) : exitVariants[i];
            fRet = fRet ? D.join(fRet, exitVariantReturns[i], typeDB) : exitVariantReturns[i];
          }
        }
        exitVariants.length = 0;
        exitVariantReturns.length = 0;
        if (tState) { exitVariants.push(tState); exitVariantReturns.push(tRet); }
        if (fState) { exitVariants.push(fState); exitVariantReturns.push(fRet); }
      }
    }
  }
  // If the function has no explicit Return-terminated block
  // (void function), fall back to the exit block's variants.
  if (exitVariants.length === 0) {
    eachOutState(variantOutStates.get(cfg.exit), (s) => {
      exitVariants.push(applyExitSlotCopies(s, fn._exitSlotFallbackCopies));
      exitVariantReturns.push(D.concrete(undefined, undefined, null));
    });
  }
  const exitLiveRegs = (!isTopFn && exitVariants.length > 1) ? getExitLiveRegs() : null;
  let exitState = null;
  for (const s of exitVariants) {
    exitState = exitState ? D.joinStates(exitState, s, typeDB, exitLiveRegs) : s;
  }
  if (!exitState) exitState = initialState;

  // Uncaught throws leaving the function (used by async functions
  // to populate the returned Promise's `rejectionValue` and by
  // callers' enclosing try/catch handlers). Also retain
  // the throwing states' heap overlays (`thrownHeap`) so objects
  // allocated just before `throw` (like `new Error(tainted)`) remain
  // dereferenceable in the caller's exception handler.
  let thrownValue = null;
  let thrownHeap = null;
  let seenThrownHeaps = null;
  const mergeThrownHeap = (h) => {
    if (!h) return;
    if (!thrownHeap) {
      thrownHeap = h;
      return;
    }
    if (thrownHeap === h) return;
    if (!seenThrownHeaps) seenThrownHeaps = new Set([thrownHeap]);
    if (seenThrownHeaps.has(h)) return;
    seenThrownHeaps.add(h);
    thrownHeap = D.joinHeaps(thrownHeap, h, typeDB);
  };
  let hasThrownPathSample = false;
  let thrownPath = null;
  const recordThrownPath = (p) => {
    if (!hasThrownPathSample) {
      hasThrownPathSample = true;
      thrownPath = p || null;
    } else {
      thrownPath = D.joinPaths(thrownPath, p || null);
    }
  };
  for (const [blockId, block] of cfg.blocks) {
    const t = block.terminator;
    if (t && t.op === OP.THROW && t.value != null) {
      eachOutState(variantOutStates.get(blockId), (s) => {
        const tv = D.getReg(s, t.value);
        if (tv && tv.kind !== D.V.BOTTOM) {
          thrownValue = thrownValue ? D.join(thrownValue, tv, typeDB) : tv;
          mergeThrownHeap(s.heap);
        }
        recordThrownPath(s.path);
        thrownStates.push(s);
      });
    }
  }
  for (const s of uncaughtThrowStates) {
    if (!s) continue;
    const pt = D.pendingThrown(s);
    const tv = pt || D.opaque([], 'Error', null);
    thrownValue = thrownValue ? D.join(thrownValue, tv, typeDB) : tv;
    mergeThrownHeap(s.heap);
    recordThrownPath(s.path);
  }
  let mayThrow = false;
  for (const s of exitVariants) {
    if (!s) continue;
    const pt = D.pendingThrown(s);
    if (pt) {
      thrownValue = thrownValue ? D.join(thrownValue, pt, typeDB) : pt;
      mergeThrownHeap(s.heap);
      recordThrownPath(s.path);
    }
    if (D.mayThrow(s)) {
      mayThrow = true;
      if (!pt) recordThrownPath(s.path);
    }
  }
  const alwaysThrows = exitVariants.length === 0 && !!(thrownValue && thrownValue.kind !== D.V.BOTTOM);

  // Record named variable value sets for `trace.mayBe` / `query.valueSetOf`.
  if (fn._finalScope && exitState && exitState.regs) {
    if (!ctx.walk.fnMayBe) ctx.walk.fnMayBe = Object.create(null);
    const prefix = !isTopFn && fn.name ? fn.name + '.' : '';
    for (const varName in fn._finalScope) {
      const reg = fn._finalScope[varName];
      let val = D.getReg(exitState, reg);
      if (!val || val.kind === D.V.BOTTOM) continue;
      if (val.kind === D.V.OBJECT && val.typeName === 'ClosureCell' && val.objId && exitState.heap) {
        const cc = D.overlayGet(exitState.heap, val.objId);
        if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v !== undefined) {
          val = cc.fields.v;
        }
      }
      if (!val || val.kind === D.V.BOTTOM) continue;
      const key = isTopFn ? varName : (prefix ? prefix + varName : null);
      if (!key) continue;
      ctx.walk.fnMayBe[key] = ctx.walk.fnMayBe[key] ? D.join(ctx.walk.fnMayBe[key], val, typeDB) : val;
    }
  }

  if (isTopFn && exitState) ctx.walk.liveTopState = exitState;

  if (exitVariants.length > 0 && !returnValue) {
    returnValue = D.bottom();
  }

  return {
    exitState,
    exitVariants,
    exitVariantReturns,
    returnValue,
    thrownValue,
    thrownHeap,
    thrownPath,
    alwaysThrows,
    mayThrow,
  };
}

module.exports = {
  collectFunctionExitSummary,
};
