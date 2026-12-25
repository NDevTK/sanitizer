// transfer/interproc/param-analysis.js — static CFG parameter-usage
// reachability, finite dispatch-table key detection, and call-site parameter
// mutation analysis.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const { effectSummaryOf } = require('../effects.js');
const { getFunctionById } = require('../primitives.js');
const { buildDefs, computeBlockLiveIn } = require('../../worklist/liveness.js');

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

module.exports = Object.freeze({
  computeStaticUsedParams,
  getRootFrameReachable,
  isFiniteTableDispatchKey,
  canParamBeMutatedAtCall,
});
