// taint-sites.js — Instruction-level taint-site recording and exact CFG
// post-dominator control-dependence tracking for attacker-affected code slicing.
//
// Strictly iterative, zero silent catches, zero hidden caps, zero cycles
// (depends only on ir.js and domain.js).

'use strict';

const { OP } = require('./ir.js');
const D = require('./domain.js');

const _pdomCache = new WeakMap(); // cfg -> { ipdom: Map<blockId, blockId | '__EXIT__'> }

function hasLabels(v) {
  return !!(v && v.labels && v.labels.size > 0);
}

function addLabelsInto(target, labels) {
  if (!labels) return;
  for (const l of labels) target.add(l);
}

function addRegLabelsFast(state, reg, cur) {
  if (reg == null) return cur;
  const v = D.getReg(state, reg);
  const ls = v && v.labels;
  if (!ls || ls.size === 0) return cur;
  if (!cur) return ls;
  if (cur === ls) return cur;
  for (const l of ls) {
    if (!cur.has(l)) {
      const dst = new Set(cur);
      for (const l2 of ls) dst.add(l2);
      return dst;
    }
  }
  return cur;
}

// Allocation-free fast path when an instruction touches zero tainted values
// or a single label set (the overwhelmingly common case).
function collectInstrDataLabels(state, instr) {
  if (!state || !instr) return null;
  const op = instr.op;
  if (op === OP.FUNC || op === OP.PHI) return null;
  if (op === OP.CONST || op === OP.GET_GLOBAL || op === OP.GET_THIS ||
      op === OP.GET_ARGS || op === OP.OPAQUE) {
    if (instr.dest == null) return null;
    const v = D.getReg(state, instr.dest);
    return (v && v.labels && v.labels.size > 0) ? v.labels : null;
  }
  if (op === OP.SET_GLOBAL) {
    if (instr.value == null) return null;
    const v = D.getReg(state, instr.value);
    return (v && v.labels && v.labels.size > 0) ? v.labels : null;
  }
  let out = null;
  switch (op) {
    case OP.BIN_OP:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.left, out);
      return addRegLabelsFast(state, instr.right, out);
    case OP.UN_OP:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      return addRegLabelsFast(state, instr.operand, out);
    case OP.GET_PROP:
    case OP.DELETE_PROP:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      return addRegLabelsFast(state, instr.object, out);
    case OP.GET_INDEX:
    case OP.DELETE_INDEX:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.object, out);
      return addRegLabelsFast(state, instr.key, out);
    case OP.SET_PROP:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.object, out);
      return addRegLabelsFast(state, instr.value, out);
    case OP.SET_INDEX:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.object, out);
      out = addRegLabelsFast(state, instr.key, out);
      return addRegLabelsFast(state, instr.value, out);
    case OP.CALL:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.callee, out);
      out = addRegLabelsFast(state, instr.thisArg, out);
      if (Array.isArray(instr.args)) {
        for (let i = 0; i < instr.args.length; i++) out = addRegLabelsFast(state, instr.args[i], out);
      }
      return out;
    case OP.NEW:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.ctor, out);
      if (Array.isArray(instr.args)) {
        for (let i = 0; i < instr.args.length; i++) out = addRegLabelsFast(state, instr.args[i], out);
      }
      return out;
    case OP.CAST:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      return addRegLabelsFast(state, instr.source, out);
    case OP.YIELD:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      return addRegLabelsFast(state, instr.value, out);
    case OP.ALLOC:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.restSource, out);
      if (Array.isArray(instr.elements)) {
        for (let i = 0; i < instr.elements.length; i++) out = addRegLabelsFast(state, instr.elements[i], out);
      }
      if (instr.properties) {
        for (const k in instr.properties) out = addRegLabelsFast(state, instr.properties[k], out);
      }
      if (instr.fields && typeof instr.fields[Symbol.iterator] === 'function') {
        for (const pair of instr.fields) {
          if (Array.isArray(pair)) out = addRegLabelsFast(state, pair[1], out);
        }
      }
      if (instr.getters && typeof instr.getters[Symbol.iterator] === 'function') {
        for (const pair of instr.getters) {
          if (Array.isArray(pair)) out = addRegLabelsFast(state, pair[1], out);
        }
      }
      if (instr.setters && typeof instr.setters[Symbol.iterator] === 'function') {
        for (const pair of instr.setters) {
          if (Array.isArray(pair)) out = addRegLabelsFast(state, pair[1], out);
        }
      }
      if (instr.meta && typeof instr.meta[Symbol.iterator] === 'function') {
        for (const pair of instr.meta) {
          if (Array.isArray(pair)) out = addRegLabelsFast(state, pair[1], out);
        }
      }
      if (Array.isArray(instr.entries)) {
        for (let i = 0; i < instr.entries.length; i++) {
          const e = instr.entries[i];
          if (e) {
            out = addRegLabelsFast(state, e.valReg, out);
            out = addRegLabelsFast(state, e.keyReg, out);
            out = addRegLabelsFast(state, e.reg, out);
          }
        }
      }
      if (Array.isArray(instr.computed)) {
        for (let i = 0; i < instr.computed.length; i++) {
          out = addRegLabelsFast(state, instr.computed[i].keyReg, out);
          out = addRegLabelsFast(state, instr.computed[i].valReg, out);
        }
      }
      if (Array.isArray(instr.spreads)) {
        for (let i = 0; i < instr.spreads.length; i++) {
          const sp = instr.spreads[i];
          if (typeof sp === 'string') out = addRegLabelsFast(state, sp, out);
          else if (sp && sp.reg) out = addRegLabelsFast(state, sp.reg, out);
        }
      }
      return out;
    default:
      if (instr.dest != null) out = addRegLabelsFast(state, instr.dest, out);
      out = addRegLabelsFast(state, instr.callee, out);
      out = addRegLabelsFast(state, instr.ctor, out);
      out = addRegLabelsFast(state, instr.thisArg, out);
      out = addRegLabelsFast(state, instr.object, out);
      out = addRegLabelsFast(state, instr.key, out);
      out = addRegLabelsFast(state, instr.value, out);
      out = addRegLabelsFast(state, instr.left, out);
      out = addRegLabelsFast(state, instr.right, out);
      out = addRegLabelsFast(state, instr.arg, out);
      out = addRegLabelsFast(state, instr.operand, out);
      out = addRegLabelsFast(state, instr.target, out);
      out = addRegLabelsFast(state, instr.src, out);
      out = addRegLabelsFast(state, instr.source, out);
      out = addRegLabelsFast(state, instr.iterable, out);
      out = addRegLabelsFast(state, instr.restSource, out);
      if (Array.isArray(instr.args)) {
        for (let i = 0; i < instr.args.length; i++) out = addRegLabelsFast(state, instr.args[i], out);
      }
      return out;
  }
}

function recordTaintSite(ctx, module, fnId, blockId, instr, kind, labels) {
  if (!ctx || !ctx.walk || !ctx.walk.taintSites || !module || !instr || instr._id == null || !labels) return;
  if (ctx.taintEnabled === false) return;
  const siteKey = (module === ctx.module) ? instr._id : (fnId + ':' + blockId + ':' + instr._id);
  let entry = ctx.walk.taintSites.get(siteKey);
  if (entry) {
    if (kind === 'data') {
      if (entry.hasData && entry._lastDataLabels === labels) return;
      entry.hasData = true;
      entry._lastDataLabels = labels;
    } else if (kind === 'control') {
      if (entry.hasControl && entry._lastCtrlLabels === labels) return;
      entry.hasControl = true;
      entry._lastCtrlLabels = labels;
    }
    addLabelsInto(entry.labels, labels);
    return;
  }
  const rawLoc = module.sourceMap && module.sourceMap.get(instr._id);
  if (!rawLoc || !rawLoc.file) return;
  entry = {
    fnId,
    blockId,
    op: instr.op,
    hasData: kind === 'data',
    hasControl: kind === 'control',
    labels: new Set(),
    location: rawLoc,
    _lastDataLabels: kind === 'data' ? labels : null,
    _lastCtrlLabels: kind === 'control' ? labels : null,
  };
  addLabelsInto(entry.labels, labels);
  ctx.walk.taintSites.set(siteKey, entry);
}

function recordInstrTaintSite(ctx, module, fnId, blockId, state, instr, activeCtrlLabels) {
  if (!ctx || ctx.taintEnabled === false || !ctx.walk || !ctx.walk.taintSites) return;
  const dataLabels = collectInstrDataLabels(state, instr);
  if (!dataLabels && !activeCtrlLabels) return;
  if (dataLabels) recordTaintSite(ctx, module, fnId, blockId, instr, 'data', dataLabels);
  if (activeCtrlLabels) recordTaintSite(ctx, module, fnId, blockId, instr, 'control', activeCtrlLabels);
}

function recordTerminatorTaintSite(ctx, module, fnId, blockId, state, term, activeCtrlLabels) {
  if (!ctx || ctx.taintEnabled === false || !ctx.walk || !ctx.walk.taintSites || !term) return;
  if (term.op === OP.RETURN || term.op === OP.THROW) {
    if (term.value != null) {
      const v = D.getReg(state, term.value);
      if (v && v.labels && v.labels.size > 0) {
        recordTaintSite(ctx, module, fnId, blockId, term, 'data', v.labels);
      }
    }
    if (activeCtrlLabels) recordTaintSite(ctx, module, fnId, blockId, term, 'control', activeCtrlLabels);
    return;
  }
  if (term.op === OP.BRANCH) {
    if (term.cond != null) {
      const v = D.getReg(state, term.cond);
      if (v && v.labels && v.labels.size > 0) {
        recordTaintSite(ctx, module, fnId, blockId, term, 'control', v.labels);
      }
    }
    if (activeCtrlLabels) recordTaintSite(ctx, module, fnId, blockId, term, 'control', activeCtrlLabels);
    return;
  }
  if (term.op === OP.SWITCH) {
    let swLabels = addRegLabelsFast(state, term.discriminant, null);
    if (Array.isArray(term.cases)) {
      for (let i = 0; i < term.cases.length; i++) {
        swLabels = addRegLabelsFast(state, term.cases[i].test, swLabels);
      }
    }
    if (swLabels) recordTaintSite(ctx, module, fnId, blockId, term, 'control', swLabels);
    if (activeCtrlLabels) recordTaintSite(ctx, module, fnId, blockId, term, 'control', activeCtrlLabels);
    return;
  }
  if (activeCtrlLabels) {
    recordTaintSite(ctx, module, fnId, blockId, term, 'control', activeCtrlLabels);
  }
}

function stampBlockControlTaint(ctx, module, fn, blockId, labels) {
  if (!ctx || !module || !fn || !fn.cfg || !labels || labels.size === 0) return;
  const block = fn.cfg.blocks.get(blockId);
  if (!block) return;
  const instrs = block.instructions;
  for (let i = 0; i < instrs.length; i++) {
    if (instrs[i].op !== OP.FUNC) {
      recordTaintSite(ctx, module, fn.id, blockId, instrs[i], 'control', labels);
    }
  }
  if (block.terminator) {
    recordTaintSite(ctx, module, fn.id, blockId, block.terminator, 'control', labels);
  }
}

function addFnCtrlTaint(ctx, fnId, labels) {
  if (!ctx || !ctx.walk || !ctx.walk.ctrlTaintedFns || !fnId || !labels || labels.size === 0) return;
  if (ctx.taintEnabled === false) return;
  let set = ctx.walk.ctrlTaintedFns.get(fnId);
  if (!set) {
    set = new Set();
    ctx.walk.ctrlTaintedFns.set(fnId, set);
  }
  addLabelsInto(set, labels);
}

function recordFnCallEdge(ctx, callerFnId, calleeFnId) {
  if (!ctx || !ctx.walk || !ctx.walk.fnCallees || !callerFnId || !calleeFnId) return;
  if (callerFnId === calleeFnId) return;
  let set = ctx.walk.fnCallees.get(callerFnId);
  if (!set) {
    set = new Set();
    ctx.walk.fnCallees.set(callerFnId, set);
  }
  set.add(calleeFnId);
}

// Compute immediate post-dominators of `cfg` using iterative Cooper–Harvey–Kennedy
// on the reversed CFG rooted at a virtual EXIT node. Strictly iterative; cached
// per CFG object via WeakMap (never mutates cached IR modules).
function getPostDominators(cfg) {
  let cached = _pdomCache.get(cfg);
  if (cached) return cached;

  const EXIT = '__EXIT__';
  const blocks = cfg.blocks;
  const succsOf = new Map();
  const predsOf = new Map();
  succsOf.set(EXIT, []);
  predsOf.set(EXIT, []);

  for (const [bid, blk] of blocks) {
    const s = Array.isArray(blk.succs) ? blk.succs.slice() : [];
    const p = Array.isArray(blk.preds) ? blk.preds.slice() : [];
    succsOf.set(bid, s);
    predsOf.set(bid, p);
    if (s.length === 0) {
      s.push(EXIT);
      predsOf.get(EXIT).push(bid);
    }
  }

  // Ensure every block (including infinite-loop SCCs with no natural exit) can
  // reach EXIT in the reversed CFG by running reverse DFS from EXIT and
  // connecting any unvisited block directly to EXIT.
  const computeRevRpo = () => {
    const visited = new Set([EXIT]);
    const postorder = [];
    const stack = [{ id: EXIT, idx: 0 }];
    while (stack.length > 0) {
      const top = stack[stack.length - 1];
      const ps = predsOf.get(top.id) || [];
      if (top.idx < ps.length) {
        const prev = ps[top.idx++];
        if (!visited.has(prev)) {
          visited.add(prev);
          stack.push({ id: prev, idx: 0 });
        }
      } else {
        stack.pop();
        postorder.push(top.id);
      }
    }
    return { visited, postorder };
  };

  let rev = computeRevRpo();
  if (rev.visited.size < blocks.size + 1) {
    let added = false;
    for (const bid of blocks.keys()) {
      if (!rev.visited.has(bid)) {
        succsOf.get(bid).push(EXIT);
        predsOf.get(EXIT).push(bid);
        added = true;
      }
    }
    if (added) rev = computeRevRpo();
  }

  const rpo = rev.postorder.reverse(); // EXIT is rpo[0]
  const rpoIdx = new Map();
  for (let i = 0; i < rpo.length; i++) rpoIdx.set(rpo[i], i);

  const ipdom = new Map();
  ipdom.set(EXIT, EXIT);

  const intersect = (b1, b2) => {
    let f1 = b1;
    let f2 = b2;
    while (f1 !== f2) {
      while (rpoIdx.get(f1) > rpoIdx.get(f2)) f1 = ipdom.get(f1);
      while (rpoIdx.get(f2) > rpoIdx.get(f1)) f2 = ipdom.get(f2);
    }
    return f1;
  };

  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 1; i < rpo.length; i++) {
      const b = rpo[i];
      const ss = succsOf.get(b) || [];
      let newIdom = null;
      for (let si = 0; si < ss.length; si++) {
        const s = ss[si];
        if (!ipdom.has(s)) continue;
        newIdom = newIdom === null ? s : intersect(s, newIdom);
      }
      if (newIdom !== null && ipdom.get(b) !== newIdom) {
        ipdom.set(b, newIdom);
        changed = true;
      }
    }
  }

  cached = { ipdom, byBranch: new Map() };
  _pdomCache.set(cfg, cached);
  return cached;
}

// Return the set of blocks strictly control-dependent on `branchBlockId`
// (all blocks reachable from `branchBlockId`'s successors before reaching
// `ipdom(branchBlockId)`).
function computeControlDependentBlocks(cfg, branchBlockId) {
  if (!cfg || !cfg.blocks || !cfg.blocks.has(branchBlockId)) return [];
  const pdom = getPostDominators(cfg);
  const hit = pdom.byBranch.get(branchBlockId);
  if (hit) return hit;

  const stop = pdom.ipdom.get(branchBlockId);
  const blk = cfg.blocks.get(branchBlockId);
  const succs = blk && Array.isArray(blk.succs) ? blk.succs : [];
  const visited = new Set();
  const queue = [];
  for (let i = 0; i < succs.length; i++) {
    const s = succs[i];
    if (s !== stop && s !== branchBlockId && !visited.has(s)) {
      visited.add(s);
      queue.push(s);
    }
  }
  const out = [];
  let qi = 0;
  while (qi < queue.length) {
    const cur = queue[qi++];
    out.push(cur);
    const cb = cfg.blocks.get(cur);
    const cSuccs = cb && Array.isArray(cb.succs) ? cb.succs : [];
    for (let i = 0; i < cSuccs.length; i++) {
      const ns = cSuccs[i];
      if (ns !== stop && ns !== branchBlockId && !visited.has(ns)) {
        visited.add(ns);
        queue.push(ns);
      }
    }
  }
  pdom.byBranch.set(branchBlockId, out);
  return out;
}

// Propagate `ctx.walk.ctrlTaintedFns` transitively across `ctx.walk.fnCallees`
// so control-tainted calls that hit the summary cache still mark every reached
// block in their transitive callees.
function expandControlTaintedFunctions(ctrlTaintedFns, fnCallees) {
  const expanded = new Map();
  if (!ctrlTaintedFns || ctrlTaintedFns.size === 0) return expanded;
  const queue = [];
  for (const [fnId, lbls] of ctrlTaintedFns) {
    if (!lbls || lbls.size === 0) continue;
    expanded.set(fnId, new Set(lbls));
    queue.push(fnId);
  }
  let qi = 0;
  while (qi < queue.length) {
    const curFn = queue[qi++];
    const curLbls = expanded.get(curFn);
    const callees = fnCallees ? fnCallees.get(curFn) : null;
    if (!callees) continue;
    for (const calleeId of callees) {
      let targetSet = expanded.get(calleeId);
      let grew = false;
      if (!targetSet) {
        targetSet = new Set();
        expanded.set(calleeId, targetSet);
        grew = true;
      }
      for (const l of curLbls) {
        if (!targetSet.has(l)) {
          targetSet.add(l);
          grew = true;
        }
      }
      if (grew) queue.push(calleeId);
    }
  }
  return expanded;
}

module.exports = Object.freeze({
  hasLabels,
  recordInstrTaintSite,
  recordTerminatorTaintSite,
  stampBlockControlTaint,
  addFnCtrlTaint,
  recordFnCallEdge,
  computeControlDependentBlocks,
  expandControlTaintedFunctions,
});
