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
const { cwKeyCouldMatchProp } = require('../props/helpers.js');
const { buildDefs } = require('../../worklist/liveness.js');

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
  const cfg = fn.cfg;
  const nParams = fn.params.length;
  const useBitmask = nParams <= 30;
  const allParamsMask = useBitmask ? ((1 << nParams) - 1) : 0;
  const paramRegToIdx = new Map();
  for (let pi = 0; pi < nParams; pi++) {
    const pr = fn.params[pi];
    if (typeof pr === 'string') paramRegToIdx.set(pr, pi);
  }
  const numBlocks = cfg.blocks.size;
  if (numBlocks === 0) {
    fn._staticParamReachInfo = null;
    return null;
  }
  const defs = buildDefs(fn);

  const bidList = new Array(numBlocks);
  const bidToIdx = new Map();
  let bSeq = 0;
  for (const [bid] of cfg.blocks) {
    bidList[bSeq] = bid;
    bidToIdx.set(bid, bSeq++);
  }
  const entryIdx = bidToIdx.get(cfg.entry);
  if (entryIdx === undefined) {
    fn._staticParamReachInfo = null;
    return null;
  }

  // Pass 1: def counts and hoisted parameter captures across blocks (matches
  // `liveness.js` capture-reachability rules without running backward liveness).
  const defCounts = new Map();
  const hoistedParamBits = useBitmask ? { mask: 0 } : null;
  const hoistedParamIdxs = [];
  const hoistedParamSeen = useBitmask ? null : new Uint8Array(nParams);
  const markHoistedParam = (r) => {
    const pi = paramRegToIdx.get(r);
    if (pi === undefined) return;
    if (useBitmask) {
      hoistedParamBits.mask |= (1 << pi);
    } else if (!hoistedParamSeen[pi]) {
      hoistedParamSeen[pi] = 1;
      hoistedParamIdxs.push(pi);
    }
  };
  for (let bi = 0; bi < numBlocks; bi++) {
    const block = cfg.blocks.get(bidList[bi]);
    const ins = block.instructions;
    let seenDefInBlock = null;
    for (let ii = 0; ii < ins.length; ii++) {
      const instr = ins[ii];
      if (instr.op === OP.FUNC && instr.captures) {
        for (let ci = 0; ci < instr.captures.length; ci++) {
          const c = instr.captures[ci];
          if (!c) continue;
          if (typeof c.outerReg === 'string' && (!c.slotKey || !(seenDefInBlock && seenDefInBlock.has(c.outerReg)))) {
            markHoistedParam(c.outerReg);
          }
          if (typeof c.finalOuterReg === 'string' && c.finalOuterReg !== c.outerReg) {
            markHoistedParam(c.finalOuterReg);
          }
        }
      }
      const d = instr.dest;
      if (d != null) {
        defCounts.set(d, (defCounts.get(d) || 0) + 1);
        if (paramRegToIdx.has(d)) {
          if (!seenDefInBlock) seenDefInBlock = new Set();
          seenDefInBlock.add(d);
        }
      }
    }
  }
  const hasHoistedParams = useBitmask ? (hoistedParamBits.mask !== 0) : (hoistedParamIdxs.length > 0);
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
  let alwaysUsedMask = 0;
  if (fn._finalSlotRegs) {
    for (const sk in fn._finalSlotRegs) {
      if (capturedKeys && !capturedKeys.has(sk)) continue;
      const pi = paramRegToIdx.get(fn._finalSlotRegs[sk]);
      if (pi !== undefined) {
        alwaysUsed[pi] = 1;
        if (useBitmask) alwaysUsedMask |= (1 << pi);
      }
    }
  }

  // Pass 2: direct per-block parameter use extraction + integer-indexed CFG.
  const blockParamMask = useBitmask ? new Uint32Array(numBlocks) : null;
  const blockParamList = useBitmask ? null : new Array(numBlocks);
  const succIdxArr = new Array(numBlocks);
  // Sparse edge-triggered PHI param uses: indexed by predecessor block index,
  // flat triples `[targetIdx, paramIdx, ...]` (only populated for PHIs whose
  // incoming operand is directly a formal parameter register).
  let phiUsesByPred = null;
  const lbParamCache = new Map();
  const EMPTY_LB_PARAM_INFO = { map: null, list: null };
  const getLbParamList = (lb) => {
    const hit = lbParamCache.get(lb);
    if (hit !== undefined) return hit.list;
    const chain = [];
    let cur = lb;
    while (cur && cur !== Object.prototype && !lbParamCache.has(cur)) {
      chain.push(cur);
      cur = Object.getPrototypeOf(cur);
    }
    let parentInfo = (cur && cur !== Object.prototype) ? lbParamCache.get(cur) : EMPTY_LB_PARAM_INFO;
    for (let ci = chain.length - 1; ci >= 0; ci--) {
      const node = chain[ci];
      const ownKs = Object.keys(node);
      const pMap = parentInfo.map;
      let changed = false;
      for (let ki = 0; ki < ownKs.length; ki++) {
        const k = ownKs[ki];
        const r = node[k];
        const pi = typeof r === 'string' ? paramRegToIdx.get(r) : undefined;
        if (pi !== undefined) {
          if (!pMap || pMap.get(k) !== pi) { changed = true; break; }
        } else if (pMap && pMap.has(k)) {
          changed = true;
          break;
        }
      }
      if (!changed) {
        lbParamCache.set(node, parentInfo);
      } else {
        const nextMap = pMap ? new Map(pMap) : new Map();
        for (let ki = 0; ki < ownKs.length; ki++) {
          const k = ownKs[ki];
          const r = node[k];
          const pi = typeof r === 'string' ? paramRegToIdx.get(r) : undefined;
          if (pi !== undefined) nextMap.set(k, pi);
          else nextMap.delete(k);
        }
        let info;
        if (nextMap.size === 0) {
          info = EMPTY_LB_PARAM_INFO;
        } else {
          const list = [];
          for (const pi of nextMap.values()) list.push(pi);
          info = { map: nextMap, list };
        }
        lbParamCache.set(node, info);
        parentInfo = info;
      }
    }
    return parentInfo.list;
  };

  for (let bi = 0; bi < numBlocks; bi++) {
    const bid = bidList[bi];
    const block = cfg.blocks.get(bid);
    let mask = 0;
    let pList = null;
    let pSeen = null;
    let defParams = null;
    const addParamUse = (r) => {
      if (typeof r !== 'string') return;
      const pi = paramRegToIdx.get(r);
      if (pi === undefined) return;
      if (defParams && defParams.has(r)) return;
      if (useBitmask) {
        mask |= (1 << pi);
      } else {
        if (!pSeen) { pSeen = new Uint8Array(nParams); pList = []; }
        if (!pSeen[pi]) { pSeen[pi] = 1; pList.push(pi); }
      }
    };
    const addParamIdx = (pi) => {
      const r = fn.params[pi];
      if (defParams && defParams.has(r)) return;
      if (useBitmask) {
        mask |= (1 << pi);
      } else {
        if (!pSeen) { pSeen = new Uint8Array(nParams); pList = []; }
        if (!pSeen[pi]) { pSeen[pi] = 1; pList.push(pi); }
      }
    };
    let addedHoisted = !hasHoistedParams;
    const markHoisted = () => {
      if (addedHoisted) return;
      addedHoisted = true;
      if (useBitmask) {
        if (!defParams) {
          mask |= hoistedParamBits.mask;
        } else {
          let hm = hoistedParamBits.mask;
          while (hm !== 0) {
            const lsb = hm & -hm;
            const pi = 31 - Math.clz32(lsb);
            if (!defParams.has(fn.params[pi])) mask |= lsb;
            hm ^= lsb;
          }
        }
      } else {
        for (let hi = 0; hi < hoistedParamIdxs.length; hi++) addParamIdx(hoistedParamIdxs[hi]);
      }
    };
    let seenLb = null;
    const scanLiveBindings = (lb) => {
      if (!lb) return;
      if (seenLb) {
        if (seenLb.has(lb)) return;
      } else {
        seenLb = new Set();
      }
      seenLb.add(lb);
      const lp = getLbParamList(lb);
      if (lp) {
        for (let li = 0; li < lp.length; li++) addParamIdx(lp[li]);
      }
    };

    const ins = block.instructions;
    for (let ii = 0; ii < ins.length; ii++) {
      const instr = ins[ii];
      if (instr.op === OP.PHI) {
        const incList = instr.incoming;
        if (incList) {
          for (let ji = 0; ji < incList.length; ji++) {
            const inc = incList[ji];
            if (!inc || inc.pred == null || typeof inc.value !== 'string') continue;
            const pi = paramRegToIdx.get(inc.value);
            if (pi === undefined) continue;
            const predIdx = bidToIdx.get(inc.pred);
            if (predIdx === undefined) continue;
            if (!phiUsesByPred) phiUsesByPred = new Array(numBlocks);
            let arr = phiUsesByPred[predIdx];
            if (!arr) { arr = []; phiUsesByPred[predIdx] = arr; }
            arr.push(bi, pi);
          }
        }
        continue;
      }
      switch (instr.op) {
        case OP.YIELD:
          addParamUse(instr.value);
          break;
        case OP.COPY:
          addParamUse(instr.src);
          break;
        case OP.BIN_OP:
          addParamUse(instr.left);
          addParamUse(instr.right);
          break;
        case OP.UN_OP:
          addParamUse(instr.operand);
          break;
        case OP.GET_PROP:
          addParamUse(instr.object);
          addParamUse(instr.superFallbackThis);
          markHoisted();
          break;
        case OP.GET_INDEX:
          addParamUse(instr.object);
          addParamUse(instr.key);
          addParamUse(instr.superFallbackThis);
          markHoisted();
          break;
        case OP.SET_PROP:
          addParamUse(instr.object);
          addParamUse(instr.value);
          markHoisted();
          break;
        case OP.SET_INDEX:
          addParamUse(instr.object);
          addParamUse(instr.key);
          addParamUse(instr.value);
          markHoisted();
          break;
        case OP.SET_GLOBAL:
          addParamUse(instr.value);
          break;
        case OP.DELETE_PROP:
          addParamUse(instr.object);
          markHoisted();
          break;
        case OP.DELETE_INDEX:
          addParamUse(instr.object);
          addParamUse(instr.key);
          markHoisted();
          break;
        case OP.ALLOC:
          if (instr.entries) {
            for (let ei = 0; ei < instr.entries.length; ei++) {
              const e = instr.entries[ei];
              addParamUse(e.valReg); addParamUse(e.keyReg); addParamUse(e.reg);
            }
          }
          if (instr.fields) {
            for (const pair of instr.fields) {
              if (Array.isArray(pair)) addParamUse(pair[1]);
            }
          }
          if (instr.getters) {
            for (const pair of instr.getters) {
              if (Array.isArray(pair)) addParamUse(pair[1]);
            }
          }
          if (instr.setters) {
            for (const pair of instr.setters) {
              if (Array.isArray(pair)) addParamUse(pair[1]);
            }
          }
          if (instr.meta) {
            for (const pair of instr.meta) {
              if (Array.isArray(pair)) addParamUse(pair[1]);
            }
          }
          if (instr.elements) {
            for (let ei = 0; ei < instr.elements.length; ei++) addParamUse(instr.elements[ei]);
          }
          if (instr.properties) {
            for (const k in instr.properties) addParamUse(instr.properties[k]);
          }
          if (instr.spreads) {
            for (let si = 0; si < instr.spreads.length; si++) {
              const sp = instr.spreads[si];
              if (typeof sp === 'string') addParamUse(sp);
              else if (sp && sp.reg) addParamUse(sp.reg);
            }
          }
          if (instr.computed) {
            for (let ci = 0; ci < instr.computed.length; ci++) {
              addParamUse(instr.computed[ci].keyReg);
              addParamUse(instr.computed[ci].valReg);
            }
          }
          addParamUse(instr.restSource);
          break;
        case OP.FUNC:
          if (instr.captures) {
            for (let ci = 0; ci < instr.captures.length; ci++) {
              const c = instr.captures[ci];
              if (c) { addParamUse(c.outerReg); addParamUse(c.finalOuterReg); }
            }
          }
          break;
        case OP.CALL:
          addParamUse(instr.callee);
          addParamUse(instr.thisArg);
          if (instr.args) for (let ai = 0; ai < instr.args.length; ai++) addParamUse(instr.args[ai]);
          if (instr.liveBindings) scanLiveBindings(instr.liveBindings);
          markHoisted();
          break;
        case OP.NEW:
          addParamUse(instr.ctor);
          if (instr.args) for (let ai = 0; ai < instr.args.length; ai++) addParamUse(instr.args[ai]);
          if (instr.liveBindings) scanLiveBindings(instr.liveBindings);
          markHoisted();
          break;
        case OP.CAST:
          addParamUse(instr.source);
          addParamUse(instr.catchFallbackReg);
          break;
        case OP.OPAQUE:
          addParamUse(instr.catchFallbackReg);
          addParamUse(instr.savedThrowReg);
          addParamUse(instr.savedDefReg);
          break;
        default:
          break;
      }
      if (instr.dest != null && paramRegToIdx.has(instr.dest)) {
        if (!defParams) defParams = new Set();
        defParams.add(instr.dest);
      }
    }
    const term = block.terminator;
    if (term) {
      if (term.op === OP.THROW) {
        addParamUse(term.value);
      } else if (term.op === OP.RETURN) {
        addParamUse(term.value);
        if (term.exitSlotCopies) {
          for (let ci = 0; ci < term.exitSlotCopies.length; ci++) addParamUse(term.exitSlotCopies[ci][1]);
        }
      } else if (term.op === OP.BRANCH) {
        addParamUse(term.cond);
      }
    }
    if (bid === cfg.exit && fn._exitSlotFallbackCopies) {
      for (let ci = 0; ci < fn._exitSlotFallbackCopies.length; ci++) {
        addParamUse(fn._exitSlotFallbackCopies[ci][1]);
      }
    }
    if (useBitmask) blockParamMask[bi] = mask;
    else blockParamList[bi] = pList;

    const succs = block.succs;
    if (succs && succs.length > 0) {
      const sArr = [];
      for (let si = 0; si < succs.length; si++) {
        const sIdx = bidToIdx.get(succs[si]);
        if (sIdx !== undefined) sArr.push(sIdx);
      }
      succIdxArr[bi] = sArr.length > 0 ? sArr : null;
    } else {
      succIdxArr[bi] = null;
    }
  }

  // Fast exit: if entry block + alwaysUsed already reads every parameter,
  // no branch outcome can ever render any parameter unused.
  if (useBitmask && ((alwaysUsedMask | blockParamMask[entryIdx]) === allParamsMask)) {
    fn._staticParamReachInfo = null;
    return null;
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
  const blockBranchIdx = new Int32Array(numBlocks);
  blockBranchIdx.fill(-1);
  let branchTargets = null;
  for (let bi = 0; bi < numBlocks; bi++) {
    const block = cfg.blocks.get(bidList[bi]);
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
      const dIdx = branchDeps.length;
      blockBranchIdx[bi] = dIdx;
      branchDeps.push(dep);
      if (!branchTargets) branchTargets = [];
      const tIdx = bidToIdx.get(term.trueTarget);
      const fIdx = bidToIdx.get(term.falseTarget);
      branchTargets.push(tIdx !== undefined ? tIdx : -1, fIdx !== undefined ? fIdx : -1);
    }
  }
  const info = {
    nParams,
    useBitmask,
    allParamsMask,
    numBlocks,
    entryIdx,
    alwaysUsed,
    alwaysUsedMask,
    blockParamMask,
    blockParamList,
    succIdxArr,
    phiUsesByPred,
    branchDeps,
    blockBranchIdx,
    branchTargets,
    constComputed: false,
    constResult: null,
    cache: null,
  };
  if (branchDeps.length === 0) {
    const res = runStaticParamReachBfs(info, '');
    if (res === null) {
      fn._staticParamReachInfo = null;
      return null;
    }
    info.constComputed = true;
    info.constResult = res;
  } else {
    info.cache = new Map();
  }
  fn._staticParamReachInfo = info;
  return info;
}

function runStaticParamReachBfs(info, key) {
  const {
    nParams, useBitmask, allParamsMask, numBlocks, entryIdx,
    alwaysUsed, alwaysUsedMask, blockParamMask, blockParamList,
    succIdxArr, phiUsesByPred, branchDeps, blockBranchIdx, branchTargets,
  } = info;
  const visited = new Uint8Array(numBlocks);
  const queue = new Int32Array(numBlocks);
  let qHead = 0;
  let qTail = 0;
  visited[entryIdx] = 1;
  queue[qTail++] = entryIdx;
  let usedMask = alwaysUsedMask;
  const used = useBitmask ? null : new Uint8Array(alwaysUsed);
  let usedCount = 0;
  if (!useBitmask) {
    for (let pi = 0; pi < nParams; pi++) if (used[pi]) usedCount++;
  }
  while (qHead < qTail) {
    const bi = queue[qHead++];
    if (useBitmask) {
      usedMask |= blockParamMask[bi];
      if (usedMask === allParamsMask) return null;
    } else {
      const pl = blockParamList[bi];
      if (pl) {
        for (let i = 0; i < pl.length; i++) {
          const pi = pl[i];
          if (!used[pi]) { used[pi] = 1; usedCount++; }
        }
        if (usedCount === nParams) return null;
      }
    }
    let deadIdx = -1;
    const bIdx = blockBranchIdx[bi];
    if (bIdx >= 0 && key.charCodeAt(bIdx) !== 63) { // '?'
      const taken = key.charCodeAt(bIdx) === 49; // '1'
      const tIdx = branchTargets[bIdx * 2];
      const fIdx = branchTargets[bIdx * 2 + 1];
      const liveTarget = taken ? tIdx : fIdx;
      const candDead = taken ? fIdx : tIdx;
      if (candDead !== liveTarget) {
        deadIdx = candDead;
        const dep = branchDeps[bIdx];
        if (!dep.isCap) {
          if (useBitmask) {
            usedMask |= (1 << dep.pi);
            if (usedMask === allParamsMask) return null;
          } else if (!used[dep.pi]) {
            used[dep.pi] = 1;
            if (++usedCount === nParams) return null;
          }
        }
      }
    }
    const succs = succIdxArr[bi];
    if (succs) {
      const phiList = phiUsesByPred ? phiUsesByPred[bi] : null;
      for (let si = 0; si < succs.length; si++) {
        const sIdx = succs[si];
        if (sIdx === deadIdx) continue;
        if (phiList) {
          for (let fi = 0; fi < phiList.length; fi += 2) {
            if (phiList[fi] === sIdx) {
              const pi = phiList[fi + 1];
              if (useBitmask) {
                usedMask |= (1 << pi);
                if (usedMask === allParamsMask) return null;
              } else if (!used[pi]) {
                used[pi] = 1;
                if (++usedCount === nParams) return null;
              }
            }
          }
        }
        if (!visited[sIdx]) {
          visited[sIdx] = 1;
          queue[qTail++] = sIdx;
        }
      }
    }
  }
  if (useBitmask) {
    if (usedMask === allParamsMask) return null;
    const out = new Uint8Array(nParams);
    for (let pi = 0; pi < nParams; pi++) {
      if ((usedMask & (1 << pi)) !== 0) out[pi] = 1;
    }
    return out;
  }
  return usedCount === nParams ? null : used;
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
  if (info.constComputed) return info.constResult;
  const deps = info.branchDeps;
  let key = '';
  for (let i = 0; i < deps.length; i++) {
    key += evalStaticBranchDep(deps[i], calleeInit);
  }
  const cached = info.cache.get(key);
  if (cached !== undefined) return cached;
  const result = runStaticParamReachBfs(info, key);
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
      if (rootFrame && parentRootHeapUsedFns) {
        parentRootHeapUsedFns.add(calleeFn.id);
        parentRootHeapUsedFns.add('full:' + calleeFn.id);
      }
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
      !Array.isArray(calleeFn.params)) {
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

  // Pre-scan for `OP.GET_ARGS` and constant integer/string definitions so
  // variadic `arguments`-indexing functions (e.g. `extend`, `deep-extend`)
  // can still prove read-only argument slots soundly when `arguments` itself
  // never escapes or mutates.
  const argsRegs = new Set();
  const constVals = new Map();
  for (const [, blk] of calleeFn.cfg.blocks) {
    const instrs = blk.instructions || [];
    for (let i = 0; i < instrs.length; i++) {
      const ins = instrs[i];
      if (ins.op === OP.GET_ARGS && ins.dest != null) {
        argsRegs.add(ins.dest);
      } else if (ins.op === OP.CONST && ins.dest != null) {
        constVals.set(ins.dest, ins.value);
      }
    }
  }
  if (argsRegs.size === 0 && pi >= calleeFn.params.length) {
    return false;
  }
  const aliasRegs = new Set();
  if (pi < calleeFn.params.length && calleeFn.params[pi]) {
    aliasRegs.add(calleeFn.params[pi]);
  }
  if (argsRegs.size > 0) {
    let argPropChanged = true;
    while (argPropChanged) {
      argPropChanged = false;
      for (const [, blk] of calleeFn.cfg.blocks) {
        const instrs = blk.instructions || [];
        for (let i = 0; i < instrs.length; i++) {
          const ins = instrs[i];
          if (ins.op === OP.PHI && ins.dest != null && Array.isArray(ins.incoming)) {
            for (let j = 0; j < ins.incoming.length; j++) {
              const iv = ins.incoming[j] && ins.incoming[j].value;
              if (iv && argsRegs.has(iv) && !argsRegs.has(ins.dest)) {
                argsRegs.add(ins.dest);
                argPropChanged = true;
                break;
              }
            }
          }
        }
      }
    }
    const piStr = String(pi);
    for (const [, blk] of calleeFn.cfg.blocks) {
      const instrs = blk.instructions || [];
      for (let i = 0; i < instrs.length; i++) {
        const ins = instrs[i];
        if (ins.op === OP.GET_ARGS) continue;
        if (ins.op === OP.PHI) continue;
        if (ins.op === OP.GET_PROP && argsRegs.has(ins.object)) {
          if (ins.propName === 'length') continue;
          if (typeof ins.propName === 'string' && /^(0|[1-9]\d*)$/.test(ins.propName)) {
            if (ins.propName === piStr && ins.dest != null) aliasRegs.add(ins.dest);
            continue;
          }
          return true;
        }
        if (ins.op === OP.GET_INDEX && argsRegs.has(ins.object)) {
          if (argsRegs.has(ins.key)) return true;
          if (constVals.has(ins.key)) {
            const kv = constVals.get(ins.key);
            if (kv === pi || kv === piStr) {
              if (ins.dest != null) aliasRegs.add(ins.dest);
            }
            continue;
          }
          if (ins.dest != null) aliasRegs.add(ins.dest);
          continue;
        }
        // Any other use of an `arguments` register (mutation, call, spread,
        // alloc, capture, return, throw, unknown prop) is conservatively mutable.
        if (argsRegs.has(ins.object) || argsRegs.has(ins.value) || argsRegs.has(ins.key) ||
            argsRegs.has(ins.callee) || argsRegs.has(ins.thisArg) || argsRegs.has(ins.ctor) ||
            argsRegs.has(ins.source) || argsRegs.has(ins.left) || argsRegs.has(ins.right) ||
            argsRegs.has(ins.operand) || argsRegs.has(ins.restSource) ||
            (Array.isArray(ins.args) && ins.args.some(a => argsRegs.has(a))) ||
            (Array.isArray(ins.elements) && ins.elements.some(a => argsRegs.has(a))) ||
            (Array.isArray(ins.captures) && ins.captures.some(c => c && (argsRegs.has(c.outerReg) || argsRegs.has(c.finalOuterReg)))) ||
            (Array.isArray(ins.spreads) && ins.spreads.some(sp => (typeof sp === 'string' && argsRegs.has(sp)) || (sp && sp.reg && argsRegs.has(sp.reg)))) ||
            (Array.isArray(ins.entries) && ins.entries.some(e => e && (argsRegs.has(e.valReg) || argsRegs.has(e.keyReg) || argsRegs.has(e.reg))))) {
          return true;
        }
      }
      const term = blk.terminator;
      if (term && term.value != null && argsRegs.has(term.value)) return true;
    }
    if (aliasRegs.size === 0) return false;
  }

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

// Sound interprocedural parameter read-property projection: given a call-site
// argument value `rootParamVal` at parameter index `rootPi` of `rootFn`,
// returns a finite Set<string> of top-level property names that `rootFn` and
// its transitive callees may read off that parameter, or `null` (conservative
// wildcard) whenever dynamic indexing, enumeration, coercion, mutation,
// escape, or an unresolved indirect call could read arbitrary properties.
// Strictly iterative over (fn.id, pi) pairs — guaranteed finite without caps.
function collectParamReadPropsAtCall(ctx, state, rootFn, rootClosure, rootPi, rootParamVal) {
  if (rootPi < 0 || !rootFn || !rootFn.cfg || !rootFn.cfg.blocks ||
      !Array.isArray(rootFn.params) || !rootParamVal || rootParamVal.kind === D.V.BOTTOM) {
    return null;
  }
  const heap = state && state.heap ? state.heap : null;
  if (!heap) return null;
  // Fast exit: only worth analyzing when `rootParamVal` has at least one plain
  // Object cell with own fields that projection could actually narrow.
  let hasPlainObj = false;
  const rootVars = D.disjunctVariants(rootParamVal);
  for (let ri = 0; ri < rootVars.length; ri++) {
    const rv = rootVars[ri];
    if (rv && rv.kind === D.V.OBJECT && rv.objId) {
      const c = D.overlayGetRaw(heap, rv.objId);
      if (c && (c.kind === 'Object' || c.kind === 'object') && c.fields && Object.keys(c.fields).length > 0) {
        hasPlainObj = true;
        break;
      }
    }
  }
  if (!hasPlainObj) return null;

  const hasOwn = Object.prototype.hasOwnProperty;
  const rootEff = effectSummaryOf(ctx, rootFn);
  const rootStaticReadOnly = !!(rootEff && !rootEff.mutatesHeap);
  const typeDB = ctx ? ctx.typeDB : null;
  let usedHeapLookup = false;
  const resolvedCallSiteMap = new Map();

  const isClosedPlainCell = (c) => !!(
    c && c.kind !== 'Proxy' && !c.protoUnknown &&
    !(c.getters && Object.keys(c.getters).length > 0) &&
    !D.cellMeta(c, 'opaqueSource') && !D.cellMeta(c, 'any')
  );

  const resolveImmutableCaptures = (fn, closureVal, outKnownVals, outFuncRegToId, outKnownClosures) => {
    if (!closureVal || closureVal.kind !== D.V.CLOSURE || !Array.isArray(closureVal.captures)) return;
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
      if (cap.slotKey && (cap.envCellId || (cap.envCellIds && cap.envCellIds.size > 0))) {
        if (cap.envCellId) {
          const ec = D.overlayGetRaw(heap, cap.envCellId);
          if (ec && ec.fields && ec.fields[cap.slotKey] && ec.fields[cap.slotKey].kind !== D.V.BOTTOM) {
            cv = ec.fields[cap.slotKey];
          }
        } else {
          for (const eid of cap.envCellIds) {
            const ec = D.overlayGetRaw(heap, eid);
            const ev = ec && ec.fields && ec.fields[cap.slotKey];
            if (ev && ev.kind !== D.V.BOTTOM) {
              cv = cv ? D.join(cv, ev, typeDB) : ev;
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
      if (cv && cv.kind !== D.V.BOTTOM) {
        if (outKnownVals) outKnownVals.set(cap.innerReg, cv);
        if (cv.kind === D.V.CLOSURE && cv.functionId) {
          outFuncRegToId.set(cap.innerReg, cv.functionId);
          outKnownClosures.set(cap.innerReg, cv);
        }
      }
    }
  };

  const pureReadProp = (val, propName) => {
    if (!val || val.kind === D.V.BOTTOM) return null;
    const vs = D.disjunctVariants(val);
    const out = [];
    for (let vi = 0; vi < vs.length; vi++) {
      const v = vs[vi];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind !== D.V.OBJECT || !v.objId) return null;
      const seen = new Set();
      const stack = [v.objId];
      let foundOnChain = false;
      while (stack.length > 0) {
        const curId = stack.pop();
        if (!curId || seen.has(curId)) continue;
        seen.add(curId);
        const c = D.overlayGetRaw(heap, curId);
        if (!c) {
          if (curId === 'builtin:Object.prototype') continue;
          return null;
        }
        if (!isClosedPlainCell(c)) return null;
        const cw = D.cellMeta(c, 'computedWrite');
        if (cw && cw.kind !== D.V.BOTTOM &&
            cwKeyCouldMatchProp(D.cellMeta(c, 'computedWriteKey'), propName)) {
          return null;
        }
        if (c.fields && hasOwn.call(c.fields, propName)) {
          const fv = c.fields[propName];
          if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
          foundOnChain = true;
          continue;
        }
        const ps = D.cellProtos(c);
        if (ps.length > 0) {
          for (let pi2 = 0; pi2 < ps.length; pi2++) {
            if (ps[pi2]) stack.push(ps[pi2]);
          }
        } else if (!c.nullProto && curId !== 'builtin:Object.prototype') {
          stack.push(c.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
        }
      }
      if (!foundOnChain) out.push(D.concrete(undefined, undefined, null));
    }
    return out.length === 0 ? D.concrete(undefined, undefined, null) : D.joinMany(out, typeDB);
  };

  const pureReadAllValues = (val) => {
    if (!val || val.kind === D.V.BOTTOM) return null;
    const vs = D.disjunctVariants(val);
    const out = [D.concrete(undefined, undefined, null)];
    for (let vi = 0; vi < vs.length; vi++) {
      const v = vs[vi];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind !== D.V.OBJECT || !v.objId) return null;
      const c = D.overlayGetRaw(heap, v.objId);
      if (!isClosedPlainCell(c) || D.cellMeta(c, 'computedWrite')) return null;
      if (c.fields) {
        for (const fk in c.fields) {
          const fv = c.fields[fk];
          if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
        }
      }
      const seen = new Set([v.objId]);
      const pStack = D.cellProtos(c).slice();
      if (pStack.length === 0 && !c.nullProto) {
        pStack.push(c.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
      }
      while (pStack.length > 0) {
        const pid = pStack.pop();
        if (!pid || seen.has(pid)) continue;
        seen.add(pid);
        const pc = D.overlayGetRaw(heap, pid);
        if (!pc) {
          if (pid === 'builtin:Object.prototype') continue;
          return null;
        }
        if (!isClosedPlainCell(pc) || D.cellMeta(pc, 'computedWrite')) return null;
        if (pc.fields) {
          for (const fk in pc.fields) {
            const fv = pc.fields[fk];
            if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
          }
        }
        const pps = D.cellProtos(pc);
        for (let pi2 = 0; pi2 < pps.length; pi2++) {
          if (pps[pi2]) pStack.push(pps[pi2]);
        }
      }
    }
    return D.joinMany(out, typeDB);
  };

  const evalPureGetterClosure = (fn, thisVal) => {
    if (!fn || !fn.cfg || !fn.cfg.blocks || fn.isAsync || fn.isGenerator || fn.hasDirectEval) {
      return null;
    }
    const entryBlk = fn.cfg.blocks.get(fn.cfg.entry);
    if (!entryBlk || !entryBlk.terminator || entryBlk.terminator.op !== OP.RETURN) return null;
    const regs = new Map();
    const instrs = entryBlk.instructions || [];
    for (let ii = 0; ii < instrs.length; ii++) {
      const ins = instrs[ii];
      if (ins.op === OP.GET_THIS && ins.dest != null) {
        if (!thisVal) return null;
        regs.set(ins.dest, thisVal);
      } else if (ins.op === OP.CONST && ins.dest != null) {
        regs.set(ins.dest, D.concrete(ins.value, ins.value === null ? 'null' : typeof ins.value, null));
      } else if (ins.op === OP.COPY && ins.dest != null && regs.has(ins.src)) {
        regs.set(ins.dest, regs.get(ins.src));
      } else if (ins.op === OP.GET_PROP && ins.dest != null && !ins.propKind && typeof ins.propName === 'string') {
        const rv = pureReadProp(regs.get(ins.object), ins.propName);
        if (!rv) return null;
        regs.set(ins.dest, rv);
      } else if (ins.op === OP.GET_INDEX && ins.dest != null) {
        const rv = pureReadAllValues(regs.get(ins.object));
        if (!rv) return null;
        regs.set(ins.dest, rv);
      } else {
        return null;
      }
    }
    const retReg = entryBlk.terminator.value;
    if (retReg == null) return D.concrete(undefined, undefined, null);
    return regs.get(retReg) || null;
  };

  const verifyCallGraphNoHeapWrite = () => {
    if (rootStaticReadOnly) return true;
    const seenFns = new Set();
    const fnWork = [{ fn: rootFn, closureVal: rootClosure || null }];
    while (fnWork.length > 0) {
      const cur = fnWork.pop();
      const g = cur.fn;
      if (!g || !g.cfg || !g.cfg.blocks || g.hasDirectEval || g.isAsync || g.isGenerator) return false;
      if (seenFns.has(g.id)) continue;
      seenFns.add(g.id);
      const gEff = effectSummaryOf(ctx, g);
      const gFuncReg = new Map((gEff && gEff.staticFuncRegs) ? gEff.staticFuncRegs : []);
      const gClosures = new Map();
      resolveImmutableCaptures(g, cur.closureVal, null, gFuncReg, gClosures);
      for (const [, blk] of g.cfg.blocks) {
        const instrs = blk.instructions || [];
        // First ensure no try/catch/finally handler exists anywhere in the
        // call graph so a block terminating in `OP.THROW` is guaranteed to
        // unwind out of `rootFn` without resuming normal reads.
        for (let ii = 0; ii < instrs.length; ii++) {
          const ins = instrs[ii];
          if (ins.op === OP.OPAQUE || ins.isCatchParam || ins.savedThrowReg ||
              ins.savedDefReg || ins.catchFallbackReg) {
            return false;
          }
        }
        const isUncondThrowBlk = !!(blk.terminator && blk.terminator.op === OP.THROW);
        if (isUncondThrowBlk) continue;
        for (let ii = 0; ii < instrs.length; ii++) {
          const ins = instrs[ii];
          switch (ins.op) {
            case OP.SET_PROP:
            case OP.SET_INDEX:
            case OP.DELETE_PROP:
            case OP.DELETE_INDEX:
            case OP.SET_GLOBAL:
            case OP.STORE_CELL:
            case OP.EVAL:
            case OP.NEW:
            case OP.AWAIT:
            case OP.YIELD:
              return false;
            case OP.CALL: {
              const siteTargets = resolvedCallSiteMap.get(ins._id);
              if (siteTargets && siteTargets.length > 0) {
                for (let ti = 0; ti < siteTargets.length; ti++) {
                  fnWork.push(siteTargets[ti]);
                }
                break;
              }
              if (ins.thisArg == null && gFuncReg.has(ins.callee) && ctx && ctx.module) {
                const tFn = getFunctionById(ctx.module, gFuncReg.get(ins.callee));
                if (!tFn) return false;
                fnWork.push({ fn: tFn, closureVal: gClosures.get(ins.callee) || null });
                break;
              }
              return false;
            }
            default:
              break;
          }
        }
      }
    }
    return true;
  };

  const readProps = new Set();
  const visited = new Set();
  const work = [{ fn: rootFn, closureVal: rootClosure || null, pi: rootPi }];

  while (work.length > 0) {
    const item = work.pop();
    const fn = item.fn;
    const closureVal = item.closureVal;
    const pi = item.pi;
    if (!fn || !fn.cfg || !fn.cfg.blocks || !Array.isArray(fn.params)) return null;
    if (fn.usesArguments || fn.hasDirectEval || fn.isAsync || fn.isGenerator) return null;
    if (typeof fn.restParamIndex === 'number' && fn.restParamIndex >= 0 && pi >= fn.restParamIndex) return null;
    if (pi >= fn.params.length) continue;

    const visitKey = fn.id + ':' + pi;
    if (visited.has(visitKey)) continue;
    visited.add(visitKey);

    const paramReg = fn.params[pi];
    if (!paramReg) continue;

    const aliasRegs = new Set([paramReg]);
    const eff = effectSummaryOf(ctx, fn);
    const funcRegToId = new Map((eff && eff.staticFuncRegs) ? eff.staticFuncRegs : []);
    const knownClosures = new Map();
    const knownVals = new Map();
    knownVals.set(paramReg, rootParamVal);
    resolveImmutableCaptures(fn, closureVal, knownVals, funcRegToId, knownClosures);

    // Fixed-point propagation of aliasRegs and pure knownVals derived from
    // `rootParamVal` / immutable captures (verified heap-read-only at the end
    // whenever any heap lookup contributed to callee resolution).
    let propChanged = true;
    while (propChanged) {
      propChanged = false;
      for (const [, blk] of fn.cfg.blocks) {
        const instrs = blk.instructions || [];
        for (let i = 0; i < instrs.length; i++) {
          const ins = instrs[i];
          if (ins.op === OP.COPY && ins.dest != null && ins.src != null) {
            if (aliasRegs.has(ins.src) && !aliasRegs.has(ins.dest)) {
              aliasRegs.add(ins.dest);
              propChanged = true;
            }
            if (knownVals.has(ins.src) && !knownVals.has(ins.dest)) {
              knownVals.set(ins.dest, knownVals.get(ins.src));
              propChanged = true;
            }
            if (funcRegToId.has(ins.src) && !funcRegToId.has(ins.dest)) {
              funcRegToId.set(ins.dest, funcRegToId.get(ins.src));
              if (knownClosures.has(ins.src)) knownClosures.set(ins.dest, knownClosures.get(ins.src));
              propChanged = true;
            }
          } else if (ins.op === OP.PHI && ins.dest != null && Array.isArray(ins.incoming)) {
            for (let j = 0; j < ins.incoming.length; j++) {
              const iv = ins.incoming[j] && ins.incoming[j].value;
              if (iv && aliasRegs.has(iv) && !aliasRegs.has(ins.dest)) {
                aliasRegs.add(ins.dest);
                propChanged = true;
                break;
              }
            }
          } else if (ins.op === OP.GET_PROP && ins.dest != null &&
              !ins.propKind && typeof ins.propName === 'string' &&
              knownVals.has(ins.object) && !knownVals.has(ins.dest)) {
            const pv = pureReadProp(knownVals.get(ins.object), ins.propName);
            if (pv) {
              knownVals.set(ins.dest, pv);
              if (pv.kind === D.V.CLOSURE && pv.functionId) {
                funcRegToId.set(ins.dest, pv.functionId);
                knownClosures.set(ins.dest, pv);
              }
              propChanged = true;
            }
          } else if (ins.op === OP.GET_INDEX && ins.dest != null &&
              knownVals.has(ins.object) && !aliasRegs.has(ins.object) && !knownVals.has(ins.dest)) {
            const iv = pureReadAllValues(knownVals.get(ins.object));
            if (iv) {
              knownVals.set(ins.dest, iv);
              propChanged = true;
            }
          } else if (ins.op === OP.CALL && ins.dest != null &&
              !knownVals.has(ins.dest) && !(ins.spreadIndices && ins.spreadIndices.length > 0) &&
              ins.thisArg != null && knownVals.has(ins.thisArg) && knownVals.has(ins.callee)) {
            const cVal = knownVals.get(ins.callee);
            const cVars = D.disjunctVariants(cVal);
            let allPureGetters = cVars.length > 0;
            const gOuts = [];
            const gTargets = [];
            for (let ci = 0; ci < cVars.length; ci++) {
              const cv = cVars[ci];
              if (!cv || cv.kind === D.V.BOTTOM || isDefinitelyNonCallableVal(cv)) continue;
              if (cv.kind !== D.V.CLOSURE || !cv.functionId || !ctx || !ctx.module) {
                allPureGetters = false;
                break;
              }
              const gFn = getFunctionById(ctx.module, cv.functionId);
              const gRes = evalPureGetterClosure(gFn, knownVals.get(ins.thisArg));
              if (!gRes) { allPureGetters = false; break; }
              gOuts.push(gRes);
              gTargets.push({ fn: gFn, closureVal: cv });
            }
            if (allPureGetters && gOuts.length > 0) {
              const joinedG = D.joinMany(gOuts, typeDB);
              knownVals.set(ins.dest, joinedG);
              resolvedCallSiteMap.set(ins._id, gTargets);
              usedHeapLookup = true;
              propChanged = true;
            }
          }
        }
      }
    }

    const instrTouchesAliasOther = (ins) => {
      if (ins.object && aliasRegs.has(ins.object)) return true;
      if (ins.value && aliasRegs.has(ins.value)) return true;
      if (ins.key && aliasRegs.has(ins.key)) return true;
      if (ins.callee && aliasRegs.has(ins.callee)) return true;
      if (ins.thisArg && aliasRegs.has(ins.thisArg)) return true;
      if (ins.ctor && aliasRegs.has(ins.ctor)) return true;
      if (ins.source && aliasRegs.has(ins.source)) return true;
      if (ins.src && aliasRegs.has(ins.src)) return true;
      if (ins.left && aliasRegs.has(ins.left)) return true;
      if (ins.right && aliasRegs.has(ins.right)) return true;
      if (ins.operand && aliasRegs.has(ins.operand)) return true;
      if (ins.restSource && aliasRegs.has(ins.restSource)) return true;
      if (ins.catchFallbackReg && aliasRegs.has(ins.catchFallbackReg)) return true;
      if (ins.savedThrowReg && aliasRegs.has(ins.savedThrowReg)) return true;
      if (ins.savedDefReg && aliasRegs.has(ins.savedDefReg)) return true;
      if (Array.isArray(ins.args) && ins.args.some(a => aliasRegs.has(a))) return true;
      if (Array.isArray(ins.elements) && ins.elements.some(a => aliasRegs.has(a))) return true;
      if (Array.isArray(ins.captures) && ins.captures.some(c => c && (aliasRegs.has(c.outerReg) || aliasRegs.has(c.finalOuterReg)))) return true;
      if (Array.isArray(ins.spreads) && ins.spreads.some(sp => (typeof sp === 'string' && aliasRegs.has(sp)) || (sp && sp.reg && aliasRegs.has(sp.reg)))) return true;
      if (Array.isArray(ins.entries) && ins.entries.some(e => e && (aliasRegs.has(e.valReg) || aliasRegs.has(e.keyReg) || aliasRegs.has(e.reg)))) return true;
      if (ins.fields instanceof Map) {
        for (const [, fv] of ins.fields) if (aliasRegs.has(fv)) return true;
      } else if (Array.isArray(ins.fields)) {
        for (let fi = 0; fi < ins.fields.length; fi++) {
          if (Array.isArray(ins.fields[fi]) && aliasRegs.has(ins.fields[fi][1])) return true;
        }
      }
      if (ins.properties) {
        for (const pk in ins.properties) if (aliasRegs.has(ins.properties[pk])) return true;
      }
      if (Array.isArray(ins.computed) && ins.computed.some(c => aliasRegs.has(c.keyReg) || aliasRegs.has(c.valReg))) return true;
      if (Array.isArray(ins.getters) && ins.getters.some(g => Array.isArray(g) && aliasRegs.has(g[1]))) return true;
      if (Array.isArray(ins.setters) && ins.setters.some(s => Array.isArray(s) && aliasRegs.has(s[1]))) return true;
      if (Array.isArray(ins.meta) && ins.meta.some(m => Array.isArray(m) && aliasRegs.has(m[1]))) return true;
      return false;
    };

    for (const [, blk] of fn.cfg.blocks) {
      const instrs = blk.instructions || [];
      for (let i = 0; i < instrs.length; i++) {
        const ins = instrs[i];
        switch (ins.op) {
          case OP.CONST:
          case OP.GET_GLOBAL:
          case OP.GET_THIS:
          case OP.GET_ARGS:
          case OP.COPY:
          case OP.PHI:
            break;
          case OP.GET_PROP:
            if (aliasRegs.has(ins.object)) {
              if (ins.propKind || typeof ins.propName !== 'string') return null;
              readProps.add(ins.propName);
            }
            break;
          case OP.UN_OP:
            if (aliasRegs.has(ins.operand)) {
              if (ins.operator !== '!' && ins.operator !== 'typeof' && ins.operator !== 'void') return null;
            }
            break;
          case OP.BIN_OP:
            if (aliasRegs.has(ins.left) || aliasRegs.has(ins.right)) {
              if (ins.operator !== '===' && ins.operator !== '!==') return null;
            }
            break;
          case OP.CAST:
            if (aliasRegs.has(ins.source) && ins.castKind !== 'bool') return null;
            if (ins.catchFallbackReg && aliasRegs.has(ins.catchFallbackReg)) return null;
            break;
          case OP.CALL: {
            const usedAsArg = Array.isArray(ins.args) && ins.args.some(a => aliasRegs.has(a));
            if (!usedAsArg && !aliasRegs.has(ins.callee) && !aliasRegs.has(ins.thisArg)) break;
            if (aliasRegs.has(ins.callee) || aliasRegs.has(ins.thisArg) ||
                (ins.spreadIndices && ins.spreadIndices.length > 0)) {
              return null;
            }
            const targets = [];
            if (ins.thisArg == null && funcRegToId.has(ins.callee) && ctx && ctx.module) {
              const tFn = getFunctionById(ctx.module, funcRegToId.get(ins.callee));
              if (!tFn) return null;
              targets.push({ fn: tFn, closureVal: knownClosures.get(ins.callee) || null });
            } else if (knownVals.has(ins.callee) && ctx && ctx.module) {
              usedHeapLookup = true;
              const cVars = D.disjunctVariants(knownVals.get(ins.callee));
              for (let ci = 0; ci < cVars.length; ci++) {
                const cv = cVars[ci];
                if (!cv || cv.kind === D.V.BOTTOM || isDefinitelyNonCallableVal(cv)) continue;
                if (cv.kind !== D.V.CLOSURE || !cv.functionId) return null;
                const tFn = getFunctionById(ctx.module, cv.functionId);
                if (!tFn) return null;
                targets.push({ fn: tFn, closureVal: cv });
              }
            } else {
              return null;
            }
            resolvedCallSiteMap.set(ins._id, targets);
            for (let ti = 0; ti < targets.length; ti++) {
              for (let ak = 0; ak < ins.args.length; ak++) {
                if (!aliasRegs.has(ins.args[ak])) continue;
                work.push({ fn: targets[ti].fn, closureVal: targets[ti].closureVal, pi: ak });
              }
            }
            break;
          }
          default:
            if (instrTouchesAliasOther(ins)) return null;
            break;
        }
      }
      const term = blk.terminator;
      if (term) {
        if (term.op === OP.BRANCH) {
          // Truthiness test on an object never reads properties.
        } else if (term.value != null && aliasRegs.has(term.value)) {
          return null;
        } else if (term.discriminant != null && aliasRegs.has(term.discriminant)) {
          return null;
        }
      }
    }
  }
  if (usedHeapLookup && !verifyCallGraphNoHeapWrite()) return null;
  return readProps;
}

// Project an argument value `argVal` to only the values reachable through the
// statically proven `readProps` Set on plain closed Object variants, keeping
// direct labels/assumptions and falling back to the full variant whenever any
// cell or prototype may yield dynamic properties.
function projectArgTaintRootsByReadProps(state, argVal, readProps, outRoots) {
  if (!argVal || argVal.kind === D.V.BOTTOM) return;
  if (!readProps || !state || !state.heap) {
    outRoots.push(argVal);
    return;
  }
  const hasOwn = Object.prototype.hasOwnProperty;
  const heap = state.heap;
  const vs = D.disjunctVariants(argVal);
  for (let vi = 0; vi < vs.length; vi++) {
    const v = vs[vi];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind !== D.V.OBJECT || !v.objId) {
      outRoots.push(v);
      continue;
    }
    const c = D.overlayGetRaw(heap, v.objId);
    if (!c || (c.kind !== 'Object' && c.kind !== 'object') || c.protoUnknown ||
        (c.getters && Object.keys(c.getters).length > 0) ||
        D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'any')) {
      outRoots.push(v);
      continue;
    }
    if ((v.labels && v.labels.size > 0) || (v.assumptionIds && v.assumptionIds.length > 0)) {
      outRoots.push(D.opaque(v.assumptionIds || [], null, v.provenance || null, v.labels));
    }
    const seenCells = new Set();
    const stack = [v.objId];
    while (stack.length > 0) {
      const curId = stack.pop();
      if (!curId || seenCells.has(curId)) continue;
      seenCells.add(curId);
      const cell = D.overlayGetRaw(heap, curId);
      if (!cell) continue;
      if (cell.kind === 'Proxy' || cell.protoUnknown ||
          (cell.getters && Object.keys(cell.getters).length > 0) ||
          D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'any')) {
        outRoots.push(D.objectRef(curId, cell.typeName || null, cell.origin || null));
        continue;
      }
      const cw = D.cellMeta(cell, 'computedWrite');
      if (cw && cw.kind !== D.V.BOTTOM) {
        const cwKey = D.cellMeta(cell, 'computedWriteKey');
        let cwMatches = false;
        for (const p of readProps) {
          if (cwKeyCouldMatchProp(cwKey, p)) { cwMatches = true; break; }
        }
        if (cwMatches) outRoots.push(cw);
      }
      if (cell.fields) {
        for (const p of readProps) {
          if (hasOwn.call(cell.fields, p)) {
            const fv = cell.fields[p];
            if (fv && fv.kind !== D.V.BOTTOM) outRoots.push(fv);
          }
        }
      }
      const ps = D.cellProtos(cell);
      if (ps.length > 0) {
        for (let pi = 0; pi < ps.length; pi++) {
          if (ps[pi]) stack.push(ps[pi]);
        }
      } else if (!cell.nullProto && curId !== 'builtin:Object.prototype') {
        stack.push('builtin:Object.prototype');
      }
    }
  }
}

module.exports = Object.freeze({
  computeStaticUsedParams,
  getRootFrameReachable,
  isFiniteTableDispatchKey,
  canParamBeMutatedAtCall,
  collectParamReadPropsAtCall,
  projectArgTaintRootsByReadProps,
});
